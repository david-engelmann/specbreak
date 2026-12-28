use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};
use std::time::{Duration, Instant};

use serde::Deserialize;
use tempfile::TempDir;

use crate::error::{Result, SpecbreakError};

const FORBIDDEN_KEYWORDS: &[&str] = &["unsafe", "proc_macro"];
const FORBIDDEN_MACROS: &[&str] = &[
    "include",
    "include_bytes",
    "include_str",
    "env",
    "option_env",
    "asm",
    "global_asm",
    "naked_asm",
];
const FORBIDDEN_ATTR_PREFIXES: &[&str] = &[
    "link",
    "no_mangle",
    "export_name",
    "link_section",
    "proc_macro",
    "global_allocator",
];

#[derive(Debug, Clone, PartialEq, Eq)]
enum Token {
    Ident(String),
    Bang,
    Pound,
    LBracket,
    Other(char),
}

/// Tokenize Rust source while skipping comments and string/char literals so
/// benign comments do not trigger false positives and hidden tokens cannot slip through.
fn tokenize_rust(source: &str) -> Vec<Token> {
    let bytes = source.as_bytes();
    let len = bytes.len();
    let mut i = 0;
    let mut out = Vec::new();

    while i < len {
        let b = bytes[i];
        // Line comment
        if b == b'/' && i + 1 < len && bytes[i + 1] == b'/' {
            i += 2;
            while i < len && bytes[i] != b'\n' {
                i += 1;
            }
            continue;
        }
        // Nested block comment
        if b == b'/' && i + 1 < len && bytes[i + 1] == b'*' {
            i += 2;
            let mut depth = 1usize;
            while i < len && depth > 0 {
                if bytes[i] == b'/' && i + 1 < len && bytes[i + 1] == b'*' {
                    depth += 1;
                    i += 2;
                } else if bytes[i] == b'*' && i + 1 < len && bytes[i + 1] == b'/' {
                    depth -= 1;
                    i += 2;
                } else {
                    i += 1;
                }
            }
            continue;
        }
        // Raw string literal: r"..." or r#"..."# or br"..." or cr"..."
        if ((b == b'r' || b == b'b' || b == b'c') && i + 1 < len)
            && ((b == b'r' && (bytes[i + 1] == b'"' || bytes[i + 1] == b'#'))
                || ((b == b'b' || b == b'c')
                    && bytes[i + 1] == b'r'
                    && i + 2 < len
                    && (bytes[i + 2] == b'"' || bytes[i + 2] == b'#')))
        {
            let mut j = i + if b == b'r' { 1 } else { 2 };
            let mut hashes = 0usize;
            while j < len && bytes[j] == b'#' {
                hashes += 1;
                j += 1;
            }
            if j < len && bytes[j] == b'"' {
                j += 1;
                while j < len {
                    if bytes[j] == b'"' {
                        let mut k = 0usize;
                        while k < hashes && j + 1 + k < len && bytes[j + 1 + k] == b'#' {
                            k += 1;
                        }
                        if k == hashes {
                            j += 1 + hashes;
                            break;
                        }
                    }
                    j += 1;
                }
                i = j;
                continue;
            }
        }
        // Normal or byte/c string literal
        if b == b'"' || ((b == b'b' || b == b'c') && i + 1 < len && bytes[i + 1] == b'"') {
            i += if b == b'"' { 1 } else { 2 };
            while i < len {
                if bytes[i] == b'\\' {
                    i = (i + 2).min(len);
                } else if bytes[i] == b'"' {
                    i += 1;
                    break;
                } else {
                    i += 1;
                }
            }
            continue;
        }
        // Char literal (avoid lifetimes like 'a)
        if b == b'\'' || (b == b'b' && i + 1 < len && bytes[i + 1] == b'\'') {
            let start = i + if b == b'\'' { 1 } else { 2 };
            if start < len && bytes[start] == b'\\' {
                let mut j = start + 2;
                while j < len && bytes[j] != b'\'' && j - start < 10 {
                    j += 1;
                }
                if j < len && bytes[j] == b'\'' {
                    i = j + 1;
                    continue;
                }
            } else if start + 1 < len && bytes[start + 1] == b'\'' {
                i = start + 2;
                continue;
            }
        }
        // Identifier / keyword
        if is_ident_start(b) {
            let start = i;
            i += 1;
            while i < len && is_ident_continue(bytes[i]) {
                i += 1;
            }
            out.push(Token::Ident(source[start..i].to_owned()));
            continue;
        }
        match b {
            b'!' => out.push(Token::Bang),
            b'#' => out.push(Token::Pound),
            b'[' => out.push(Token::LBracket),
            other => out.push(Token::Other(other as char)),
        }
        i += 1;
    }

    out
}

fn is_ident_start(b: u8) -> bool {
    b.is_ascii_alphabetic() || b == b'_'
}

fn is_ident_continue(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_'
}

/// Scan untrusted Rust source for forbidden constructs (`unsafe`, proc macros,
/// build-time inclusion/env macros, inline assembly, extern crate, linker attrs).
pub fn scan_untrusted_rust(source: &str) -> std::result::Result<(), Vec<String>> {
    let tokens = tokenize_rust(source);
    let mut violations = Vec::new();

    for (idx, tok) in tokens.iter().enumerate() {
        if let Token::Ident(ident) = tok {
            if FORBIDDEN_KEYWORDS.contains(&ident.as_str()) {
                violations.push(format!("forbidden keyword '{ident}'"));
            }
            if ident == "extern" {
                if let Some(Token::Ident(next)) = tokens.get(idx + 1) {
                    if next == "crate" {
                        violations.push("forbidden 'extern crate' declaration".to_owned());
                    }
                }
            }
            if FORBIDDEN_MACROS.contains(&ident.as_str())
                && matches!(tokens.get(idx + 1), Some(Token::Bang))
            {
                violations.push(format!("forbidden macro '{ident}!'"));
            }
        }
        if matches!(tok, Token::Pound) {
            let mut attr_pos = idx + 1;
            if matches!(tokens.get(attr_pos), Some(Token::Bang)) {
                attr_pos += 1;
            }
            if matches!(tokens.get(attr_pos), Some(Token::LBracket)) {
                if let Some(Token::Ident(attr_name)) = tokens.get(attr_pos + 1) {
                    if FORBIDDEN_ATTR_PREFIXES.contains(&attr_name.as_str()) {
                        violations.push(format!("forbidden attribute '#[{attr_name}...]'"));
                    }
                }
            }
        }
    }

    if violations.is_empty() {
        Ok(())
    } else {
        violations.sort();
        violations.dedup();
        Err(violations)
    }
}

/// Scan a crate/submission directory before compiling or invoking anneal.
/// Rejects `build.rs`, symlinks, and dependencies / proc-macro targets in `Cargo.toml`.
pub fn scan_submission_dir(dir: &Path) -> std::result::Result<(), Vec<String>> {
    let mut violations = Vec::new();
    let mut stack = vec![dir.to_path_buf()];

    while let Some(current) = stack.pop() {
        let entries = match std::fs::read_dir(&current) {
            Ok(e) => e,
            Err(err) => {
                violations.push(format!("failed to read {}: {err}", current.display()));
                continue;
            }
        };
        for entry in entries.flatten() {
            let path = entry.path();
            let meta = match std::fs::symlink_metadata(&path) {
                Ok(m) => m,
                Err(err) => {
                    violations.push(format!("failed to stat {}: {err}", path.display()));
                    continue;
                }
            };
            if meta.file_type().is_symlink() {
                violations.push(format!("symlinks are forbidden: {}", path.display()));
                continue;
            }
            if meta.is_dir() {
                if path
                    .file_name()
                    .is_some_and(|n| n == "target" || n == ".git")
                {
                    continue;
                }
                stack.push(path);
                continue;
            }
            let file_name = path.file_name().and_then(|n| n.to_str()).unwrap_or("");
            if file_name == "build.rs" {
                violations.push(format!("build.rs is forbidden: {}", path.display()));
            } else if file_name == "Cargo.toml" {
                match std::fs::read_to_string(&path) {
                    Ok(raw) => {
                        if let Ok(table) = toml::from_str::<toml::Table>(&raw) {
                            check_cargo_manifest(&table, &path, &mut violations);
                        } else {
                            violations.push(format!("unparseable Cargo.toml: {}", path.display()));
                        }
                    }
                    Err(_) => {
                        violations.push(format!("unreadable Cargo.toml: {}", path.display()));
                    }
                }
            } else if path.extension().is_some_and(|e| e == "rs") {
                if let Ok(src) = std::fs::read_to_string(&path) {
                    if let Err(mut rs_v) = scan_untrusted_rust(&src) {
                        violations.append(&mut rs_v);
                    }
                }
            }
        }
    }

    if violations.is_empty() {
        Ok(())
    } else {
        violations.sort();
        violations.dedup();
        Err(violations)
    }
}

fn check_cargo_manifest(table: &toml::Table, path: &Path, violations: &mut Vec<String>) {
    for dep_key in ["dependencies", "build-dependencies", "dev-dependencies"] {
        if let Some(deps) = table.get(dep_key).and_then(|v| v.as_table()) {
            if !deps.is_empty() {
                violations.push(format!(
                    "external {dep_key} are forbidden in {}",
                    path.display()
                ));
            }
        }
    }
    if let Some(targets) = table.get("target").and_then(|v| v.as_table()) {
        for (cfg, cfg_val) in targets {
            if let Some(cfg_table) = cfg_val.as_table() {
                for dep_key in ["dependencies", "build-dependencies", "dev-dependencies"] {
                    if let Some(deps) = cfg_table.get(dep_key).and_then(|v| v.as_table()) {
                        if !deps.is_empty() {
                            violations.push(format!(
                                "external target.{cfg}.{dep_key} are forbidden in {}",
                                path.display()
                            ));
                        }
                    }
                }
            }
        }
    }
    for section in ["patch", "replace"] {
        if let Some(tbl) = table.get(section).and_then(|v| v.as_table()) {
            if !tbl.is_empty() {
                violations.push(format!(
                    "external {section} section is forbidden in {}",
                    path.display()
                ));
            }
        }
    }
    if let Some(lib) = table.get("lib").and_then(|v| v.as_table()) {
        if lib.get("proc-macro").and_then(|v| v.as_bool()) == Some(true)
            || lib.get("proc_macro").and_then(|v| v.as_bool()) == Some(true)
        {
            violations.push(format!(
                "proc-macro targets are forbidden in {}",
                path.display()
            ));
        }
    }
    if let Some(pkg) = table.get("package").and_then(|v| v.as_table()) {
        if pkg.get("build").is_some() {
            violations.push(format!(
                "custom package.build is forbidden in {}",
                path.display()
            ));
        }
    }
}

#[derive(Debug, Deserialize)]
struct MayflyboxReport {
    outcome: String,
    #[serde(default)]
    task_exit_code: Option<i32>,
    #[serde(default)]
    task_signal: Option<i32>,
    #[serde(default)]
    error: Option<String>,
    #[serde(default)]
    stdout_tail: String,
    #[serde(default)]
    stderr_tail: String,
}

fn unwrap_mayflybox_output(output: Output) -> Result<Output> {
    match serde_json::from_slice::<MayflyboxReport>(&output.stdout) {
        Ok(report) => {
            if report.outcome != "task" {
                let detail = report
                    .error
                    .as_deref()
                    .map(str::trim)
                    .filter(|s| !s.is_empty())
                    .or_else(|| {
                        let s = report.stderr_tail.trim();
                        if s.is_empty() {
                            None
                        } else {
                            Some(s)
                        }
                    })
                    .map(str::to_owned)
                    .unwrap_or_else(|| output.status.to_string());
                return Err(SpecbreakError::DiffError(format!(
                    "mayflybox sandbox failed (outcome={}): {detail}",
                    report.outcome
                )));
            }
            if !output.status.success()
                || report.task_exit_code.is_some_and(|c| c != 0)
                || report.task_signal.is_some()
            {
                let stderr_trimmed = report.stderr_tail.trim();
                let detail = if !stderr_trimmed.is_empty() {
                    stderr_trimmed.to_owned()
                } else if let Some(err) = report
                    .error
                    .as_deref()
                    .map(str::trim)
                    .filter(|s| !s.is_empty())
                {
                    err.to_owned()
                } else {
                    report.stdout_tail.trim().to_owned()
                };
                return Err(SpecbreakError::DiffError(format!(
                    "mayflybox task failed (status={}, exit_code={:?}, signal={:?}): {detail}",
                    output.status, report.task_exit_code, report.task_signal
                )));
            }
            Ok(Output {
                status: output.status,
                stdout: report.stdout_tail.into_bytes(),
                stderr: report.stderr_tail.into_bytes(),
            })
        }
        Err(parse_err) => {
            if !output.status.success() {
                let stderr = String::from_utf8_lossy(&output.stderr).trim().to_owned();
                let stdout = String::from_utf8_lossy(&output.stdout).trim().to_owned();
                let detail = match (stderr.is_empty(), stdout.is_empty()) {
                    (false, false) => format!("{stderr} (stdout={stdout})"),
                    (false, true) => stderr,
                    (true, false) => stdout,
                    (true, true) => String::new(),
                };
                Err(SpecbreakError::DiffError(format!(
                    "mayflybox exited with {}: {detail}",
                    output.status
                )))
            } else {
                Err(SpecbreakError::DiffError(format!(
                    "failed to parse mayflybox report: {parse_err} (stdout={})",
                    String::from_utf8_lossy(&output.stdout)
                )))
            }
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SandboxKind {
    Mayflybox,
    DisposableScrubbedDir,
}

impl SandboxKind {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Mayflybox => "mayflybox",
            Self::DisposableScrubbedDir => "disposable_scrubbed_dir",
        }
    }
}

pub struct SandboxRunner {
    mayflybox_bin: Option<PathBuf>,
}

impl Default for SandboxRunner {
    fn default() -> Self {
        Self::detect()
    }
}

impl SandboxRunner {
    pub fn detect() -> Self {
        let mayflybox_bin = if cfg!(target_os = "linux") {
            if let Ok(explicit) = std::env::var("SPECBREAK_MAYFLYBOX_BIN") {
                let p = PathBuf::from(explicit);
                if p.is_file() {
                    Some(p)
                } else {
                    None
                }
            } else {
                find_in_path("mayflybox")
            }
        } else {
            None
        };
        Self { mayflybox_bin }
    }

    pub fn kind(&self) -> SandboxKind {
        if self.mayflybox_bin.is_some() {
            SandboxKind::Mayflybox
        } else {
            SandboxKind::DisposableScrubbedDir
        }
    }

    pub fn mayflybox_path(&self) -> Option<&Path> {
        self.mayflybox_bin.as_deref()
    }

    /// Execute `exe` with `args` inside a scrubbed, disposable directory (and inside
    /// `mayflybox` on Linux when available), enforcing `timeout`.
    pub fn run_binary(&self, exe: &Path, args: &[&str], timeout: Duration) -> Result<Output> {
        let work_dir = TempDir::new()?;
        let secs = timeout.as_secs().max(1);

        let mut cmd = if let Some(mayfly) = &self.mayflybox_bin {
            let root_dir = TempDir::new()?;
            let exe_parent = exe.parent().ok_or_else(|| {
                SpecbreakError::DiffError("compiled harness has no parent directory".to_owned())
            })?;
            let exe_name = exe
                .file_name()
                .and_then(|n| n.to_str())
                .ok_or_else(|| SpecbreakError::DiffError("invalid harness filename".to_owned()))?;
            let bind_arg = format!("{}:/specbreak_bin", exe_parent.display());
            let target_exe = format!("/specbreak_bin/{exe_name}");
            let mut c = Command::new(mayfly);
            c.arg("run")
                .arg("--root")
                .arg(root_dir.path())
                .arg("--timeout")
                .arg(secs.to_string())
                .arg("--max-cpu")
                .arg(secs.to_string())
                .arg("--max-memory")
                .arg("268435456")
                .arg("--allow-env")
                .arg("PATH")
                .arg("--ro-bind")
                .arg(bind_arg)
                .arg("--")
                .arg(target_exe)
                .args(args);
            // Keep root_dir alive until after command finishes, and give mayflybox extra time
            // to tear down and flush its JSON RunReport if the task hits --timeout.
            let raw = run_with_timeout(
                c,
                timeout + Duration::from_secs(5),
                Some(root_dir),
                work_dir,
            )?;
            return unwrap_mayflybox_output(raw);
        } else {
            let mut c = Command::new(exe);
            c.args(args);
            c
        };

        cmd.current_dir(work_dir.path());
        cmd.env_clear();
        if let Ok(path) = std::env::var("PATH") {
            cmd.env("PATH", path);
        } else {
            cmd.env("PATH", "/usr/bin:/bin");
        }
        cmd.env("TMPDIR", work_dir.path());

        run_with_timeout(cmd, timeout, None, work_dir)
    }
}

fn run_with_timeout(
    mut cmd: Command,
    timeout: Duration,
    _keep_alive: Option<TempDir>,
    _work_dir: TempDir,
) -> Result<Output> {
    cmd.stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    let mut child = cmd.spawn().map_err(|e| {
        SpecbreakError::DiffError(format!("failed to spawn sandboxed process: {e}"))
    })?;
    let start = Instant::now();
    loop {
        match child.try_wait()? {
            Some(_) => {
                let output = child.wait_with_output()?;
                return Ok(output);
            }
            None => {
                if start.elapsed() >= timeout {
                    let _ = child.kill();
                    let _ = child.wait();
                    return Err(SpecbreakError::DiffError(format!(
                        "sandboxed execution exceeded timeout of {}s",
                        timeout.as_secs()
                    )));
                }
                std::thread::sleep(Duration::from_millis(10));
            }
        }
    }
}

pub fn find_in_path(bin: &str) -> Option<PathBuf> {
    let path_var = std::env::var_os("PATH")?;
    for dir in std::env::split_paths(&path_var) {
        let candidate = dir.join(bin);
        if candidate.is_file() {
            return Some(candidate);
        }
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn allows_safe_scalar_rust() {
        let code = r#"
            // This comment mentions unsafe and include_str! and #[no_mangle]
            pub fn clamp(x: u8, lo: u8, hi: u8) -> u8 {
                let _note = "unsafe proc_macro asm!";
                if x < lo { lo } else if x > hi { hi } else { x }
            }
        "#;
        assert!(scan_untrusted_rust(code).is_ok());
    }

    #[test]
    fn rejects_unsafe_and_macros_and_attrs() {
        assert!(scan_untrusted_rust("pub fn f() { unsafe { } }").is_err());
        assert!(scan_untrusted_rust("const S: &str = include_str!(\"/etc/passwd\");").is_err());
        assert!(scan_untrusted_rust("#[no_mangle] pub extern \"C\" fn f() {}").is_err());
        assert!(scan_untrusted_rust("extern crate proc_macro;").is_err());
        assert!(scan_untrusted_rust("fn f() { asm!(\"nop\"); }").is_err());
    }

    #[test]
    fn rejects_build_rs_and_dependencies_in_dir() {
        let dir = TempDir::new().unwrap();
        std::fs::write(dir.path().join("build.rs"), "fn main() {}").unwrap();
        std::fs::write(
            dir.path().join("Cargo.toml"),
            "[package]\nname = \"x\"\nversion = \"0.1.0\"\n[dependencies]\nfoo = \"1\"\n",
        )
        .unwrap();
        let errs = scan_submission_dir(dir.path()).unwrap_err();
        assert!(errs.iter().any(|e| e.contains("build.rs")));
        assert!(errs.iter().any(|e| e.contains("dependencies")));
    }

    #[test]
    fn rejects_target_dev_dependencies_and_patch_in_dir() {
        let dir = TempDir::new().unwrap();
        std::fs::write(
            dir.path().join("Cargo.toml"),
            "[package]\nname = \"x\"\nversion = \"0.1.0\"\n[dev-dependencies]\nbar = \"1\"\n[target.'cfg(unix)'.dependencies]\nbaz = \"1\"\n[patch.crates-io]\nqux = { path = \"../qux\" }\n",
        )
        .unwrap();
        let errs = scan_submission_dir(dir.path()).unwrap_err();
        assert!(errs.iter().any(|e| e.contains("dev-dependencies")));
        assert!(errs
            .iter()
            .any(|e| e.contains("target.cfg(unix).dependencies")));
        assert!(errs.iter().any(|e| e.contains("patch")));
    }

    fn status_with_code(code: u8) -> std::process::ExitStatus {
        Command::new("sh")
            .args(["-c", &format!("exit {code}")])
            .status()
            .unwrap()
    }

    #[test]
    fn unwraps_mayflybox_task_success_report() {
        let report = r#"{
            "backend": "namespace",
            "outcome": "task",
            "task_exit_code": 0,
            "task_signal": null,
            "error": null,
            "stdout_tail": "{\"diverged\":false,\"checked\":65536}\n",
            "stderr_tail": ""
        }"#;
        let out = unwrap_mayflybox_output(Output {
            status: status_with_code(0),
            stdout: report.as_bytes().to_vec(),
            stderr: Vec::new(),
        })
        .unwrap();
        assert_eq!(
            String::from_utf8_lossy(&out.stdout),
            "{\"diverged\":false,\"checked\":65536}\n"
        );
        assert!(out.stderr.is_empty());
    }

    #[test]
    fn surfaces_mayflybox_non_task_error_field() {
        let report = r#"{
            "backend": "namespace",
            "outcome": "start_error",
            "task_exit_code": null,
            "task_signal": null,
            "error": "unshare failed: Operation not permitted",
            "stdout_tail": "",
            "stderr_tail": ""
        }"#;
        let err = unwrap_mayflybox_output(Output {
            status: status_with_code(125),
            stdout: report.as_bytes().to_vec(),
            stderr: Vec::new(),
        })
        .unwrap_err();
        assert!(err
            .to_string()
            .contains("unshare failed: Operation not permitted"));
        assert_eq!(err.exit_code(), 3);
    }

    #[test]
    fn surfaces_mayflybox_task_failure_stderr_tail() {
        let report = r#"{
            "backend": "namespace",
            "outcome": "task",
            "task_exit_code": 101,
            "task_signal": null,
            "error": null,
            "stdout_tail": "",
            "stderr_tail": "harness panic"
        }"#;
        let err = unwrap_mayflybox_output(Output {
            status: status_with_code(101),
            stdout: report.as_bytes().to_vec(),
            stderr: Vec::new(),
        })
        .unwrap_err();
        assert!(err.to_string().contains("harness panic"));
        assert_eq!(err.exit_code(), 3);
    }

    #[test]
    fn surfaces_mayflybox_non_json_cli_error() {
        let err = unwrap_mayflybox_output(Output {
            status: status_with_code(2),
            stdout: Vec::new(),
            stderr: b"unknown flag --bogus".to_vec(),
        })
        .unwrap_err();
        assert!(err.to_string().contains("unknown flag --bogus"));
        assert_eq!(err.exit_code(), 3);
    }
}
