use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

use serde::{Deserialize, Serialize};
use tempfile::TempDir;

use crate::error::{Result, SpecbreakError};
use crate::protocol::{
    canonical_json_bytes, sha256_bytes, AnnealReceiptSummary, JudgeRequest, JudgeRequestKind,
    JudgeResponse, ANNEAL_PIN, JUDGE_SCHEMA,
};
use crate::sandbox::{find_in_path, scan_submission_dir, scan_untrusted_rust};

pub const DEFAULT_DOCKER_IMAGE: &str =
    "ghcr.io/david-engelmann/specbreak-judge:anneal-v0.2.0-alpha.17";

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum JudgeBackendKind {
    Local,
    Docker,
    Command,
    Replay,
}

impl JudgeBackendKind {
    pub fn parse(raw: &str) -> Result<Self> {
        match raw.trim() {
            "local" => Ok(Self::Local),
            "docker" => Ok(Self::Docker),
            "command" => Ok(Self::Command),
            "replay" => Ok(Self::Replay),
            other => Err(SpecbreakError::MalformedInput(format!(
                "unknown judge backend '{other}' (expected local, docker, command, or replay)"
            ))),
        }
    }
}

/// Validate a raw anneal Receipt Schema v3 JSON object.
///
/// Requires:
/// - `schema_version == 3`
/// - `status` is `"selected_unit_verified"` or `"crate_verified"`
/// - `taint_reasons` is empty
/// - `elaboration_sandbox` is not `"none"` (must be `"linux_bwrap"` or `"linux_landlock_seccomp"`)
pub fn validate_anneal_receipt_v3(
    raw: &serde_json::Value,
) -> std::result::Result<AnnealReceiptSummary, Vec<String>> {
    let mut errors = Vec::new();
    let schema_version = raw
        .get("schema_version")
        .and_then(|v| v.as_u64())
        .unwrap_or(0);
    if schema_version != 3 {
        errors.push(format!(
            "unexpected anneal receipt schema_version {schema_version} (expected 3)"
        ));
    }

    let status = raw
        .get("status")
        .and_then(|v| v.as_str())
        .unwrap_or("")
        .to_owned();
    if status != "selected_unit_verified" && status != "crate_verified" {
        errors.push(format!(
            "anneal status '{status}' is not selected_unit_verified or crate_verified"
        ));
    }

    let taint_reasons: Vec<String> = raw
        .get("taint_reasons")
        .and_then(|v| v.as_array())
        .map(|arr| {
            arr.iter()
                .filter_map(|item| item.as_str().map(str::to_owned))
                .collect()
        })
        .unwrap_or_default();
    if !taint_reasons.is_empty() {
        errors.push(format!(
            "anneal receipt is tainted: {}",
            taint_reasons.join(", ")
        ));
    }

    let elaboration_sandbox = raw
        .get("elaboration_sandbox")
        .and_then(|v| v.as_str())
        .unwrap_or("none")
        .to_owned();
    if elaboration_sandbox == "none" || elaboration_sandbox.is_empty() {
        errors.push(
            "anneal elaboration_sandbox is 'none' (unsandboxed elaboration is refused)".to_owned(),
        );
    }

    if !errors.is_empty() {
        return Err(errors);
    }

    let sha256 = match canonical_json_bytes(raw) {
        Ok(bytes) => sha256_bytes(&bytes),
        Err(err) => return Err(vec![err.to_string()]),
    };

    Ok(AnnealReceiptSummary {
        schema_version,
        status,
        taint_reasons,
        elaboration_sandbox,
        sha256,
    })
}

pub trait JudgeBackend {
    fn kind(&self) -> JudgeBackendKind;
    fn judge_image_digest(&self) -> Option<String> {
        None
    }
    fn verify(&self, req: &JudgeRequest) -> Result<JudgeResponse>;
}

/// Host-local `cargo-anneal` backend. Supported only on Linux x86-64 with glibc.
#[derive(Debug, Clone, Default)]
pub struct LocalJudge {
    pub cargo_anneal_bin: Option<PathBuf>,
}

impl LocalJudge {
    pub fn is_supported_host() -> bool {
        cfg!(all(
            target_os = "linux",
            target_arch = "x86_64",
            target_env = "gnu"
        ))
    }

    pub fn host_unsupported_reason() -> String {
        format!(
            "local anneal backend requires Linux x86-64 with glibc (pinned {ANNEAL_PIN}); \
             this host is {}/{}; use --judge docker, --judge command, or --judge replay",
            std::env::consts::OS,
            std::env::consts::ARCH
        )
    }

    pub fn resolve_binary(&self) -> Result<PathBuf> {
        if let Some(p) = &self.cargo_anneal_bin {
            if p.is_file() {
                return Ok(p.clone());
            }
        }
        if let Ok(explicit) = std::env::var("SPECBREAK_ANNEAL_BIN") {
            let p = PathBuf::from(explicit);
            if p.is_file() {
                return Ok(p);
            }
        }
        if let Some(p) = find_in_path("cargo-anneal") {
            return Ok(p);
        }
        Err(SpecbreakError::JudgeUnavailable(
            "cargo-anneal binary not found in PATH or SPECBREAK_ANNEAL_BIN".to_owned(),
        ))
    }
}

impl JudgeBackend for LocalJudge {
    fn kind(&self) -> JudgeBackendKind {
        JudgeBackendKind::Local
    }

    fn verify(&self, req: &JudgeRequest) -> Result<JudgeResponse> {
        if !Self::is_supported_host() {
            return Err(SpecbreakError::JudgeUnavailable(
                Self::host_unsupported_reason(),
            ));
        }
        if req.kind == JudgeRequestKind::VerifyRival {
            if let Err(violations) = scan_untrusted_rust(&req.rust_source) {
                return Ok(JudgeResponse {
                    schema: JUDGE_SCHEMA.to_owned(),
                    ok: false,
                    status: "policy_rejected".to_owned(),
                    anneal_receipt: None,
                    anneal_receipt_sha256: None,
                    subset_rejected: false,
                    diagnostics: violations,
                    judge_image_digest: None,
                });
            }
        }

        let bin = self.resolve_binary()?;
        let stage = TempDir::new()?;
        let stage_dir = stage.path();
        std::fs::write(stage_dir.join("lib.rs"), &req.rust_source)?;
        std::fs::write(stage_dir.join("Spec.lean"), &req.spec_lean)?;
        std::fs::write(stage_dir.join("Proof.lean"), &req.proof_lean)?;

        if let Err(violations) = scan_submission_dir(stage_dir) {
            return Ok(JudgeResponse {
                schema: JUDGE_SCHEMA.to_owned(),
                ok: false,
                status: "policy_rejected".to_owned(),
                anneal_receipt: None,
                anneal_receipt_sha256: None,
                subset_rejected: false,
                diagnostics: violations,
                judge_image_digest: None,
            });
        }

        let request_json = serde_json::json!({
            "schema_version": 1,
            "compilation": {
                "source_root": ".",
                "crate_root": "lib.rs",
                "crate_name": req.crate_name,
                "source_files": ["lib.rs"]
            },
            "scope": {
                "kind": "selected_unit",
                "roots": [req.function]
            },
            "proof": {
                "source_root": ".",
                "sources": [
                    { "module": "Spec", "path": "Spec.lean", "role": "specification" },
                    { "module": "Proof", "path": "Proof.lean", "role": "proof" }
                ]
            }
        });
        let req_path = stage_dir.join("request.json");
        let receipt_path = stage_dir.join("anneal-receipt.json");
        std::fs::write(&req_path, serde_json::to_vec_pretty(&request_json).unwrap())?;

        // Run cargo-anneal verify inside a clean working dir. Keep XDG_CACHE_HOME outside
        // the staged input directory so cargo-anneal's cache-overlap check passes.
        let mut cmd = Command::new(&bin);
        cmd.arg("anneal")
            .arg("verify")
            .arg("--request")
            .arg(&req_path)
            .arg("--receipt-out")
            .arg(&receipt_path)
            .arg("--format")
            .arg("json")
            .current_dir(stage_dir);

        if let Ok(cache_home) = std::env::var("SPECBREAK_ANNEAL_CACHE") {
            cmd.env("XDG_CACHE_HOME", cache_home);
        }

        let output = cmd.output().map_err(|e| {
            SpecbreakError::JudgeUnavailable(format!("failed to execute {}: {e}", bin.display()))
        })?;

        let raw_receipt: Option<serde_json::Value> = if receipt_path.is_file() {
            let txt = std::fs::read_to_string(&receipt_path)?;
            serde_json::from_str(&txt).ok()
        } else {
            serde_json::from_slice(&output.stdout).ok()
        };

        let Some(receipt_val) = raw_receipt else {
            let stderr = String::from_utf8_lossy(&output.stderr).trim().to_owned();
            let stdout = String::from_utf8_lossy(&output.stdout).trim().to_owned();
            let diag = if !stderr.is_empty() { stderr } else { stdout };
            return Ok(JudgeResponse {
                schema: JUDGE_SCHEMA.to_owned(),
                ok: false,
                status: "judge_failed".to_owned(),
                anneal_receipt: None,
                anneal_receipt_sha256: None,
                subset_rejected: false,
                diagnostics: vec![if diag.is_empty() {
                    format!("cargo-anneal exited with status {}", output.status)
                } else {
                    diag
                }],
                judge_image_digest: None,
            });
        };

        let status_str = receipt_val
            .get("status")
            .and_then(|v| v.as_str())
            .unwrap_or("unknown")
            .to_owned();
        let subset_rejected = status_str == "unsupported";

        match validate_anneal_receipt_v3(&receipt_val) {
            Ok(summary) => Ok(JudgeResponse {
                schema: JUDGE_SCHEMA.to_owned(),
                ok: true,
                status: summary.status,
                anneal_receipt: Some(receipt_val),
                anneal_receipt_sha256: Some(summary.sha256),
                subset_rejected: false,
                diagnostics: Vec::new(),
                judge_image_digest: None,
            }),
            Err(errs) => {
                let mut diagnostics = errs;
                for ptr in ["/error/message", "/message", "/detail", "/hint"] {
                    if let Some(msg) = receipt_val.pointer(ptr).and_then(|v| v.as_str()) {
                        let trimmed = msg.trim();
                        if !trimmed.is_empty() && !diagnostics.iter().any(|d| d == trimmed) {
                            diagnostics.push(trimmed.to_owned());
                        }
                    }
                }
                Ok(JudgeResponse {
                    schema: JUDGE_SCHEMA.to_owned(),
                    ok: false,
                    status: status_str,
                    anneal_receipt: Some(receipt_val),
                    anneal_receipt_sha256: None,
                    subset_rejected,
                    diagnostics,
                    judge_image_digest: None,
                })
            }
        }
    }
}

/// Docker container judge backend (`linux/amd64`, `--network none`, `specbreak-judge/1` stdin/stdout).
#[derive(Debug, Clone)]
pub struct DockerJudge {
    pub image: String,
    pub seccomp_unconfined: bool,
}

impl Default for DockerJudge {
    fn default() -> Self {
        Self {
            image: DEFAULT_DOCKER_IMAGE.to_owned(),
            seccomp_unconfined: true,
        }
    }
}

impl DockerJudge {
    pub fn new(image: impl Into<String>) -> Self {
        Self {
            image: image.into(),
            seccomp_unconfined: true,
        }
    }

    pub fn inspect_digest(&self) -> Option<String> {
        let docker = find_in_path("docker")?;
        let out = Command::new(docker)
            .args(["image", "inspect", "--format", "{{.Id}}", &self.image])
            .output()
            .ok()?;
        if out.status.success() {
            let s = String::from_utf8_lossy(&out.stdout).trim().to_owned();
            if !s.is_empty() {
                return Some(s);
            }
        }
        None
    }
}

impl JudgeBackend for DockerJudge {
    fn kind(&self) -> JudgeBackendKind {
        JudgeBackendKind::Docker
    }

    fn judge_image_digest(&self) -> Option<String> {
        self.inspect_digest()
    }

    fn verify(&self, req: &JudgeRequest) -> Result<JudgeResponse> {
        if req.kind == JudgeRequestKind::VerifyRival {
            if let Err(violations) = scan_untrusted_rust(&req.rust_source) {
                return Ok(JudgeResponse {
                    schema: JUDGE_SCHEMA.to_owned(),
                    ok: false,
                    status: "policy_rejected".to_owned(),
                    anneal_receipt: None,
                    anneal_receipt_sha256: None,
                    subset_rejected: false,
                    diagnostics: violations,
                    judge_image_digest: None,
                });
            }
        }

        let docker = find_in_path("docker").ok_or_else(|| {
            SpecbreakError::JudgeUnavailable("docker CLI not found in PATH".to_owned())
        })?;

        let mut cmd = Command::new(docker);
        cmd.args([
            "run",
            "--rm",
            "--platform",
            "linux/amd64",
            "--network",
            "none",
            "-i",
        ]);
        if self.seccomp_unconfined {
            // Landlock/bwrap user namespaces inside Docker require unconfined seccomp on many hosts.
            cmd.args(["--security-opt", "seccomp=unconfined"]);
        }
        cmd.arg(&self.image);

        run_json_judge_cmd(cmd, req, &format!("docker image '{}'", self.image))
    }
}

/// Arbitrary command judge backend speaking `specbreak-judge/1` JSON over stdin/stdout.
#[derive(Debug, Clone)]
pub struct CommandJudge {
    pub command_line: String,
}

impl CommandJudge {
    pub fn new(command_line: impl Into<String>) -> Self {
        Self {
            command_line: command_line.into(),
        }
    }
}

impl JudgeBackend for CommandJudge {
    fn kind(&self) -> JudgeBackendKind {
        JudgeBackendKind::Command
    }

    fn verify(&self, req: &JudgeRequest) -> Result<JudgeResponse> {
        if req.kind == JudgeRequestKind::VerifyRival {
            if let Err(violations) = scan_untrusted_rust(&req.rust_source) {
                return Ok(JudgeResponse {
                    schema: JUDGE_SCHEMA.to_owned(),
                    ok: false,
                    status: "policy_rejected".to_owned(),
                    anneal_receipt: None,
                    anneal_receipt_sha256: None,
                    subset_rejected: false,
                    diagnostics: violations,
                    judge_image_digest: None,
                });
            }
        }
        let mut cmd = Command::new("sh");
        cmd.args(["-c", &self.command_line]);
        run_json_judge_cmd(cmd, req, &format!("command '{}'", self.command_line))
    }
}

/// Replay backend: verifies recorded Receipt Schema v3 files without running anneal.
#[derive(Debug, Clone)]
pub struct ReplayJudge {
    pub spec_receipt_path: PathBuf,
    pub rival_receipt_path: Option<PathBuf>,
}

impl ReplayJudge {
    pub fn from_bundle_dir(bundle_dir: &Path) -> Result<Self> {
        let spec_receipt_path = bundle_dir.join("records/spec-anneal-receipt.json");
        if !spec_receipt_path.exists() {
            return Err(SpecbreakError::MissingInput(
                spec_receipt_path.display().to_string(),
            ));
        }
        let rival_candidate = bundle_dir.join("records/rival-anneal-receipt.json");
        let rival_receipt_path = if rival_candidate.exists() {
            Some(rival_candidate)
        } else {
            None
        };
        Ok(Self {
            spec_receipt_path,
            rival_receipt_path,
        })
    }
}

impl JudgeBackend for ReplayJudge {
    fn kind(&self) -> JudgeBackendKind {
        JudgeBackendKind::Replay
    }

    fn verify(&self, req: &JudgeRequest) -> Result<JudgeResponse> {
        let path = match req.kind {
            JudgeRequestKind::VerifySpec => &self.spec_receipt_path,
            JudgeRequestKind::VerifyRival => self.rival_receipt_path.as_ref().ok_or_else(|| {
                SpecbreakError::MissingInput(
                    "missing recorded rival-anneal-receipt.json".to_owned(),
                )
            })?,
        };
        let raw_text = std::fs::read_to_string(path)?;
        let raw_val: serde_json::Value = serde_json::from_str(&raw_text).map_err(|e| {
            SpecbreakError::MalformedInput(format!("invalid recorded anneal receipt JSON: {e}"))
        })?;
        match validate_anneal_receipt_v3(&raw_val) {
            Ok(summary) => Ok(JudgeResponse {
                schema: JUDGE_SCHEMA.to_owned(),
                ok: true,
                status: summary.status,
                anneal_receipt: Some(raw_val),
                anneal_receipt_sha256: Some(summary.sha256),
                subset_rejected: false,
                diagnostics: Vec::new(),
                judge_image_digest: None,
            }),
            Err(errs) => Ok(JudgeResponse {
                schema: JUDGE_SCHEMA.to_owned(),
                ok: false,
                status: raw_val
                    .get("status")
                    .and_then(|v| v.as_str())
                    .unwrap_or("invalid")
                    .to_owned(),
                anneal_receipt: Some(raw_val),
                anneal_receipt_sha256: None,
                subset_rejected: false,
                diagnostics: errs,
                judge_image_digest: None,
            }),
        }
    }
}

fn run_json_judge_cmd(mut cmd: Command, req: &JudgeRequest, label: &str) -> Result<JudgeResponse> {
    cmd.stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    let mut child = cmd
        .spawn()
        .map_err(|e| SpecbreakError::JudgeUnavailable(format!("failed to start {label}: {e}")))?;
    let payload = canonical_json_bytes(req)?;
    if let Some(mut stdin) = child.stdin.take() {
        stdin.write_all(&payload)?;
        stdin.write_all(b"\n")?;
    }
    let output = child.wait_with_output()?;
    if !output.status.success() && output.stdout.is_empty() {
        let stderr = String::from_utf8_lossy(&output.stderr).trim().to_owned();
        return Err(SpecbreakError::JudgeUnavailable(format!(
            "{label} failed ({}): {stderr}",
            output.status
        )));
    }
    let resp: JudgeResponse = serde_json::from_slice(&output.stdout).map_err(|e| {
        let stderr = String::from_utf8_lossy(&output.stderr).trim().to_owned();
        SpecbreakError::JudgeUnavailable(format!(
            "{label} returned invalid {JUDGE_SCHEMA} JSON: {e} (stderr: {stderr})"
        ))
    })?;
    if resp.schema != JUDGE_SCHEMA {
        return Err(SpecbreakError::MalformedInput(format!(
            "judge returned schema '{}', expected '{JUDGE_SCHEMA}'",
            resp.schema
        )));
    }
    Ok(resp)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn validates_clean_receipt_v3() {
        let v = serde_json::json!({
            "schema_version": 3,
            "status": "selected_unit_verified",
            "taint_reasons": [],
            "elaboration_sandbox": "linux_bwrap"
        });
        let summary = validate_anneal_receipt_v3(&v).unwrap();
        assert_eq!(summary.status, "selected_unit_verified");
        assert_eq!(summary.elaboration_sandbox, "linux_bwrap");
    }

    #[test]
    fn rejects_tainted_and_unsandboxed_receipts() {
        let tainted = serde_json::json!({
            "schema_version": 3,
            "status": "tainted_selected_unit_verified",
            "taint_reasons": ["unsandboxed_elaboration"],
            "elaboration_sandbox": "none"
        });
        assert!(validate_anneal_receipt_v3(&tainted).is_err());
    }

    #[cfg(not(all(target_os = "linux", target_arch = "x86_64", target_env = "gnu")))]
    #[test]
    fn local_judge_exits_3_on_non_x86_linux() {
        let judge = LocalJudge::default();
        let req = JudgeRequest {
            schema: JUDGE_SCHEMA.to_owned(),
            kind: JudgeRequestKind::VerifySpec,
            crate_name: "demo".to_owned(),
            function: "f".to_owned(),
            rust_source: "pub fn f() -> u8 { 0 }".to_owned(),
            spec_lean: "".to_owned(),
            proof_lean: "".to_owned(),
            timeout_secs: 30,
        };
        let err = judge.verify(&req).unwrap_err();
        assert_eq!(err.exit_code(), 3);
    }
}
