use std::fmt::Write as _;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Duration;

use serde::Deserialize;
use tempfile::TempDir;

use crate::error::{Result, SpecbreakError};
use crate::protocol::{
    canonical_json_bytes, sha256_bytes, EvalResult, ScalarType, ScalarValue, SearchMode,
    SearchStatement, Signature, TargetSpec,
};
use crate::sandbox::{find_in_path, scan_untrusted_rust, SandboxKind, SandboxRunner};

pub const EXHAUSTIVE_DOMAIN_LIMIT: u128 = 1u128 << 24;
pub const DEFAULT_SAMPLE_COUNT: u64 = 100_000;
const MAX_BOUNDARY_COMBINATIONS: usize = 4_096;

#[derive(Debug, Clone)]
pub struct DiffConfig {
    pub samples: u64,
    pub seed: u64,
    pub timeout: Duration,
}

impl Default for DiffConfig {
    fn default() -> Self {
        Self {
            samples: DEFAULT_SAMPLE_COUNT,
            seed: 20261210,
            timeout: Duration::from_secs(30),
        }
    }
}

#[derive(Debug, Clone)]
pub struct DiffOutcome {
    pub diverged: bool,
    pub witness_input: Option<Vec<ScalarValue>>,
    pub reference_output: Option<EvalResult>,
    pub rival_output: Option<EvalResult>,
    pub search: SearchStatement,
    pub sandbox_used: SandboxKind,
}

#[derive(Debug, Deserialize)]
struct HarnessOutput {
    diverged: bool,
    checked: u64,
    input_values: Option<Vec<String>>,
    ref_kind: Option<String>,
    ref_value: Option<String>,
    ref_message: Option<String>,
    rival_kind: Option<String>,
    rival_value: Option<String>,
    rival_message: Option<String>,
}

pub fn domain_cardinality(sig: &Signature) -> u128 {
    let mut total: u128 = 1;
    for p in &sig.params {
        total = total.saturating_mul(p.ty.domain_cardinality());
    }
    total
}

pub fn decide_search_mode(sig: &Signature) -> SearchMode {
    let total = domain_cardinality(sig);
    let all_small = sig.params.iter().all(|p| p.ty.is_exhaustive_scalar());
    if all_small && total <= EXHAUSTIVE_DOMAIN_LIMIT {
        SearchMode::Exhaustive
    } else {
        SearchMode::Sampled
    }
}

fn type_boundary_values(ty: ScalarType) -> &'static [&'static str] {
    match ty {
        ScalarType::Bool => &["false", "true"],
        ScalarType::U8 => &["0", "1", "2", "127", "128", "254", "255"],
        ScalarType::U16 => &["0", "1", "2", "32767", "32768", "65534", "65535"],
        ScalarType::U32 => &[
            "0",
            "1",
            "2",
            "2147483647",
            "2147483648",
            "4294967294",
            "4294967295",
        ],
        ScalarType::U64 => &[
            "0",
            "1",
            "2",
            "9223372036854775807",
            "9223372036854775808",
            "18446744073709551614",
            "18446744073709551615",
        ],
        ScalarType::I8 => &["-128", "-127", "-1", "0", "1", "126", "127"],
        ScalarType::I16 => &["-32768", "-32767", "-1", "0", "1", "32766", "32767"],
        ScalarType::I32 => &[
            "-2147483648",
            "-2147483647",
            "-1",
            "0",
            "1",
            "2147483646",
            "2147483647",
        ],
        ScalarType::I64 => &[
            "-9223372036854775808",
            "-9223372036854775807",
            "-1",
            "0",
            "1",
            "9223372036854775806",
            "9223372036854775807",
        ],
    }
}

pub fn build_boundary_vectors(sig: &Signature) -> Vec<Vec<ScalarValue>> {
    if sig.params.is_empty() {
        return vec![vec![]];
    }
    let mut acc: Vec<Vec<ScalarValue>> = vec![vec![]];
    for p in &sig.params {
        let mut next = Vec::new();
        for prefix in &acc {
            for &val in type_boundary_values(p.ty) {
                if next.len() >= MAX_BOUNDARY_COMBINATIONS {
                    break;
                }
                let mut row = prefix.clone();
                row.push(ScalarValue {
                    ty: p.ty,
                    value: val.to_owned(),
                });
                next.push(row);
            }
            if next.len() >= MAX_BOUNDARY_COMBINATIONS {
                break;
            }
        }
        acc = next;
    }
    acc
}

pub fn boundary_set_digest(sig: &Signature) -> Result<String> {
    let vecs = build_boundary_vectors(sig);
    let bytes = canonical_json_bytes(&vecs)?;
    Ok(sha256_bytes(&bytes))
}

fn validate_domain_predicate(pred: &str) -> Result<()> {
    let trimmed = pred.trim();
    if trimmed.is_empty() {
        return Err(SpecbreakError::MalformedInput(
            "domain_predicate cannot be empty".to_owned(),
        ));
    }
    if trimmed.contains(';') || trimmed.contains('{') || trimmed.contains('}') {
        return Err(SpecbreakError::PolicyRejected(
            "domain_predicate must be a pure boolean expression without blocks or semicolons"
                .to_owned(),
        ));
    }
    if let Err(violations) = scan_untrusted_rust(trimmed) {
        return Err(SpecbreakError::PolicyRejected(format!(
            "domain_predicate rejected: {}",
            violations.join("; ")
        )));
    }
    Ok(())
}

fn resolve_rustc() -> Result<PathBuf> {
    if let Ok(explicit) = std::env::var("SPECBREAK_RUSTC_BIN") {
        let p = PathBuf::from(explicit);
        if p.is_file() {
            return Ok(p);
        }
    }
    if let Some(p) = find_in_path("rustc") {
        return Ok(p);
    }
    if let Ok(cargo_home) = std::env::var("CARGO_HOME") {
        let p = Path::new(&cargo_home).join("bin/rustc");
        if p.is_file() {
            return Ok(p);
        }
    }
    if let Ok(home) = std::env::var("HOME") {
        let p = Path::new(&home).join(".cargo/bin/rustc");
        if p.is_file() {
            return Ok(p);
        }
    }
    Err(SpecbreakError::DiffError(
        "rustc binary not found in PATH, SPECBREAK_RUSTC_BIN, CARGO_HOME, or ~/.cargo/bin"
            .to_owned(),
    ))
}

/// Run the native differential checker on `reference_rs` vs `rival_rs`.
pub fn run_differential(
    target: &TargetSpec,
    reference_rs: &str,
    rival_rs: &str,
    config: &DiffConfig,
) -> Result<DiffOutcome> {
    if let Err(violations) = scan_untrusted_rust(rival_rs) {
        return Err(SpecbreakError::PolicyRejected(format!(
            "rival Rust code rejected before compilation: {}",
            violations.join("; ")
        )));
    }
    validate_domain_predicate(&target.domain_predicate)?;

    let mode = decide_search_mode(&target.signature);
    let total_domain = domain_cardinality(&target.signature);
    let boundary_vecs = build_boundary_vectors(&target.signature);
    let boundary_sha = sha256_bytes(&canonical_json_bytes(&boundary_vecs)?);

    let harness_src =
        generate_harness_source(target, reference_rs, rival_rs, mode, config, &boundary_vecs);
    let build_dir = TempDir::new()?;
    let src_path = build_dir.path().join("harness.rs");
    let exe_path = build_dir.path().join("harness_bin");
    std::fs::write(&src_path, harness_src)?;

    let rustc = resolve_rustc()?;
    let mut compile_cmd = Command::new(&rustc);
    compile_cmd
        .args(["--edition", "2021", "-O", "-A", "warnings"])
        .arg(&src_path)
        .arg("-o")
        .arg(&exe_path)
        .env_clear()
        .env(
            "PATH",
            std::env::var("PATH").unwrap_or_else(|_| "/usr/bin:/bin".to_owned()),
        )
        .env("TMPDIR", build_dir.path());
    for key in ["RUSTUP_HOME", "RUSTUP_TOOLCHAIN", "CARGO_HOME", "HOME"] {
        if let Ok(val) = std::env::var(key) {
            compile_cmd.env(key, val);
        }
    }
    let compile = compile_cmd.output()?;

    if !compile.status.success() {
        let stderr = String::from_utf8_lossy(&compile.stderr).trim().to_owned();
        return Err(SpecbreakError::DiffError(format!(
            "failed to compile native differential harness: {stderr}"
        )));
    }

    let runner = SandboxRunner::detect();
    let sandbox_used = runner.kind();
    let output = runner.run_binary(&exe_path, &[], config.timeout)?;
    if !output.status.success() {
        let stderr = String::from_utf8_lossy(&output.stderr).trim().to_owned();
        return Err(SpecbreakError::DiffError(format!(
            "differential harness exited with {}: {stderr}",
            output.status
        )));
    }

    let parsed: HarnessOutput = serde_json::from_slice(&output.stdout).map_err(|e| {
        SpecbreakError::DiffError(format!(
            "failed to parse differential harness output: {e} (stdout={})",
            String::from_utf8_lossy(&output.stdout)
        ))
    })?;

    let statement = match mode {
        SearchMode::Exhaustive => format!(
            "exhaustive over all {} inputs matching declared domain (full space {})",
            parsed.checked, total_domain
        ),
        SearchMode::Sampled => format!(
            "sampled, not exhaustive ({} checked including boundary set, seed {})",
            parsed.checked, config.seed
        ),
    };

    let search = SearchStatement {
        mode,
        domain_size: total_domain.to_string(),
        samples: parsed.checked,
        seed: config.seed,
        boundary_set_sha256: boundary_sha,
        statement,
    };

    if parsed.diverged {
        let raw_vals = parsed.input_values.ok_or_else(|| {
            SpecbreakError::DiffError("diverged output missing input_values".to_owned())
        })?;
        if raw_vals.len() != target.signature.params.len() {
            return Err(SpecbreakError::DiffError(
                "diverged input vector length mismatch".to_owned(),
            ));
        }
        let witness_input = target
            .signature
            .params
            .iter()
            .zip(raw_vals)
            .map(|(p, v)| ScalarValue { ty: p.ty, value: v })
            .collect();
        let ref_out = EvalResult {
            kind: parsed.ref_kind.unwrap_or_else(|| "value".to_owned()),
            ty: Some(target.signature.return_ty),
            value: parsed.ref_value,
            message: parsed.ref_message,
        };
        let rival_out = EvalResult {
            kind: parsed.rival_kind.unwrap_or_else(|| "value".to_owned()),
            ty: Some(target.signature.return_ty),
            value: parsed.rival_value,
            message: parsed.rival_message,
        };
        Ok(DiffOutcome {
            diverged: true,
            witness_input: Some(witness_input),
            reference_output: Some(ref_out),
            rival_output: Some(rival_out),
            search,
            sandbox_used,
        })
    } else {
        Ok(DiffOutcome {
            diverged: false,
            witness_input: None,
            reference_output: None,
            rival_output: None,
            search,
            sandbox_used,
        })
    }
}

fn strip_crate_attrs(src: &str) -> String {
    let mut out = String::with_capacity(src.len());
    for line in src.lines() {
        let t = line.trim_start();
        if t.starts_with("#![no_std]") || t.starts_with("#![allow(") {
            continue;
        }
        out.push_str(line);
        out.push('\n');
    }
    out
}

fn generate_harness_source(
    target: &TargetSpec,
    reference_rs: &str,
    rival_rs: &str,
    mode: SearchMode,
    config: &DiffConfig,
    boundary_vecs: &[Vec<ScalarValue>],
) -> String {
    let mut s = String::new();
    let ref_body = strip_crate_attrs(reference_rs);
    let rival_body = strip_crate_attrs(rival_rs);
    let fn_name = &target.function;
    let params = &target.signature.params;

    let _ = writeln!(s, "mod ref_impl {{\n{ref_body}\n}}");
    let _ = writeln!(s, "mod rival_impl {{\n{rival_body}\n}}");
    s.push_str(
        r#"
use std::panic::{catch_unwind, AssertUnwindSafe};

#[derive(Clone, PartialEq, Eq)]
enum Outcome {
    Val(String),
    Panic(String),
}

fn json_escape(input: &str) -> String {
    let mut out = String::with_capacity(input.len() + 2);
    out.push('"');
    for ch in input.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => {
                out.push_str(&format!("\\u{{{:04x}}}", c as u32));
            }
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

fn splitmix64(state: &mut u64) -> u64 {
    *state = state.wrapping_add(0x9e37_79b9_7f4a_7c15);
    let mut z = *state;
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    z ^ (z >> 31)
}

fn truncate_msg(input: &str, max_chars: usize) -> String {
    let mut chars = input.chars();
    let head: String = chars.by_ref().take(max_chars).collect();
    if chars.next().is_some() {
        format!("{head}...")
    } else {
        head
    }
}

fn print_diverged(checked: u64, inputs: &[String], r: &Outcome, v: &Outcome) {
    let inputs_json: Vec<String> = inputs.iter().map(|x| json_escape(x)).collect();
    let (rk, rv, rm) = match r {
        Outcome::Val(val) => ("\"value\"", json_escape(val), "null".to_owned()),
        Outcome::Panic(msg) => ("\"panic\"", "null".to_owned(), json_escape(msg)),
    };
    let (vk, vv, vm) = match v {
        Outcome::Val(val) => ("\"value\"", json_escape(val), "null".to_owned()),
        Outcome::Panic(msg) => ("\"panic\"", "null".to_owned(), json_escape(msg)),
    };
    println!(
        "{{\"diverged\":true,\"checked\":{checked},\"input_values\":[{}],\"ref_kind\":{rk},\"ref_value\":{rv},\"ref_message\":{rm},\"rival_kind\":{vk},\"rival_value\":{vv},\"rival_message\":{vm}}}",
        inputs_json.join(",")
    );
}
"#,
    );

    // domain_ok function
    let sig_args: Vec<String> = params
        .iter()
        .map(|p| format!("{}: {}", p.name, p.ty.rust_type()))
        .collect();
    let call_args: Vec<String> = params.iter().map(|p| p.name.clone()).collect();
    let _ = writeln!(
        s,
        "fn domain_ok({}) -> bool {{ {} }}",
        sig_args.join(", "),
        target.domain_predicate
    );

    let _ = writeln!(
        s,
        "fn eval_pair({}) -> Option<(Outcome, Outcome)> {{",
        sig_args.join(", ")
    );
    let _ = writeln!(
        s,
        "    let r = catch_unwind(AssertUnwindSafe(|| ref_impl::{fn_name}({})));",
        call_args.join(", ")
    );
    let _ = writeln!(
        s,
        "    let v = catch_unwind(AssertUnwindSafe(|| rival_impl::{fn_name}({})));",
        call_args.join(", ")
    );
    s.push_str(
        r#"    let ro = match r {
        Ok(val) => Outcome::Val(val.to_string()),
        Err(payload) => {
            let msg = payload
                .downcast_ref::<&str>()
                .map(|s| (*s).to_owned())
                .or_else(|| payload.downcast_ref::<String>().cloned())
                .unwrap_or_else(|| "panic".to_owned());
            Outcome::Panic(truncate_msg(&msg, 256))
        }
    };
    let vo = match v {
        Ok(val) => Outcome::Val(val.to_string()),
        Err(payload) => {
            let msg = payload
                .downcast_ref::<&str>()
                .map(|s| (*s).to_owned())
                .or_else(|| payload.downcast_ref::<String>().cloned())
                .unwrap_or_else(|| "panic".to_owned());
            Outcome::Panic(truncate_msg(&msg, 256))
        }
    };
    if ro != vo { Some((ro, vo)) } else { None }
}
"#,
    );

    s.push_str("fn main() {\n");
    s.push_str("    std::panic::set_hook(Box::new(|_| {}));\n");
    s.push_str("    let mut checked: u64 = 0;\n");

    match mode {
        SearchMode::Exhaustive => {
            for (idx, p) in params.iter().enumerate() {
                let indent = "    ".repeat(idx + 1);
                let loop_expr = match p.ty {
                    ScalarType::Bool => "[false, true]".to_owned(),
                    other => format!("{}::MIN..={}::MAX", other.rust_type(), other.rust_type()),
                };
                let _ = writeln!(s, "{indent}for {} in {loop_expr} {{", p.name);
            }
            let indent = "    ".repeat(params.len() + 1);
            let _ = writeln!(s, "{indent}if domain_ok({}) {{", call_args.join(", "));
            let _ = writeln!(s, "{indent}    checked += 1;");
            let _ = writeln!(
                s,
                "{indent}    if let Some((ro, vo)) = eval_pair({}) {{",
                call_args.join(", ")
            );
            let to_strings: Vec<String> = params
                .iter()
                .map(|p| format!("{}.to_string()", p.name))
                .collect();
            let _ = writeln!(
                s,
                "{indent}        print_diverged(checked, &[{}], &ro, &vo);",
                to_strings.join(", ")
            );
            let _ = writeln!(s, "{indent}        return;");
            let _ = writeln!(s, "{indent}    }}");
            let _ = writeln!(s, "{indent}}}");
            for idx in (0..params.len()).rev() {
                let indent = "    ".repeat(idx + 1);
                let _ = writeln!(s, "{indent}}}");
            }
        }
        SearchMode::Sampled => {
            // 1. Check boundary combinations first.
            for vec_row in boundary_vecs {
                let literals: Vec<String> = vec_row
                    .iter()
                    .map(|sv| match sv.ty {
                        ScalarType::Bool => sv.value.clone(),
                        other => format!("{}{}", sv.value, other.rust_type()),
                    })
                    .collect();
                let _ = writeln!(s, "    {{");
                for (p, lit) in params.iter().zip(&literals) {
                    let _ = writeln!(s, "        let {} = {lit};", p.name);
                }
                let _ = writeln!(s, "        if domain_ok({}) {{", call_args.join(", "));
                let _ = writeln!(s, "            checked += 1;");
                let _ = writeln!(
                    s,
                    "            if let Some((ro, vo)) = eval_pair({}) {{",
                    call_args.join(", ")
                );
                let to_strings: Vec<String> = params
                    .iter()
                    .map(|p| format!("{}.to_string()", p.name))
                    .collect();
                let _ = writeln!(
                    s,
                    "                print_diverged(checked, &[{}], &ro, &vo);",
                    to_strings.join(", ")
                );
                let _ = writeln!(s, "                return;");
                let _ = writeln!(s, "            }}");
                let _ = writeln!(s, "        }}");
                let _ = writeln!(s, "    }}");
            }

            // 2. Seeded SplitMix64 samples.
            let _ = writeln!(s, "    let mut rng: u64 = {}u64;", config.seed);
            let _ = writeln!(s, "    let target_samples: u64 = {};", config.samples);
            let _ = writeln!(s, "    let mut draws: u64 = 0;");
            let _ = writeln!(
                s,
                "    let max_draws: u64 = target_samples.saturating_mul(8).max(1);"
            );
            let _ = writeln!(
                s,
                "    while checked < target_samples && draws < max_draws {{"
            );
            let _ = writeln!(s, "        draws += 1;");
            for p in params {
                let expr = match p.ty {
                    ScalarType::Bool => "(splitmix64(&mut rng) & 1) == 1".to_owned(),
                    ScalarType::U8 => "(splitmix64(&mut rng) & 0xff) as u8".to_owned(),
                    ScalarType::U16 => "(splitmix64(&mut rng) & 0xffff) as u16".to_owned(),
                    ScalarType::U32 => "(splitmix64(&mut rng) & 0xffff_ffff) as u32".to_owned(),
                    ScalarType::U64 => "splitmix64(&mut rng)".to_owned(),
                    ScalarType::I8 => "((splitmix64(&mut rng) & 0xff) as u8) as i8".to_owned(),
                    ScalarType::I16 => "((splitmix64(&mut rng) & 0xffff) as u16) as i16".to_owned(),
                    ScalarType::I32 => {
                        "((splitmix64(&mut rng) & 0xffff_ffff) as u32) as i32".to_owned()
                    }
                    ScalarType::I64 => "splitmix64(&mut rng) as i64".to_owned(),
                };
                let _ = writeln!(s, "        let {} = {expr};", p.name);
            }
            let _ = writeln!(s, "        if domain_ok({}) {{", call_args.join(", "));
            let _ = writeln!(s, "            checked += 1;");
            let _ = writeln!(
                s,
                "            if let Some((ro, vo)) = eval_pair({}) {{",
                call_args.join(", ")
            );
            let to_strings: Vec<String> = params
                .iter()
                .map(|p| format!("{}.to_string()", p.name))
                .collect();
            let _ = writeln!(
                s,
                "                print_diverged(checked, &[{}], &ro, &vo);",
                to_strings.join(", ")
            );
            let _ = writeln!(s, "                return;");
            let _ = writeln!(s, "            }}");
            let _ = writeln!(s, "        }}");
            let _ = writeln!(s, "    }}");
        }
    }

    s.push_str("    println!(\"{{\\\"diverged\\\":false,\\\"checked\\\":{checked}}}\");\n");
    s.push_str("}\n");
    s
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::protocol::ParamSpec;

    #[test]
    fn exhaustive_mode_for_u8_and_u16() {
        let sig_u8 = Signature {
            params: vec![
                ParamSpec {
                    name: "x".into(),
                    ty: ScalarType::U8,
                },
                ParamSpec {
                    name: "lo".into(),
                    ty: ScalarType::U8,
                },
                ParamSpec {
                    name: "hi".into(),
                    ty: ScalarType::U8,
                },
            ],
            return_ty: ScalarType::U8,
        };
        assert_eq!(decide_search_mode(&sig_u8), SearchMode::Exhaustive);
        assert_eq!(domain_cardinality(&sig_u8), 16_777_216);

        let sig_u16 = Signature {
            params: vec![ParamSpec {
                name: "x".into(),
                ty: ScalarType::U16,
            }],
            return_ty: ScalarType::Bool,
        };
        assert_eq!(decide_search_mode(&sig_u16), SearchMode::Exhaustive);

        let sig_u32 = Signature {
            params: vec![ParamSpec {
                name: "a".into(),
                ty: ScalarType::U32,
            }],
            return_ty: ScalarType::U32,
        };
        assert_eq!(decide_search_mode(&sig_u32), SearchMode::Sampled);
    }

    #[test]
    fn finds_witness_on_weak_u8_clamp() {
        let target = TargetSpec {
            crate_name: "clamp_u8".into(),
            function: "clamp".into(),
            domain_predicate: "lo <= hi".into(),
            domain_predicate_sha256: sha256_bytes(b"lo <= hi"),
            signature: Signature {
                params: vec![
                    ParamSpec {
                        name: "x".into(),
                        ty: ScalarType::U8,
                    },
                    ParamSpec {
                        name: "lo".into(),
                        ty: ScalarType::U8,
                    },
                    ParamSpec {
                        name: "hi".into(),
                        ty: ScalarType::U8,
                    },
                ],
                return_ty: ScalarType::U8,
            },
        };
        let reference = "pub fn clamp(x: u8, lo: u8, hi: u8) -> u8 { if x < lo { lo } else if x > hi { hi } else { x } }";
        let rival = "pub fn clamp(_x: u8, lo: u8, _hi: u8) -> u8 { lo }";
        let out = run_differential(&target, reference, rival, &DiffConfig::default()).unwrap();
        assert!(out.diverged);
        assert_eq!(out.search.mode, SearchMode::Exhaustive);
        assert!(out.witness_input.is_some());
    }

    #[test]
    fn truncates_long_panic_message_for_mayflybox_tail() {
        let target = TargetSpec {
            crate_name: "clamp_u8".into(),
            function: "clamp".into(),
            domain_predicate: "lo <= hi".into(),
            domain_predicate_sha256: sha256_bytes(b"lo <= hi"),
            signature: Signature {
                params: vec![
                    ParamSpec {
                        name: "x".into(),
                        ty: ScalarType::U8,
                    },
                    ParamSpec {
                        name: "lo".into(),
                        ty: ScalarType::U8,
                    },
                    ParamSpec {
                        name: "hi".into(),
                        ty: ScalarType::U8,
                    },
                ],
                return_ty: ScalarType::U8,
            },
        };
        let reference = "pub fn clamp(x: u8, lo: u8, hi: u8) -> u8 { if x < lo { lo } else if x > hi { hi } else { x } }";
        let rival =
            "pub fn clamp(_x: u8, _lo: u8, _hi: u8) -> u8 { panic!(\"{}\", \"x\".repeat(5000)) }";
        let out = run_differential(&target, reference, rival, &DiffConfig::default()).unwrap();
        assert!(out.diverged);
        let rival_out = out.rival_output.expect("missing rival output");
        assert_eq!(rival_out.kind, "panic");
        let msg = rival_out.message.expect("missing rival panic message");
        assert!(msg.ends_with("..."));
        assert!(msg.chars().count() <= 259);
    }
}
