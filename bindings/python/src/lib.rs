use std::path::PathBuf;

use pyo3::exceptions::PyRuntimeError;
use pyo3::prelude::*;

use specbreak::badge::{render_svg, to_shields_endpoint};
use specbreak::diff::{run_differential, DiffConfig};
use specbreak::judge::{CommandJudge, DockerJudge, JudgeBackend, LocalJudge, ReplayJudge};
use specbreak::protocol::{
    canonical_json_string, schema_by_name, JudgeRequest, JudgeRequestKind, Manifest,
    NormalizationProfile, TargetSpec, ANNEAL_PIN,
};
use specbreak::receipt::Receipt;
use specbreak::witness::{verify_path, write_bundle, BundleInput, Witness};
use specbreak::{run_round, RunOptions};

fn to_py_err(err: specbreak::error::SpecbreakError) -> PyErr {
    let code = err.exit_code();
    PyRuntimeError::new_err(format!("[exit:{code}] {err}"))
}

#[pyfunction]
fn anneal_pin() -> &'static str {
    ANNEAL_PIN
}

#[pyfunction]
fn canonical_json(raw_json: &str) -> PyResult<String> {
    let val: serde_json::Value = serde_json::from_str(raw_json)
        .map_err(|e| PyRuntimeError::new_err(format!("[exit:2] invalid JSON: {e}")))?;
    canonical_json_string(&val).map_err(to_py_err)
}

#[pyfunction]
fn schema_json(name: &str) -> PyResult<String> {
    let s = schema_by_name(name).map_err(to_py_err)?;
    Ok(s.to_owned())
}

#[pyfunction]
fn load_profile_json(id_or_path: &str) -> PyResult<String> {
    let p = NormalizationProfile::load(id_or_path).map_err(to_py_err)?;
    canonical_json_string(&p).map_err(to_py_err)
}

#[pyfunction]
fn load_manifest_json(path: &str) -> PyResult<String> {
    let m = Manifest::load(&PathBuf::from(path)).map_err(to_py_err)?;
    let val = serde_json::json!({
        "target": m.to_target_spec(),
        "samples": m.samples,
        "seed": m.seed,
        "budget_usd": m.budget_usd,
        "raw_toml": std::fs::read_to_string(path).unwrap_or_default(),
    });
    canonical_json_string(&val).map_err(to_py_err)
}

#[pyfunction]
#[pyo3(signature = (
    out_dir,
    receipt_json,
    witness_json,
    spec_lean,
    proof_lean,
    reference_rs,
    rival_rs,
    rival_proof_lean,
    spec_anneal_receipt_json,
    rival_anneal_receipt_json,
    manifest_toml
))]
#[allow(clippy::too_many_arguments)]
fn write_bundle_json(
    out_dir: &str,
    receipt_json: &str,
    witness_json: &str,
    spec_lean: &str,
    proof_lean: &str,
    reference_rs: &str,
    rival_rs: Option<&str>,
    rival_proof_lean: Option<&str>,
    spec_anneal_receipt_json: Option<&str>,
    rival_anneal_receipt_json: Option<&str>,
    manifest_toml: &str,
) -> PyResult<()> {
    let mut receipt: Receipt = serde_json::from_str(receipt_json)
        .map_err(|e| PyRuntimeError::new_err(format!("[exit:2] invalid receipt JSON: {e}")))?;
    receipt = receipt.finalize().map_err(to_py_err)?;
    let witness: Witness = serde_json::from_str(witness_json)
        .map_err(|e| PyRuntimeError::new_err(format!("[exit:2] invalid witness JSON: {e}")))?;
    let spec_rec: Option<serde_json::Value> = spec_anneal_receipt_json
        .map(serde_json::from_str)
        .transpose()
        .map_err(|e| PyRuntimeError::new_err(format!("[exit:2] invalid spec anneal JSON: {e}")))?;
    let rival_rec: Option<serde_json::Value> = rival_anneal_receipt_json
        .map(serde_json::from_str)
        .transpose()
        .map_err(|e| PyRuntimeError::new_err(format!("[exit:2] invalid rival anneal JSON: {e}")))?;

    write_bundle(
        &PathBuf::from(out_dir),
        &BundleInput {
            receipt: &receipt,
            witness: &witness,
            spec_lean,
            proof_lean,
            reference_rs,
            rival_rs,
            rival_proof_lean,
            spec_anneal_receipt: spec_rec.as_ref(),
            rival_anneal_receipt: rival_rec.as_ref(),
            manifest_toml,
        },
    )
    .map_err(to_py_err)?;
    Ok(())
}

#[pyfunction]
fn finalize_receipt_json(receipt_json: &str) -> PyResult<String> {
    let receipt: Receipt = serde_json::from_str(receipt_json)
        .map_err(|e| PyRuntimeError::new_err(format!("[exit:2] invalid receipt JSON: {e}")))?;
    let finalized = receipt.finalize().map_err(to_py_err)?;
    canonical_json_string(&finalized).map_err(to_py_err)
}

#[pyfunction]
fn judge_verify_json(judge_json: &str, request_json: &str) -> PyResult<String> {
    let cfg: serde_json::Value = serde_json::from_str(judge_json)
        .map_err(|e| PyRuntimeError::new_err(format!("[exit:2] invalid judge config: {e}")))?;
    let req: JudgeRequest = serde_json::from_str(request_json)
        .map_err(|e| PyRuntimeError::new_err(format!("[exit:2] invalid judge request: {e}")))?;

    let kind = cfg.get("kind").and_then(|v| v.as_str()).unwrap_or("");
    let resp = match kind {
        "docker" => {
            let image = cfg
                .get("image")
                .and_then(|v| v.as_str())
                .unwrap_or(specbreak::judge::DEFAULT_DOCKER_IMAGE);
            DockerJudge::new(image).verify(&req).map_err(to_py_err)?
        }
        "command" => {
            let cmd = cfg
                .get("command")
                .and_then(|v| v.as_str())
                .ok_or_else(|| PyRuntimeError::new_err("[exit:2] missing command"))?;
            CommandJudge::new(cmd).verify(&req).map_err(to_py_err)?
        }
        "local" => LocalJudge::default().verify(&req).map_err(to_py_err)?,
        "replay" => {
            let bundle = cfg
                .get("bundle_dir")
                .and_then(|v| v.as_str())
                .ok_or_else(|| PyRuntimeError::new_err("[exit:2] missing bundle_dir"))?;
            ReplayJudge::from_bundle_dir(&PathBuf::from(bundle))
                .map_err(to_py_err)?
                .verify(&req)
                .map_err(to_py_err)?
        }
        other => {
            return Err(PyRuntimeError::new_err(format!(
                "[exit:2] unknown judge kind '{other}'"
            )))
        }
    };
    canonical_json_string(&resp).map_err(to_py_err)
}

#[pyfunction]
fn run_differential_json(
    target_json: &str,
    reference_rs: &str,
    rival_rs: &str,
    samples: u64,
    seed: u64,
) -> PyResult<String> {
    let target: TargetSpec = serde_json::from_str(target_json)
        .map_err(|e| PyRuntimeError::new_err(format!("[exit:2] invalid target JSON: {e}")))?;
    let out = run_differential(
        &target,
        reference_rs,
        rival_rs,
        &DiffConfig {
            samples,
            seed,
            ..DiffConfig::default()
        },
    )
    .map_err(to_py_err)?;
    let val = serde_json::json!({
        "diverged": out.diverged,
        "witness_input": out.witness_input,
        "reference_output": out.reference_output,
        "rival_output": out.rival_output,
        "search": out.search,
        "sandbox_used": out.sandbox_used.as_str(),
    });
    canonical_json_string(&val).map_err(to_py_err)
}

#[pyfunction]
#[pyo3(signature = (manifest_path, judge_json, out_dir, allow_same_family))]
fn run_round_manifest_json(
    manifest_path: &str,
    judge_json: &str,
    out_dir: Option<&str>,
    allow_same_family: bool,
) -> PyResult<String> {
    let cfg: serde_json::Value = serde_json::from_str(judge_json)
        .map_err(|e| PyRuntimeError::new_err(format!("[exit:2] invalid judge config: {e}")))?;
    let kind = cfg.get("kind").and_then(|v| v.as_str()).unwrap_or("docker");
    let backend: Box<dyn JudgeBackend> = match kind {
        "docker" => Box::new(DockerJudge::new(
            cfg.get("image")
                .and_then(|v| v.as_str())
                .unwrap_or(specbreak::judge::DEFAULT_DOCKER_IMAGE),
        )),
        "command" => Box::new(CommandJudge::new(
            cfg.get("command")
                .and_then(|v| v.as_str())
                .ok_or_else(|| PyRuntimeError::new_err("[exit:2] missing command"))?,
        )),
        "local" => Box::new(LocalJudge::default()),
        "replay" => Box::new(
            ReplayJudge::from_bundle_dir(&PathBuf::from(
                cfg.get("bundle_dir")
                    .and_then(|v| v.as_str())
                    .ok_or_else(|| PyRuntimeError::new_err("[exit:2] missing bundle_dir"))?,
            ))
            .map_err(to_py_err)?,
        ),
        other => {
            return Err(PyRuntimeError::new_err(format!(
                "[exit:2] unknown judge kind '{other}'"
            )))
        }
    };
    let opts = RunOptions {
        manifest_path: PathBuf::from(manifest_path),
        out_dir: out_dir.map(PathBuf::from),
        profile: None,
        allow_same_family,
        spec_family: None,
        spec_model: None,
        breaker_family: None,
        breaker_model: None,
        samples: None,
        seed: None,
        tokens_in: None,
        tokens_out: None,
        attempts: None,
        cost_usd: None,
        rival_override: None,
        rival_proof_override: None,
    };
    let outcome = run_round(&opts, backend.as_ref()).map_err(to_py_err)?;
    canonical_json_string(&outcome).map_err(to_py_err)
}

#[pyfunction]
fn verify_bundle_json(path: &str) -> PyResult<String> {
    let report = verify_path(&PathBuf::from(path)).map_err(to_py_err)?;
    canonical_json_string(&report).map_err(to_py_err)
}

#[pyfunction]
fn badge_from_receipt_json(receipt_path: &str) -> PyResult<String> {
    let p = PathBuf::from(receipt_path);
    if !p.is_file() {
        return Err(PyRuntimeError::new_err(format!(
            "[exit:66] missing receipt file: {receipt_path}"
        )));
    }
    let raw = std::fs::read(&p)
        .map_err(|e| PyRuntimeError::new_err(format!("[exit:2] read error: {e}")))?;
    let rec: Receipt = serde_json::from_slice(&raw)
        .map_err(|e| PyRuntimeError::new_err(format!("[exit:2] invalid receipt: {e}")))?;
    rec.validate().map_err(to_py_err)?;
    let svg = render_svg(&rec.badge);
    let endpoint = to_shields_endpoint(&rec.badge);
    let out = serde_json::json!({
        "badge": rec.badge,
        "endpoint": endpoint,
        "svg": svg,
    });
    canonical_json_string(&out).map_err(to_py_err)
}

#[pyfunction]
fn make_judge_request_json(
    kind: &str,
    crate_name: &str,
    function: &str,
    rust_source: &str,
    spec_lean: &str,
    proof_lean: &str,
    timeout_secs: u64,
) -> PyResult<String> {
    let k = match kind {
        "verify_spec" => JudgeRequestKind::VerifySpec,
        "verify_rival" => JudgeRequestKind::VerifyRival,
        other => {
            return Err(PyRuntimeError::new_err(format!(
                "[exit:2] unknown kind '{other}'"
            )))
        }
    };
    let req = JudgeRequest {
        schema: specbreak::protocol::JUDGE_SCHEMA.to_owned(),
        kind: k,
        crate_name: crate_name.to_owned(),
        function: function.to_owned(),
        rust_source: rust_source.to_owned(),
        spec_lean: spec_lean.to_owned(),
        proof_lean: proof_lean.to_owned(),
        timeout_secs,
    };
    canonical_json_string(&req).map_err(to_py_err)
}

#[pymodule]
fn _native(m: &Bound<'_, PyModule>) -> PyResult<()> {
    m.add_function(wrap_pyfunction!(anneal_pin, m)?)?;
    m.add_function(wrap_pyfunction!(canonical_json, m)?)?;
    m.add_function(wrap_pyfunction!(schema_json, m)?)?;
    m.add_function(wrap_pyfunction!(load_profile_json, m)?)?;
    m.add_function(wrap_pyfunction!(load_manifest_json, m)?)?;
    m.add_function(wrap_pyfunction!(write_bundle_json, m)?)?;
    m.add_function(wrap_pyfunction!(finalize_receipt_json, m)?)?;
    m.add_function(wrap_pyfunction!(judge_verify_json, m)?)?;
    m.add_function(wrap_pyfunction!(run_differential_json, m)?)?;
    m.add_function(wrap_pyfunction!(run_round_manifest_json, m)?)?;
    m.add_function(wrap_pyfunction!(verify_bundle_json, m)?)?;
    m.add_function(wrap_pyfunction!(badge_from_receipt_json, m)?)?;
    m.add_function(wrap_pyfunction!(make_judge_request_json, m)?)?;
    Ok(())
}
