use std::fmt::Write as _;
use std::path::Path;

use serde::{Deserialize, Serialize};

use crate::diff::{run_differential, DiffConfig};
use crate::error::{Result, SpecbreakError};
use crate::judge::validate_anneal_receipt_v3;
use crate::protocol::{
    canonical_json_bytes, sha256_bytes, sha256_canonical, AnnealReceiptsPair, BreakCost,
    EvalResult, FlighttapeDigests, ScalarValue, SeatsPair, Verdict, ANNEAL_PIN, WITNESS_SCHEMA,
};
use crate::receipt::Receipt;

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct WitnessDigests {
    pub spec_sha256: String,
    pub spec_proof_sha256: String,
    pub reference_sha256: String,
    pub rival_sha256: Option<String>,
    pub rival_proof_sha256: Option<String>,
    pub domain_predicate_sha256: String,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct Witness {
    pub schema: String,
    pub round_id: String,
    pub anneal_tag: String,
    pub verdict: Verdict,
    pub anneal_receipts: AnnealReceiptsPair,
    pub digests: WitnessDigests,
    pub input_vector: Option<Vec<ScalarValue>>,
    pub reference_output: Option<EvalResult>,
    pub rival_output: Option<EvalResult>,
    pub seed: u64,
    pub seats: SeatsPair,
    pub flighttape_digests: FlighttapeDigests,
    pub budget_used: BreakCost,
}

impl Witness {
    pub fn canonical_sha256(&self) -> Result<String> {
        sha256_canonical(self)
    }
}

pub struct BundleInput<'a> {
    pub receipt: &'a Receipt,
    pub witness: &'a Witness,
    pub spec_lean: &'a str,
    pub proof_lean: &'a str,
    pub reference_rs: &'a str,
    pub rival_rs: Option<&'a str>,
    pub rival_proof_lean: Option<&'a str>,
    pub spec_anneal_receipt: Option<&'a serde_json::Value>,
    pub rival_anneal_receipt: Option<&'a serde_json::Value>,
    pub manifest_toml: &'a str,
}

pub fn write_bundle(dir: &Path, input: &BundleInput<'_>) -> Result<()> {
    let records_dir = dir.join("records");
    let sources_dir = dir.join("sources");
    std::fs::create_dir_all(&records_dir)?;
    std::fs::create_dir_all(&sources_dir)?;

    let mut evidence_files: Vec<(String, Vec<u8>)> = Vec::new();

    let mut add_file = |rel: &str, bytes: Vec<u8>| -> Result<()> {
        let full = dir.join(rel);
        std::fs::write(&full, &bytes)?;
        evidence_files.push((rel.to_owned(), bytes));
        Ok(())
    };

    let mut receipt_bytes = canonical_json_bytes(input.receipt)?;
    receipt_bytes.push(b'\n');
    add_file("receipt.json", receipt_bytes.clone())?;
    add_file("records/specbreak-round.json", receipt_bytes)?;

    let mut witness_bytes = canonical_json_bytes(input.witness)?;
    witness_bytes.push(b'\n');
    add_file("witness.json", witness_bytes)?;

    if let Some(val) = input.spec_anneal_receipt {
        let mut bytes = canonical_json_bytes(val)?;
        bytes.push(b'\n');
        add_file("records/spec-anneal-receipt.json", bytes)?;
    }
    if let Some(val) = input.rival_anneal_receipt {
        let mut bytes = canonical_json_bytes(val)?;
        bytes.push(b'\n');
        add_file("records/rival-anneal-receipt.json", bytes)?;
    }

    add_file("sources/Spec.lean", input.spec_lean.as_bytes().to_vec())?;
    add_file("sources/Proof.lean", input.proof_lean.as_bytes().to_vec())?;
    add_file(
        "sources/reference.rs",
        input.reference_rs.as_bytes().to_vec(),
    )?;
    if let Some(rival_rs) = input.rival_rs {
        add_file("sources/rival.rs", rival_rs.as_bytes().to_vec())?;
    }
    if let Some(rival_proof) = input.rival_proof_lean {
        add_file("sources/rival_proof.lean", rival_proof.as_bytes().to_vec())?;
    }
    add_file("specbreak.toml", input.manifest_toml.as_bytes().to_vec())?;

    let mut report = String::new();
    let _ = writeln!(report, "# specbreak round bundle");
    let _ = writeln!(report);
    let _ = writeln!(
        report,
        "- Target: `{}::{}`",
        input.receipt.target.crate_name, input.receipt.target.function
    );
    let _ = writeln!(report, "- Verdict: `{}`", input.receipt.verdict.as_str());
    let _ = writeln!(report, "- Anneal pin: `{ANNEAL_PIN}`");
    let _ = writeln!(report, "- Search: `{}`", input.receipt.search.statement);
    let _ = writeln!(report);
    let _ = writeln!(report, "## Evidence Markers");
    let _ = writeln!(report);
    for (rel, bytes) in &evidence_files {
        let hex_digest = sha256_bytes(bytes);
        let _ = writeln!(report, "[evidence: exists {rel}]");
        let _ = writeln!(report, "[evidence: sha256 {rel} == {hex_digest}]");
    }
    std::fs::write(dir.join("report.md"), report)?;

    Ok(())
}

#[derive(Debug, Clone, Serialize)]
pub struct VerifyReport {
    pub ok: bool,
    pub path: String,
    pub receipt_id: String,
    pub witness_sha256: Option<String>,
    pub verdict: Verdict,
    pub replayed_differential: bool,
    pub checks: Vec<String>,
}

/// Verify a single receipt JSON file or a full bundle directory offline using the `replay` backend.
pub fn verify_path(path: &Path) -> Result<VerifyReport> {
    if !path.exists() {
        return Err(SpecbreakError::MissingInput(path.display().to_string()));
    }

    if path.is_file() {
        let raw = std::fs::read(path)?;
        let receipt: Receipt = serde_json::from_slice(&raw).map_err(|e| {
            SpecbreakError::MalformedInput(format!("invalid receipt {}: {e}", path.display()))
        })?;
        receipt.validate()?;
        return Ok(VerifyReport {
            ok: true,
            path: path.display().to_string(),
            receipt_id: receipt.receipt_id.clone(),
            witness_sha256: receipt.witness.as_ref().map(|w| w.witness_sha256.clone()),
            verdict: receipt.verdict,
            replayed_differential: false,
            checks: vec![
                "receipt schema valid".to_owned(),
                "canonical receipt_id digest verified".to_owned(),
            ],
        });
    }

    let receipt_path = path.join("receipt.json");
    let witness_path = path.join("witness.json");
    let report_path = path.join("report.md");
    for p in [&receipt_path, &witness_path, &report_path] {
        if !p.exists() {
            return Err(SpecbreakError::MissingInput(p.display().to_string()));
        }
    }

    let mut checks = Vec::new();
    let receipt: Receipt = serde_json::from_slice(&std::fs::read(&receipt_path)?)
        .map_err(|e| SpecbreakError::MalformedInput(format!("invalid receipt.json: {e}")))?;
    receipt.validate()?;
    checks.push("receipt schema and receipt_id verified".to_owned());

    let witness: Witness = serde_json::from_slice(&std::fs::read(&witness_path)?)
        .map_err(|e| SpecbreakError::MalformedInput(format!("invalid witness.json: {e}")))?;
    if witness.schema != WITNESS_SCHEMA {
        return Err(SpecbreakError::VerifyFailed(format!(
            "unexpected witness schema '{}'",
            witness.schema
        )));
    }
    let witness_sha = witness.canonical_sha256()?;
    if let Some(rw) = &receipt.witness {
        if rw.witness_sha256 != witness_sha {
            return Err(SpecbreakError::VerifyFailed(format!(
                "witness_sha256 mismatch: receipt={} computed={witness_sha}",
                rw.witness_sha256
            )));
        }
    }
    checks.push("witness schema and witness_sha256 verified".to_owned());

    // Check every evidence marker in report.md
    let report_text = std::fs::read_to_string(&report_path)?;
    for line in report_text.lines() {
        let trimmed = line.trim();
        if let Some(rest) = trimmed.strip_prefix("[evidence: exists ") {
            if let Some(rel) = rest.strip_suffix(']') {
                let target = path.join(rel);
                if !target.exists() {
                    return Err(SpecbreakError::VerifyFailed(format!(
                        "missing evidence path: {rel}"
                    )));
                }
            }
        } else if let Some(rest) = trimmed.strip_prefix("[evidence: sha256 ") {
            if let Some(inner) = rest.strip_suffix(']') {
                if let Some((rel, expected_hex)) = inner.split_once(" == ") {
                    let target = path.join(rel);
                    if !target.exists() {
                        return Err(SpecbreakError::VerifyFailed(format!(
                            "missing evidence path for sha256 check: {rel}"
                        )));
                    }
                    let actual_hex = sha256_bytes(&std::fs::read(&target)?);
                    if actual_hex != expected_hex.trim() {
                        return Err(SpecbreakError::VerifyFailed(format!(
                            "evidence digest mismatch for {rel}: expected {expected_hex}, got {actual_hex}"
                        )));
                    }
                }
            }
        }
    }
    checks.push("report.md evidence markers verified".to_owned());

    // Verify source digests
    let spec_bytes = std::fs::read(path.join("sources/Spec.lean"))?;
    let proof_bytes = std::fs::read(path.join("sources/Proof.lean"))?;
    let ref_bytes = std::fs::read(path.join("sources/reference.rs"))?;
    if sha256_bytes(&spec_bytes) != receipt.spec_sha256
        || sha256_bytes(&spec_bytes) != witness.digests.spec_sha256
    {
        return Err(SpecbreakError::VerifyFailed(
            "Spec.lean digest mismatch".to_owned(),
        ));
    }
    if sha256_bytes(&proof_bytes) != witness.digests.spec_proof_sha256 {
        return Err(SpecbreakError::VerifyFailed(
            "Proof.lean digest mismatch".to_owned(),
        ));
    }
    if sha256_bytes(&ref_bytes) != receipt.reference_sha256
        || sha256_bytes(&ref_bytes) != witness.digests.reference_sha256
    {
        return Err(SpecbreakError::VerifyFailed(
            "reference.rs digest mismatch".to_owned(),
        ));
    }
    checks.push("source digests verified".to_owned());

    // Verify anneal receipts if recorded
    if let Some(spec_summary) = &receipt.anneal_receipts.spec {
        let p = path.join("records/spec-anneal-receipt.json");
        if !p.is_file() {
            return Err(SpecbreakError::VerifyFailed(
                "missing records/spec-anneal-receipt.json".to_owned(),
            ));
        }
        let val: serde_json::Value = serde_json::from_slice(&std::fs::read(&p)?)
            .map_err(|e| SpecbreakError::MalformedInput(e.to_string()))?;
        let summary = validate_anneal_receipt_v3(&val).map_err(|errs| {
            SpecbreakError::VerifyFailed(format!(
                "recorded spec anneal receipt invalid: {}",
                errs.join("; ")
            ))
        })?;
        if summary.sha256 != spec_summary.sha256 {
            return Err(SpecbreakError::VerifyFailed(
                "spec anneal receipt sha256 mismatch".to_owned(),
            ));
        }
    }
    if let Some(rival_summary) = &receipt.anneal_receipts.rival {
        let p = path.join("records/rival-anneal-receipt.json");
        if !p.is_file() {
            return Err(SpecbreakError::VerifyFailed(
                "missing records/rival-anneal-receipt.json".to_owned(),
            ));
        }
        let val: serde_json::Value = serde_json::from_slice(&std::fs::read(&p)?)
            .map_err(|e| SpecbreakError::MalformedInput(e.to_string()))?;
        let summary = validate_anneal_receipt_v3(&val).map_err(|errs| {
            SpecbreakError::VerifyFailed(format!(
                "recorded rival anneal receipt invalid: {}",
                errs.join("; ")
            ))
        })?;
        if summary.sha256 != rival_summary.sha256 {
            return Err(SpecbreakError::VerifyFailed(
                "rival anneal receipt sha256 mismatch".to_owned(),
            ));
        }
    }
    checks.push("recorded anneal Receipt v3 invariants verified".to_owned());

    // Re-run native differential check if rival.rs exists and verdict is broken/unbroken
    let rival_rs_path = path.join("sources/rival.rs");
    let mut replayed_diff = false;
    if rival_rs_path.is_file() && matches!(receipt.verdict, Verdict::Broken | Verdict::Unbroken) {
        let ref_src = String::from_utf8_lossy(&ref_bytes).into_owned();
        let rival_src = std::fs::read_to_string(&rival_rs_path)?;
        if let Some(expected_rival_sha) = &witness.digests.rival_sha256 {
            if sha256_bytes(rival_src.as_bytes()) != *expected_rival_sha {
                return Err(SpecbreakError::VerifyFailed(
                    "rival.rs digest mismatch".to_owned(),
                ));
            }
        }
        let cfg = DiffConfig {
            samples: receipt.search.samples,
            seed: receipt.search.seed,
            ..DiffConfig::default()
        };
        let diff = run_differential(&receipt.target, &ref_src, &rival_src, &cfg)?;
        let expected_diverged = receipt.verdict == Verdict::Broken;
        if diff.diverged != expected_diverged {
            return Err(SpecbreakError::VerifyFailed(format!(
                "differential replay diverged={} does not match receipt verdict {}",
                diff.diverged,
                receipt.verdict.as_str()
            )));
        }
        if diff.search.boundary_set_sha256 != receipt.search.boundary_set_sha256 {
            return Err(SpecbreakError::VerifyFailed(
                "boundary_set_sha256 mismatch during replay".to_owned(),
            ));
        }
        if let (Some(rw), Some(new_in)) = (&receipt.witness, &diff.witness_input) {
            if &rw.input_vector != new_in {
                return Err(SpecbreakError::VerifyFailed(
                    "replayed witness input differs from receipt witness".to_owned(),
                ));
            }
        }
        replayed_diff = true;
        checks.push("native differential replay matched receipt".to_owned());
    }

    Ok(VerifyReport {
        ok: true,
        path: path.display().to_string(),
        receipt_id: receipt.receipt_id,
        witness_sha256: Some(witness_sha),
        verdict: receipt.verdict,
        replayed_differential: replayed_diff,
        checks,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::protocol::canonical_json_bytes;

    #[test]
    fn round_trips_witness_vector_byte_for_byte() {
        let raw = std::fs::read("schemas/vectors/witness-01-broken.json").unwrap();
        let parsed: Witness = serde_json::from_slice(&raw).unwrap();
        let mut reencoded = canonical_json_bytes(&parsed).unwrap();
        reencoded.push(b'\n');
        assert_eq!(reencoded, raw);
    }
}
