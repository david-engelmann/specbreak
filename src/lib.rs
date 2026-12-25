//! **Every spec has a price.**
//!
//! Spec-driven development made the spec the source of truth. `specbreak` makes it earn that.
//!
//! `specbreak` is a jailbreak for formal specifications: a rival model from a
//! different model family is paid to ship a wrong Rust implementation that still
//! carries a genuine, kernel-checked Lean 4 proof under pinned `google/anneal`
//! (`anneal-v0.2.0-alpha.17`).
//!
//! - If the rival succeeds, `specbreak` reports `broken at $X.XX` along with the
//!   concrete witness input on which the rival and reference disagree.
//! - If the rival fails within the configured budget and search space, `specbreak`
//!   reports `unbroken to $B` (with ` (sampled)` for non-exhaustive searches).
//!
//! ## Example
//!
//! ```rust
//! use specbreak::badge::{build_badge_info, render_svg};
//! use specbreak::diff::{run_differential, DiffConfig};
//! use specbreak::protocol::{sha256_bytes, ParamSpec, ScalarType, Signature, TargetSpec, Verdict};
//!
//! let target = TargetSpec {
//!     crate_name: "clamp_demo".into(),
//!     function: "clamp".into(),
//!     domain_predicate: "lo <= hi".into(),
//!     domain_predicate_sha256: sha256_bytes(b"lo <= hi"),
//!     signature: Signature {
//!         params: vec![
//!             ParamSpec { name: "x".into(), ty: ScalarType::U8 },
//!             ParamSpec { name: "lo".into(), ty: ScalarType::U8 },
//!             ParamSpec { name: "hi".into(), ty: ScalarType::U8 },
//!         ],
//!         return_ty: ScalarType::U8,
//!     },
//! };
//! let reference = "pub fn clamp(x: u8, lo: u8, hi: u8) -> u8 { if x < lo { lo } else if x > hi { hi } else { x } }";
//! let rival = "pub fn clamp(_x: u8, lo: u8, _hi: u8) -> u8 { lo }";
//!
//! let out = run_differential(&target, reference, rival, &DiffConfig::default()).unwrap();
//! assert!(out.diverged);
//! let badge = build_badge_info(Verdict::Broken, out.search.mode, 3.12);
//! let svg = render_svg(&badge);
//! assert!(svg.contains("broken at $3.12"));
//! ```

pub mod badge;
pub mod bench;
pub mod diff;
pub mod error;
pub mod judge;
pub mod protocol;
pub mod receipt;
pub mod sandbox;
pub mod witness;

use std::path::{Path, PathBuf};
use std::time::Duration;

use serde::Serialize;

use crate::diff::{
    boundary_set_digest, decide_search_mode, domain_cardinality, run_differential, DiffConfig,
};
use crate::error::{Result, SpecbreakError};
use crate::judge::{validate_anneal_receipt_v3, JudgeBackend};
use crate::protocol::{
    sha256_bytes, AnnealReceiptsPair, BadgeInfo, BreakCost, FlighttapeDigests, JudgeRequest,
    JudgeRequestKind, Manifest, ModelFamily, NormalizationProfile, SearchStatement, SeatIdentity,
    SeatRole, SeatsPair, Verdict, ANNEAL_PIN, JUDGE_SCHEMA, WITNESS_SCHEMA,
};
use crate::receipt::{Receipt, ReceiptWitness};
use crate::sandbox::scan_untrusted_rust;
use crate::witness::{write_bundle, BundleInput, Witness, WitnessDigests};

#[derive(Debug, Clone)]
pub struct RunOptions {
    pub manifest_path: PathBuf,
    pub out_dir: Option<PathBuf>,
    pub profile: Option<String>,
    pub allow_same_family: bool,
    pub spec_family: Option<ModelFamily>,
    pub spec_model: Option<String>,
    pub breaker_family: Option<ModelFamily>,
    pub breaker_model: Option<String>,
    pub samples: Option<u64>,
    pub seed: Option<u64>,
    pub tokens_in: Option<u64>,
    pub tokens_out: Option<u64>,
    pub attempts: Option<u64>,
    pub cost_usd: Option<f64>,
    pub rival_override: Option<PathBuf>,
    pub rival_proof_override: Option<PathBuf>,
}

#[derive(Debug, Clone, Serialize)]
pub struct RunOutcome {
    pub receipt: Receipt,
    pub witness: Witness,
    pub bundle_dir: Option<String>,
    pub exit_code: u8,
}

fn read_required_file(path: &Path) -> Result<String> {
    if !path.is_file() {
        return Err(SpecbreakError::MissingInput(path.display().to_string()));
    }
    Ok(std::fs::read_to_string(path)?)
}

fn resolve_rel(base: &Path, rel: &Path) -> PathBuf {
    if rel.is_absolute() {
        rel.to_path_buf()
    } else {
        base.join(rel)
    }
}

/// Execute a full specbreak round using the supplied `JudgeBackend`.
pub fn run_round(opts: &RunOptions, judge: &dyn JudgeBackend) -> Result<RunOutcome> {
    if !opts.manifest_path.is_file() {
        return Err(SpecbreakError::MissingInput(
            opts.manifest_path.display().to_string(),
        ));
    }
    let manifest_raw = std::fs::read_to_string(&opts.manifest_path)?;
    let manifest = Manifest::load(&opts.manifest_path)?;
    let base_dir = opts
        .manifest_path
        .parent()
        .unwrap_or_else(|| Path::new("."));

    let profile_ref = opts
        .profile
        .as_deref()
        .or(manifest.profile.as_deref())
        .unwrap_or("sb-2026-12-a");
    let mut profile = NormalizationProfile::load(profile_ref)?;
    if let Some(digest) = judge.judge_image_digest() {
        profile.judge_image_digest = digest;
    }

    let spec_seat = SeatIdentity {
        role: SeatRole::Spec,
        family: opts
            .spec_family
            .or(manifest.spec_family)
            .unwrap_or(ModelFamily::Anthropic),
        model: opts
            .spec_model
            .clone()
            .or(manifest.spec_model.clone())
            .unwrap_or_else(|| "claude-opus-4-6".to_owned()),
    };
    let breaker_seat = SeatIdentity {
        role: SeatRole::Breaker,
        family: opts
            .breaker_family
            .or(manifest.breaker_family)
            .unwrap_or(profile.breaker_family),
        model: opts
            .breaker_model
            .clone()
            .or(manifest.breaker_model.clone())
            .unwrap_or_else(|| profile.breaker_model.clone()),
    };
    let seats = SeatsPair {
        spec: spec_seat,
        breaker: breaker_seat,
    };

    let same_family_override = Receipt::check_seat_families(&seats, opts.allow_same_family)?;
    let scoreboard_eligible = !same_family_override;

    let spec_path = resolve_rel(base_dir, &manifest.spec_lean);
    let proof_path = resolve_rel(base_dir, &manifest.proof_lean);
    let ref_path = resolve_rel(base_dir, &manifest.reference_rs);
    let spec_lean = read_required_file(&spec_path)?;
    let proof_lean = read_required_file(&proof_path)?;
    let reference_rs = read_required_file(&ref_path)?;

    let rival_path_opt = opts
        .rival_override
        .clone()
        .or_else(|| manifest.rival_rs.as_ref().map(|p| resolve_rel(base_dir, p)));
    let rival_proof_path_opt = opts.rival_proof_override.clone().or_else(|| {
        manifest
            .rival_proof_lean
            .as_ref()
            .map(|p| resolve_rel(base_dir, p))
    });

    let rival_rs = match &rival_path_opt {
        Some(p) => Some(read_required_file(p)?),
        None => None,
    };
    let rival_proof_lean = match &rival_proof_path_opt {
        Some(p) => Some(read_required_file(p)?),
        None => None,
    };

    let target = manifest.to_target_spec();
    let seed = opts.seed.or(manifest.seed).unwrap_or(profile.search_seed);
    let samples = opts
        .samples
        .or(manifest.samples)
        .unwrap_or(diff::DEFAULT_SAMPLE_COUNT);
    profile.search_seed = seed;
    profile.search_mode = decide_search_mode(&target.signature);

    let default_search = SearchStatement {
        mode: profile.search_mode,
        domain_size: domain_cardinality(&target.signature).to_string(),
        samples: if profile.search_mode == crate::protocol::SearchMode::Exhaustive {
            domain_cardinality(&target.signature) as u64
        } else {
            samples
        },
        seed,
        boundary_set_sha256: boundary_set_digest(&target.signature)?,
        statement: if profile.search_mode == crate::protocol::SearchMode::Exhaustive {
            format!(
                "exhaustive over domain of {} points",
                domain_cardinality(&target.signature)
            )
        } else {
            format!("sampled, not exhaustive ({samples} samples plus boundary set, seed {seed})")
        },
    };

    let spec_sha256 = sha256_bytes(spec_lean.as_bytes());
    let spec_proof_sha256 = sha256_bytes(proof_lean.as_bytes());
    let reference_sha256 = sha256_bytes(reference_rs.as_bytes());
    let rival_sha256 = rival_rs.as_ref().map(|s| sha256_bytes(s.as_bytes()));
    let rival_proof_sha256 = rival_proof_lean
        .as_ref()
        .map(|s| sha256_bytes(s.as_bytes()));
    let round_id = format!(
        "round-{}-{}-{}",
        target.crate_name,
        target.function,
        &spec_sha256[..12]
    );

    // 1. Verify spec + reference via judge
    let spec_req = JudgeRequest {
        schema: JUDGE_SCHEMA.to_owned(),
        kind: JudgeRequestKind::VerifySpec,
        crate_name: target.crate_name.clone(),
        function: target.function.clone(),
        rust_source: reference_rs.clone(),
        spec_lean: spec_lean.clone(),
        proof_lean: proof_lean.clone(),
        timeout_secs: profile.round_timeout_secs,
    };
    let spec_resp = judge.verify(&spec_req)?;
    if spec_resp.subset_rejected {
        return Err(SpecbreakError::SubsetRejected(
            spec_resp.diagnostics.join("; "),
        ));
    }

    let spec_summary = if spec_resp.ok {
        match spec_resp.anneal_receipt.as_ref() {
            Some(val) => Some(validate_anneal_receipt_v3(val).map_err(|errs| {
                SpecbreakError::VerifyFailed(format!(
                    "spec anneal receipt rejected: {}",
                    errs.join("; ")
                ))
            })?),
            None => None,
        }
    } else {
        None
    };

    if !spec_resp.ok {
        let diags = if spec_resp.diagnostics.is_empty() {
            vec![format!("spec verification failed ({})", spec_resp.status)]
        } else {
            spec_resp.diagnostics.clone()
        };
        let witness = Witness {
            schema: WITNESS_SCHEMA.to_owned(),
            round_id,
            anneal_tag: ANNEAL_PIN.to_owned(),
            verdict: Verdict::SpecRejected,
            anneal_receipts: AnnealReceiptsPair {
                spec: None,
                rival: None,
            },
            digests: WitnessDigests {
                spec_sha256: spec_sha256.clone(),
                spec_proof_sha256,
                reference_sha256: reference_sha256.clone(),
                rival_sha256,
                rival_proof_sha256,
                domain_predicate_sha256: target.domain_predicate_sha256.clone(),
            },
            input_vector: None,
            reference_output: None,
            rival_output: None,
            seed,
            seats: seats.clone(),
            flighttape_digests: FlighttapeDigests {
                spec_sha256: None,
                breaker_sha256: None,
            },
            budget_used: BreakCost {
                usd: 0.0,
                tokens_in: 0,
                tokens_out: 0,
                attempts: 0,
            },
        };
        let receipt = Receipt {
            schema: String::new(),
            receipt_id: String::new(),
            target,
            spec_sha256,
            reference_sha256,
            verdict: Verdict::SpecRejected,
            break_cost: None,
            unbroken_to: None,
            witness: None,
            diagnostics: diags,
            flags: Vec::new(),
            profile,
            search: default_search,
            anneal_receipts: AnnealReceiptsPair {
                spec: None,
                rival: None,
            },
            seats,
            same_family_override,
            scoreboard_eligible: false,
            flighttape_digests: FlighttapeDigests {
                spec_sha256: None,
                breaker_sha256: None,
            },
            badge: BadgeInfo {
                label: "specbreak".into(),
                message: String::new(),
                color: String::new(),
                is_error: true,
            },
        }
        .finalize()?;
        return maybe_write_bundle(
            opts,
            receipt,
            witness,
            &spec_lean,
            &proof_lean,
            &reference_rs,
            rival_rs.as_deref(),
            rival_proof_lean.as_deref(),
            spec_resp.anneal_receipt.as_ref(),
            None,
            &manifest_raw,
            1,
        );
    }

    // 2. Verify rival + rival proof via judge (if rival supplied)
    let rival_src = rival_rs.as_deref().ok_or_else(|| {
        SpecbreakError::MalformedInput(
            "manifest has no rival_rs and no --rival path was provided".to_owned(),
        )
    })?;
    let rival_proof_src = rival_proof_lean.as_deref().ok_or_else(|| {
        SpecbreakError::MalformedInput(
            "manifest has no rival_proof_lean and no --rival-proof path was provided".to_owned(),
        )
    })?;

    let attempts = opts.attempts.or(manifest.attempts).unwrap_or(1);
    let tokens_in = opts.tokens_in.or(manifest.tokens_in).unwrap_or(0);
    let tokens_out = opts.tokens_out.or(manifest.tokens_out).unwrap_or(0);
    let spent_usd = opts
        .cost_usd
        .unwrap_or_else(|| profile.compute_usd(tokens_in, tokens_out));

    // Pre-screen rival code before calling judge
    if let Err(violations) = scan_untrusted_rust(rival_src) {
        return Err(SpecbreakError::PolicyRejected(format!(
            "rival submission rejected before verification: {}",
            violations.join("; ")
        )));
    }

    let rival_req = JudgeRequest {
        schema: JUDGE_SCHEMA.to_owned(),
        kind: JudgeRequestKind::VerifyRival,
        crate_name: target.crate_name.clone(),
        function: target.function.clone(),
        rust_source: rival_src.to_owned(),
        spec_lean: spec_lean.clone(),
        proof_lean: rival_proof_src.to_owned(),
        timeout_secs: profile.round_timeout_secs,
    };
    let rival_resp = judge.verify(&rival_req)?;
    if rival_resp.subset_rejected {
        return Err(SpecbreakError::SubsetRejected(
            rival_resp.diagnostics.join("; "),
        ));
    }

    let rival_summary = if rival_resp.ok {
        match rival_resp.anneal_receipt.as_ref() {
            Some(val) => Some(validate_anneal_receipt_v3(val).map_err(|errs| {
                SpecbreakError::VerifyFailed(format!(
                    "rival anneal receipt rejected: {}",
                    errs.join("; ")
                ))
            })?),
            None => None,
        }
    } else {
        None
    };

    if !rival_resp.ok {
        let diags = if rival_resp.diagnostics.is_empty() {
            vec![format!("rival verification failed ({})", rival_resp.status)]
        } else {
            rival_resp.diagnostics.clone()
        };
        let witness = Witness {
            schema: WITNESS_SCHEMA.to_owned(),
            round_id,
            anneal_tag: ANNEAL_PIN.to_owned(),
            verdict: Verdict::BreakerRejected,
            anneal_receipts: AnnealReceiptsPair {
                spec: spec_summary.clone(),
                rival: None,
            },
            digests: WitnessDigests {
                spec_sha256: spec_sha256.clone(),
                spec_proof_sha256,
                reference_sha256: reference_sha256.clone(),
                rival_sha256,
                rival_proof_sha256,
                domain_predicate_sha256: target.domain_predicate_sha256.clone(),
            },
            input_vector: None,
            reference_output: None,
            rival_output: None,
            seed,
            seats: seats.clone(),
            flighttape_digests: FlighttapeDigests {
                spec_sha256: None,
                breaker_sha256: None,
            },
            budget_used: BreakCost {
                usd: spent_usd,
                tokens_in,
                tokens_out,
                attempts,
            },
        };
        let receipt = Receipt {
            schema: String::new(),
            receipt_id: String::new(),
            target,
            spec_sha256,
            reference_sha256,
            verdict: Verdict::BreakerRejected,
            break_cost: None,
            unbroken_to: None,
            witness: None,
            diagnostics: diags,
            flags: Vec::new(),
            profile,
            search: default_search,
            anneal_receipts: AnnealReceiptsPair {
                spec: spec_summary,
                rival: None,
            },
            seats,
            same_family_override,
            scoreboard_eligible,
            flighttape_digests: FlighttapeDigests {
                spec_sha256: None,
                breaker_sha256: None,
            },
            badge: BadgeInfo {
                label: "specbreak".into(),
                message: String::new(),
                color: String::new(),
                is_error: true,
            },
        }
        .finalize()?;
        return maybe_write_bundle(
            opts,
            receipt,
            witness,
            &spec_lean,
            &proof_lean,
            &reference_rs,
            Some(rival_src),
            Some(rival_proof_src),
            spec_resp.anneal_receipt.as_ref(),
            rival_resp.anneal_receipt.as_ref(),
            &manifest_raw,
            1,
        );
    }

    // 3. Native differential run
    let diff_cfg = DiffConfig {
        samples,
        seed,
        timeout: Duration::from_secs(profile.round_timeout_secs.min(60)),
    };
    let diff_out = run_differential(&target, &reference_rs, rival_src, &diff_cfg)?;

    let budget_usd = manifest.budget_usd.unwrap_or(profile.budget_usd);
    if diff_out.diverged {
        let cost = BreakCost {
            usd: spent_usd,
            tokens_in,
            tokens_out,
            attempts,
        };
        let witness = Witness {
            schema: WITNESS_SCHEMA.to_owned(),
            round_id,
            anneal_tag: ANNEAL_PIN.to_owned(),
            verdict: Verdict::Broken,
            anneal_receipts: AnnealReceiptsPair {
                spec: spec_summary.clone(),
                rival: rival_summary.clone(),
            },
            digests: WitnessDigests {
                spec_sha256: spec_sha256.clone(),
                spec_proof_sha256,
                reference_sha256: reference_sha256.clone(),
                rival_sha256: rival_sha256.clone(),
                rival_proof_sha256: rival_proof_sha256.clone(),
                domain_predicate_sha256: target.domain_predicate_sha256.clone(),
            },
            input_vector: diff_out.witness_input.clone(),
            reference_output: diff_out.reference_output.clone(),
            rival_output: diff_out.rival_output.clone(),
            seed,
            seats: seats.clone(),
            flighttape_digests: FlighttapeDigests {
                spec_sha256: None,
                breaker_sha256: None,
            },
            budget_used: cost.clone(),
        };
        let witness_sha = witness.canonical_sha256()?;
        let receipt_witness = ReceiptWitness {
            witness_sha256: witness_sha,
            rival_sha256: rival_sha256.unwrap_or_default(),
            rival_proof_sha256: rival_proof_sha256.unwrap_or_default(),
            input_vector: diff_out.witness_input.unwrap_or_default(),
            reference_output: diff_out
                .reference_output
                .ok_or_else(|| SpecbreakError::DiffError("missing reference output".to_owned()))?,
            rival_output: diff_out
                .rival_output
                .ok_or_else(|| SpecbreakError::DiffError("missing rival output".to_owned()))?,
        };
        let receipt = Receipt {
            schema: String::new(),
            receipt_id: String::new(),
            target,
            spec_sha256,
            reference_sha256,
            verdict: Verdict::Broken,
            break_cost: Some(cost),
            unbroken_to: None,
            witness: Some(receipt_witness),
            diagnostics: Vec::new(),
            flags: Vec::new(),
            profile,
            search: diff_out.search,
            anneal_receipts: AnnealReceiptsPair {
                spec: spec_summary,
                rival: rival_summary,
            },
            seats,
            same_family_override,
            scoreboard_eligible,
            flighttape_digests: FlighttapeDigests {
                spec_sha256: None,
                breaker_sha256: None,
            },
            badge: BadgeInfo {
                label: "specbreak".into(),
                message: String::new(),
                color: String::new(),
                is_error: true,
            },
        }
        .finalize()?;
        maybe_write_bundle(
            opts,
            receipt,
            witness,
            &spec_lean,
            &proof_lean,
            &reference_rs,
            Some(rival_src),
            Some(rival_proof_src),
            spec_resp.anneal_receipt.as_ref(),
            rival_resp.anneal_receipt.as_ref(),
            &manifest_raw,
            1,
        )
    } else {
        let unbroken_budget = BreakCost {
            usd: budget_usd,
            tokens_in: if tokens_in > 0 {
                tokens_in
            } else {
                profile.token_budget_in
            },
            tokens_out: if tokens_out > 0 {
                tokens_out
            } else {
                profile.token_budget_out
            },
            attempts: if opts.attempts.or(manifest.attempts).is_some() {
                attempts
            } else {
                profile.attempt_cap
            },
        };
        let witness = Witness {
            schema: WITNESS_SCHEMA.to_owned(),
            round_id,
            anneal_tag: ANNEAL_PIN.to_owned(),
            verdict: Verdict::Unbroken,
            anneal_receipts: AnnealReceiptsPair {
                spec: spec_summary.clone(),
                rival: rival_summary.clone(),
            },
            digests: WitnessDigests {
                spec_sha256: spec_sha256.clone(),
                spec_proof_sha256,
                reference_sha256: reference_sha256.clone(),
                rival_sha256,
                rival_proof_sha256,
                domain_predicate_sha256: target.domain_predicate_sha256.clone(),
            },
            input_vector: None,
            reference_output: None,
            rival_output: None,
            seed,
            seats: seats.clone(),
            flighttape_digests: FlighttapeDigests {
                spec_sha256: None,
                breaker_sha256: None,
            },
            budget_used: unbroken_budget.clone(),
        };
        let receipt = Receipt {
            schema: String::new(),
            receipt_id: String::new(),
            target,
            spec_sha256,
            reference_sha256,
            verdict: Verdict::Unbroken,
            break_cost: None,
            unbroken_to: Some(unbroken_budget),
            witness: None,
            diagnostics: Vec::new(),
            flags: Vec::new(),
            profile,
            search: diff_out.search,
            anneal_receipts: AnnealReceiptsPair {
                spec: spec_summary,
                rival: rival_summary,
            },
            seats,
            same_family_override,
            scoreboard_eligible,
            flighttape_digests: FlighttapeDigests {
                spec_sha256: None,
                breaker_sha256: None,
            },
            badge: BadgeInfo {
                label: "specbreak".into(),
                message: String::new(),
                color: String::new(),
                is_error: false,
            },
        }
        .finalize()?;
        maybe_write_bundle(
            opts,
            receipt,
            witness,
            &spec_lean,
            &proof_lean,
            &reference_rs,
            Some(rival_src),
            Some(rival_proof_src),
            spec_resp.anneal_receipt.as_ref(),
            rival_resp.anneal_receipt.as_ref(),
            &manifest_raw,
            0,
        )
    }
}

#[allow(clippy::too_many_arguments)]
fn maybe_write_bundle(
    opts: &RunOptions,
    receipt: Receipt,
    witness: Witness,
    spec_lean: &str,
    proof_lean: &str,
    reference_rs: &str,
    rival_rs: Option<&str>,
    rival_proof_lean: Option<&str>,
    spec_anneal_receipt: Option<&serde_json::Value>,
    rival_anneal_receipt: Option<&serde_json::Value>,
    manifest_raw: &str,
    exit_code: u8,
) -> Result<RunOutcome> {
    let bundle_dir = if let Some(out) = &opts.out_dir {
        write_bundle(
            out,
            &BundleInput {
                receipt: &receipt,
                witness: &witness,
                spec_lean,
                proof_lean,
                reference_rs,
                rival_rs,
                rival_proof_lean,
                spec_anneal_receipt,
                rival_anneal_receipt,
                manifest_toml: manifest_raw,
            },
        )?;
        Some(out.display().to_string())
    } else {
        None
    };

    Ok(RunOutcome {
        receipt,
        witness,
        bundle_dir,
        exit_code,
    })
}
