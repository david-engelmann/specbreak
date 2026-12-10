use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};

use crate::error::{Result, SpecbreakError};

pub const ANNEAL_PIN: &str = "anneal-v0.2.0-alpha.17";
pub const RECEIPT_SCHEMA: &str = "specbreak-receipt/1";
pub const WITNESS_SCHEMA: &str = "specbreak-witness/1";
pub const JUDGE_SCHEMA: &str = "specbreak-judge/1";
pub const PROFILE_SCHEMA: &str = "specbreak-profile/1";

pub const SCHEMA_RECEIPT_V1: &str = include_str!("../schemas/specbreak-receipt-v1.schema.json");
pub const SCHEMA_WITNESS_V1: &str = include_str!("../schemas/specbreak-witness-v1.schema.json");
pub const SCHEMA_JUDGE_V1: &str = include_str!("../schemas/specbreak-judge-v1.schema.json");
pub const SCHEMA_PROFILE_V1: &str = include_str!("../schemas/specbreak-profile-v1.schema.json");
pub const DEFAULT_PROFILE_JSON: &str = include_str!("../schemas/profiles/sb-2026-12-a.json");

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum ModelFamily {
    Anthropic,
    Openai,
    Google,
    Xai,
    OpenWeights,
    Other,
}

impl ModelFamily {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Anthropic => "anthropic",
            Self::Openai => "openai",
            Self::Google => "google",
            Self::Xai => "xai",
            Self::OpenWeights => "open-weights",
            Self::Other => "other",
        }
    }

    pub fn parse(raw: &str) -> Result<Self> {
        match raw.trim() {
            "anthropic" => Ok(Self::Anthropic),
            "openai" => Ok(Self::Openai),
            "google" => Ok(Self::Google),
            "xai" => Ok(Self::Xai),
            "open-weights" => Ok(Self::OpenWeights),
            "other" => Ok(Self::Other),
            other => Err(SpecbreakError::MalformedInput(format!(
                "unknown model family '{other}' (expected anthropic, openai, google, xai, open-weights, or other)"
            ))),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum SeatRole {
    Spec,
    Breaker,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SeatIdentity {
    pub role: SeatRole,
    pub family: ModelFamily,
    pub model: String,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Verdict {
    Broken,
    Unbroken,
    SpecRejected,
    BreakerRejected,
    JudgeUnavailable,
}

impl Verdict {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Broken => "broken",
            Self::Unbroken => "unbroken",
            Self::SpecRejected => "spec_rejected",
            Self::BreakerRejected => "breaker_rejected",
            Self::JudgeUnavailable => "judge_unavailable",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum SearchMode {
    Exhaustive,
    Sampled,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SearchStatement {
    pub mode: SearchMode,
    pub domain_size: String,
    pub samples: u64,
    pub seed: u64,
    pub boundary_set_sha256: String,
    pub statement: String,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum ScalarType {
    Bool,
    U8,
    U16,
    U32,
    U64,
    I8,
    I16,
    I32,
    I64,
}

impl ScalarType {
    pub fn rust_type(self) -> &'static str {
        match self {
            Self::Bool => "bool",
            Self::U8 => "u8",
            Self::U16 => "u16",
            Self::U32 => "u32",
            Self::U64 => "u64",
            Self::I8 => "i8",
            Self::I16 => "i16",
            Self::I32 => "i32",
            Self::I64 => "i64",
        }
    }

    pub fn domain_cardinality(self) -> u128 {
        match self {
            Self::Bool => 2,
            Self::U8 | Self::I8 => 1u128 << 8,
            Self::U16 | Self::I16 => 1u128 << 16,
            Self::U32 | Self::I32 => 1u128 << 32,
            Self::U64 | Self::I64 => 1u128 << 64,
        }
    }

    pub fn is_exhaustive_scalar(self) -> bool {
        matches!(
            self,
            Self::Bool | Self::U8 | Self::U16 | Self::I8 | Self::I16
        )
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ParamSpec {
    pub name: String,
    pub ty: ScalarType,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Signature {
    pub params: Vec<ParamSpec>,
    pub return_ty: ScalarType,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct TargetSpec {
    pub crate_name: String,
    pub function: String,
    pub domain_predicate: String,
    pub domain_predicate_sha256: String,
    pub signature: Signature,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ScalarValue {
    pub ty: ScalarType,
    pub value: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct EvalResult {
    pub kind: String,
    pub ty: Option<ScalarType>,
    pub value: Option<String>,
    pub message: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct BreakCost {
    pub usd: f64,
    pub tokens_in: u64,
    pub tokens_out: u64,
    pub attempts: u64,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct AnnealReceiptSummary {
    pub schema_version: u64,
    pub status: String,
    pub taint_reasons: Vec<String>,
    pub elaboration_sandbox: String,
    pub sha256: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct AnnealReceiptsPair {
    pub spec: Option<AnnealReceiptSummary>,
    pub rival: Option<AnnealReceiptSummary>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SeatsPair {
    pub spec: SeatIdentity,
    pub breaker: SeatIdentity,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct FlighttapeDigests {
    pub spec_sha256: Option<String>,
    pub breaker_sha256: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct BadgeInfo {
    pub label: String,
    pub message: String,
    pub color: String,
    pub is_error: bool,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct NormalizationProfile {
    pub schema: String,
    pub profile_id: String,
    pub date_stamp: String,
    pub breaker_family: ModelFamily,
    pub breaker_model: String,
    pub token_budget_in: u64,
    pub token_budget_out: u64,
    pub attempt_cap: u64,
    pub round_timeout_secs: u64,
    pub budget_usd: f64,
    pub price_per_mtok_in_usd: f64,
    pub price_per_mtok_out_usd: f64,
    pub price_table_sha256: String,
    pub anneal_tag: String,
    pub judge_image_digest: String,
    pub search_mode: SearchMode,
    pub search_seed: u64,
}

impl NormalizationProfile {
    /// Load a built-in profile id (e.g. `sb-2026-12-a`) or a JSON file path.
    pub fn load(id_or_path: &str) -> Result<Self> {
        let raw = if id_or_path == "sb-2026-12-a" {
            DEFAULT_PROFILE_JSON.to_owned()
        } else {
            let p = Path::new(id_or_path);
            if !p.exists() {
                return Err(SpecbreakError::MissingInput(format!(
                    "normalization profile not found: {id_or_path}"
                )));
            }
            std::fs::read_to_string(p)?
        };
        let profile: Self = serde_json::from_str(&raw).map_err(|e| {
            SpecbreakError::MalformedInput(format!("invalid normalization profile JSON: {e}"))
        })?;
        if profile.schema != PROFILE_SCHEMA {
            return Err(SpecbreakError::MalformedInput(format!(
                "unexpected profile schema '{}', expected '{PROFILE_SCHEMA}'",
                profile.schema
            )));
        }
        Ok(profile)
    }

    pub fn compute_usd(&self, tokens_in: u64, tokens_out: u64) -> f64 {
        let raw = (tokens_in as f64 / 1_000_000.0) * self.price_per_mtok_in_usd
            + (tokens_out as f64 / 1_000_000.0) * self.price_per_mtok_out_usd;
        (raw * 100.0).round() / 100.0
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum JudgeRequestKind {
    VerifySpec,
    VerifyRival,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct JudgeRequest {
    pub schema: String,
    pub kind: JudgeRequestKind,
    pub crate_name: String,
    pub function: String,
    pub rust_source: String,
    pub spec_lean: String,
    pub proof_lean: String,
    pub timeout_secs: u64,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct JudgeResponse {
    pub schema: String,
    pub ok: bool,
    pub status: String,
    pub anneal_receipt: Option<serde_json::Value>,
    pub anneal_receipt_sha256: Option<String>,
    pub subset_rejected: bool,
    pub diagnostics: Vec<String>,
    pub judge_image_digest: Option<String>,
}

/// Round manifest (`specbreak.toml`).
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct Manifest {
    pub crate_name: String,
    pub function: String,
    #[serde(default = "default_predicate")]
    pub domain_predicate: String,
    pub params: Vec<ParamSpec>,
    pub return_ty: ScalarType,
    pub spec_lean: PathBuf,
    pub proof_lean: PathBuf,
    pub reference_rs: PathBuf,
    #[serde(default)]
    pub rival_rs: Option<PathBuf>,
    #[serde(default)]
    pub rival_proof_lean: Option<PathBuf>,
    #[serde(default)]
    pub kind: Option<String>,
    #[serde(default)]
    pub expected_verdict: Option<Verdict>,
    #[serde(default)]
    pub profile: Option<String>,
    #[serde(default)]
    pub samples: Option<u64>,
    #[serde(default)]
    pub seed: Option<u64>,
    #[serde(default)]
    pub budget_usd: Option<f64>,
    #[serde(default)]
    pub tokens_in: Option<u64>,
    #[serde(default)]
    pub tokens_out: Option<u64>,
    #[serde(default)]
    pub attempts: Option<u64>,
    #[serde(default)]
    pub spec_family: Option<ModelFamily>,
    #[serde(default)]
    pub spec_model: Option<String>,
    #[serde(default)]
    pub breaker_family: Option<ModelFamily>,
    #[serde(default)]
    pub breaker_model: Option<String>,
}

fn default_predicate() -> String {
    "true".to_owned()
}

impl Manifest {
    pub fn load(path: &Path) -> Result<Self> {
        if !path.exists() {
            return Err(SpecbreakError::MissingInput(path.display().to_string()));
        }
        let raw = std::fs::read_to_string(path)?;
        let manifest: Self = toml::from_str(&raw).map_err(|e| {
            SpecbreakError::MalformedInput(format!("invalid manifest {}: {e}", path.display()))
        })?;
        if manifest.crate_name.trim().is_empty() || manifest.function.trim().is_empty() {
            return Err(SpecbreakError::MalformedInput(
                "manifest crate_name and function must be non-empty".to_owned(),
            ));
        }
        Ok(manifest)
    }

    pub fn signature(&self) -> Signature {
        Signature {
            params: self.params.clone(),
            return_ty: self.return_ty,
        }
    }

    pub fn to_target_spec(&self) -> TargetSpec {
        TargetSpec {
            crate_name: self.crate_name.clone(),
            function: self.function.clone(),
            domain_predicate: self.domain_predicate.clone(),
            domain_predicate_sha256: sha256_bytes(self.domain_predicate.as_bytes()),
            signature: self.signature(),
        }
    }
}

/// Recursively sort all JSON object keys so serialization is deterministic.
pub fn canonicalize_value(val: &serde_json::Value) -> serde_json::Value {
    match val {
        serde_json::Value::Object(map) => {
            let mut sorted: BTreeMap<String, serde_json::Value> = BTreeMap::new();
            for (k, v) in map {
                sorted.insert(k.clone(), canonicalize_value(v));
            }
            let mut out = serde_json::Map::new();
            for (k, v) in sorted {
                out.insert(k, v);
            }
            serde_json::Value::Object(out)
        }
        serde_json::Value::Array(items) => {
            serde_json::Value::Array(items.iter().map(canonicalize_value).collect())
        }
        other => other.clone(),
    }
}

pub fn canonical_json_bytes<T: Serialize>(value: &T) -> Result<Vec<u8>> {
    let raw = serde_json::to_value(value)
        .map_err(|e| SpecbreakError::MalformedInput(format!("JSON encode error: {e}")))?;
    let canon = canonicalize_value(&raw);
    serde_json::to_vec(&canon)
        .map_err(|e| SpecbreakError::MalformedInput(format!("JSON canonical encode error: {e}")))
}

pub fn canonical_json_string<T: Serialize>(value: &T) -> Result<String> {
    let bytes = canonical_json_bytes(value)?;
    String::from_utf8(bytes)
        .map_err(|e| SpecbreakError::MalformedInput(format!("UTF-8 encode error: {e}")))
}

pub fn sha256_bytes(bytes: &[u8]) -> String {
    let mut hasher = Sha256::new();
    hasher.update(bytes);
    hex::encode(hasher.finalize())
}

pub fn sha256_canonical<T: Serialize>(value: &T) -> Result<String> {
    let bytes = canonical_json_bytes(value)?;
    Ok(sha256_bytes(&bytes))
}

pub fn format_usd(amount: f64) -> String {
    if (amount - amount.trunc()).abs() < 1e-9 {
        format!("${}", amount.trunc() as i64)
    } else {
        format!("${amount:.2}")
    }
}

pub fn schema_by_name(name: &str) -> Result<&'static str> {
    match name {
        "receipt" | "specbreak-receipt/1" => Ok(SCHEMA_RECEIPT_V1),
        "witness" | "specbreak-witness/1" => Ok(SCHEMA_WITNESS_V1),
        "judge" | "specbreak-judge/1" => Ok(SCHEMA_JUDGE_V1),
        "profile" | "specbreak-profile/1" => Ok(SCHEMA_PROFILE_V1),
        other => Err(SpecbreakError::MalformedInput(format!(
            "unknown schema '{other}' (expected receipt, witness, judge, or profile)"
        ))),
    }
}
