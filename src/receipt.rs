use serde::{Deserialize, Serialize};

use crate::badge::build_badge_info;
use crate::error::{Result, SpecbreakError};
use crate::protocol::{
    canonicalize_value, sha256_bytes, AnnealReceiptsPair, BadgeInfo, BreakCost, EvalResult,
    FlighttapeDigests, NormalizationProfile, ScalarValue, SearchStatement, SeatsPair, TargetSpec,
    Verdict, RECEIPT_SCHEMA,
};

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ReceiptWitness {
    pub witness_sha256: String,
    pub rival_sha256: String,
    pub rival_proof_sha256: String,
    pub input_vector: Vec<ScalarValue>,
    pub reference_output: EvalResult,
    pub rival_output: EvalResult,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct Receipt {
    pub schema: String,
    pub receipt_id: String,
    pub target: TargetSpec,
    pub spec_sha256: String,
    pub reference_sha256: String,
    pub verdict: Verdict,
    pub break_cost: Option<BreakCost>,
    pub unbroken_to: Option<BreakCost>,
    pub witness: Option<ReceiptWitness>,
    pub diagnostics: Vec<String>,
    pub flags: Vec<String>,
    pub profile: NormalizationProfile,
    pub search: SearchStatement,
    pub anneal_receipts: AnnealReceiptsPair,
    pub seats: SeatsPair,
    pub same_family_override: bool,
    pub scoreboard_eligible: bool,
    pub flighttape_digests: FlighttapeDigests,
    pub badge: BadgeInfo,
}

impl Receipt {
    /// Enforce cross-family seat separation unless `allow_same_family` is explicitly set.
    pub fn check_seat_families(seats: &SeatsPair, allow_same_family: bool) -> Result<bool> {
        if seats.spec.family == seats.breaker.family {
            if allow_same_family {
                Ok(true)
            } else {
                Err(SpecbreakError::SameFamilyRefused(format!(
                    "spec seat ({}) and breaker seat ({}) share family '{}'",
                    seats.spec.model,
                    seats.breaker.model,
                    seats.spec.family.as_str()
                )))
            }
        } else {
            Ok(false)
        }
    }

    pub fn compute_receipt_id(&self) -> Result<String> {
        let mut val = serde_json::to_value(self)
            .map_err(|e| SpecbreakError::MalformedInput(format!("receipt encode error: {e}")))?;
        if let Some(obj) = val.as_object_mut() {
            obj.remove("receipt_id");
        }
        let canon = canonicalize_value(&val);
        let bytes = serde_json::to_vec(&canon)
            .map_err(|e| SpecbreakError::MalformedInput(format!("receipt canonical error: {e}")))?;
        Ok(sha256_bytes(&bytes))
    }

    pub fn finalize(mut self) -> Result<Self> {
        self.schema = RECEIPT_SCHEMA.to_owned();
        if self.same_family_override {
            self.scoreboard_eligible = false;
        }
        let badge_usd = match self.verdict {
            Verdict::Broken => self.break_cost.as_ref().map(|c| c.usd).unwrap_or(0.0),
            Verdict::Unbroken => self
                .unbroken_to
                .as_ref()
                .map(|c| c.usd)
                .unwrap_or(self.profile.budget_usd),
            _ => 0.0,
        };
        self.badge = build_badge_info(self.verdict, self.search.mode, badge_usd);
        self.receipt_id = self.compute_receipt_id()?;
        Ok(self)
    }

    pub fn validate(&self) -> Result<()> {
        if self.schema != RECEIPT_SCHEMA {
            return Err(SpecbreakError::MalformedInput(format!(
                "invalid receipt schema '{}'",
                self.schema
            )));
        }
        let expected_id = self.compute_receipt_id()?;
        if self.receipt_id != expected_id {
            return Err(SpecbreakError::VerifyFailed(format!(
                "receipt_id mismatch: expected {expected_id}, got {}",
                self.receipt_id
            )));
        }
        if self.same_family_override && self.scoreboard_eligible {
            return Err(SpecbreakError::VerifyFailed(
                "same_family_override=true cannot be scoreboard_eligible".to_owned(),
            ));
        }
        match self.verdict {
            Verdict::Broken => {
                if self.break_cost.is_none() || self.witness.is_none() || self.unbroken_to.is_some()
                {
                    return Err(SpecbreakError::MalformedInput(
                        "broken receipt requires break_cost and witness and null unbroken_to"
                            .to_owned(),
                    ));
                }
            }
            Verdict::Unbroken => {
                if self.unbroken_to.is_none() || self.break_cost.is_some() || self.witness.is_some()
                {
                    return Err(SpecbreakError::MalformedInput(
                        "unbroken receipt requires unbroken_to and null break_cost/witness"
                            .to_owned(),
                    ));
                }
                if self.search.mode == crate::protocol::SearchMode::Sampled
                    && !self.badge.message.ends_with(" (sampled)")
                {
                    return Err(SpecbreakError::MalformedInput(
                        "sampled unbroken badge must end with ' (sampled)'".to_owned(),
                    ));
                }
            }
            Verdict::SpecRejected | Verdict::BreakerRejected | Verdict::JudgeUnavailable => {
                if self.diagnostics.is_empty() {
                    return Err(SpecbreakError::MalformedInput(
                        "rejection receipt requires at least one diagnostic".to_owned(),
                    ));
                }
            }
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::protocol::canonical_json_bytes;

    #[test]
    fn round_trips_all_six_receipt_vectors_byte_for_byte() {
        let vectors = [
            "schemas/vectors/01-broken.json",
            "schemas/vectors/02-unbroken-exhaustive.json",
            "schemas/vectors/03-unbroken-sampled.json",
            "schemas/vectors/04-spec-rejected.json",
            "schemas/vectors/05-breaker-rejected.json",
            "schemas/vectors/06-same-family-override.json",
        ];
        for rel in vectors {
            let raw = std::fs::read(rel).unwrap_or_else(|e| panic!("missing {rel}: {e}"));
            let parsed: Receipt =
                serde_json::from_slice(&raw).unwrap_or_else(|e| panic!("parse {rel}: {e}"));
            parsed
                .validate()
                .unwrap_or_else(|e| panic!("validate {rel}: {e}"));
            let mut reencoded = canonical_json_bytes(&parsed).unwrap();
            reencoded.push(b'\n');
            assert_eq!(reencoded, raw, "canonical byte mismatch on {rel}");
        }
    }
}
