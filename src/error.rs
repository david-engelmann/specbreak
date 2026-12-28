use thiserror::Error;

/// Exit codes documented by specbreak.
pub mod exit_codes {
    pub const UNBROKEN_OR_OK: u8 = 0;
    pub const BROKEN_OR_VERIFY_FAILED: u8 = 1;
    pub const MALFORMED_INPUT: u8 = 2;
    pub const JUDGE_UNAVAILABLE: u8 = 3;
    pub const USAGE_ERROR: u8 = 64;
    pub const MISSING_INPUT: u8 = 66;
}

/// Unified error type across the Rust library, CLI, and Python bindings.
#[derive(Debug, Error)]
pub enum SpecbreakError {
    #[error("missing input file: {0}")]
    MissingInput(String),

    #[error("malformed input: {0}")]
    MalformedInput(String),

    #[error("policy or sandbox rejection: {0}")]
    PolicyRejected(String),

    #[error("same-family round refused without --allow-same-family: {0}")]
    SameFamilyRefused(String),

    #[error("judge unavailable: {0}")]
    JudgeUnavailable(String),

    #[error("anneal rejected the Rust subset: {0}")]
    SubsetRejected(String),

    #[error("verification failed: {0}")]
    VerifyFailed(String),

    #[error("differential runner error: {0}")]
    DiffError(String),

    #[error("CLI usage error: {0}")]
    UsageError(String),

    #[error("I/O error: {0}")]
    Io(#[from] std::io::Error),
}

impl SpecbreakError {
    /// Stable CLI exit code corresponding to this error.
    pub fn exit_code(&self) -> u8 {
        match self {
            Self::MissingInput(_) => exit_codes::MISSING_INPUT,
            Self::MalformedInput(_) | Self::PolicyRejected(_) | Self::SameFamilyRefused(_) => {
                exit_codes::MALFORMED_INPUT
            }
            Self::JudgeUnavailable(_) | Self::SubsetRejected(_) | Self::DiffError(_) => {
                exit_codes::JUDGE_UNAVAILABLE
            }
            Self::VerifyFailed(_) => exit_codes::BROKEN_OR_VERIFY_FAILED,
            Self::UsageError(_) => exit_codes::USAGE_ERROR,
            Self::Io(err) if err.kind() == std::io::ErrorKind::NotFound => {
                exit_codes::MISSING_INPUT
            }
            Self::Io(_) => exit_codes::MALFORMED_INPUT,
        }
    }
}

pub type Result<T> = std::result::Result<T, SpecbreakError>;

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn diff_error_exits_3_and_verify_failed_exits_1() {
        assert_eq!(SpecbreakError::DiffError("boom".into()).exit_code(), 3);
        assert_eq!(SpecbreakError::VerifyFailed("bad".into()).exit_code(), 1);
    }
}
