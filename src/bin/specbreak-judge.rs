use std::io::{self, Read};
use std::process::ExitCode;

use specbreak::judge::{JudgeBackend, LocalJudge};
use specbreak::protocol::{canonical_json_string, JudgeRequest, JUDGE_SCHEMA};

fn main() -> ExitCode {
    let mut input = String::new();
    if let Err(err) = io::stdin().read_to_string(&mut input) {
        eprintln!("specbreak-judge stdin error: {err}");
        return ExitCode::from(2);
    }

    let req: JudgeRequest = match serde_json::from_str(input.trim()) {
        Ok(r) => r,
        Err(err) => {
            eprintln!("specbreak-judge invalid {JUDGE_SCHEMA} JSON: {err}");
            return ExitCode::from(2);
        }
    };

    if req.schema != JUDGE_SCHEMA {
        eprintln!(
            "specbreak-judge unexpected schema '{}' (expected '{JUDGE_SCHEMA}')",
            req.schema
        );
        return ExitCode::from(2);
    }

    let judge = LocalJudge::default();
    match judge.verify(&req) {
        Ok(resp) => match canonical_json_string(&resp) {
            Ok(json) => {
                println!("{json}");
                ExitCode::SUCCESS
            }
            Err(err) => {
                eprintln!("specbreak-judge output encode error: {err}");
                ExitCode::from(2)
            }
        },
        Err(err) => {
            eprintln!("specbreak-judge error: {err}");
            ExitCode::from(err.exit_code())
        }
    }
}
