use std::path::{Path, PathBuf};
use std::process::ExitCode;

use clap::{Parser, Subcommand, ValueEnum};
use serde::Serialize;

use specbreak::badge::{render_svg, to_shields_endpoint};
use specbreak::bench::discover_benchmarks;
use specbreak::error::{exit_codes, Result, SpecbreakError};
use specbreak::judge::{
    CommandJudge, DockerJudge, JudgeBackend, LocalJudge, ReplayJudge, DEFAULT_DOCKER_IMAGE,
};
use specbreak::protocol::{canonical_json_string, schema_by_name, ModelFamily, ANNEAL_PIN};
use specbreak::receipt::Receipt;
use specbreak::sandbox::{find_in_path, SandboxRunner};
use specbreak::witness::verify_path;
use specbreak::{run_round, RunOptions};

#[derive(Debug, Clone, Copy, PartialEq, Eq, ValueEnum)]
enum OutputFormat {
    Text,
    Json,
}

#[derive(Debug, Parser)]
#[command(
    name = "specbreak",
    version,
    about = "Every spec has a price. Jailbreak formal specs with rival proofs."
)]
struct Cli {
    /// Output format (text or json)
    #[arg(long, global = true, value_enum, default_value_t = OutputFormat::Text)]
    format: OutputFormat,

    /// Shorthand for --format json
    #[arg(long, global = true)]
    json: bool,

    #[command(subcommand)]
    command: Commands,
}

#[derive(Debug, clap::Args)]
struct RunArgs {
    /// Path to specbreak.toml manifest
    manifest: PathBuf,
    /// Judge backend: docker, command, replay, or local
    #[arg(long, default_value = "docker")]
    judge: String,
    /// Docker image for --judge docker
    #[arg(long, default_value = DEFAULT_DOCKER_IMAGE)]
    docker_image: String,
    /// Command template for --judge command (speaks specbreak-judge/1 JSON on stdin/stdout)
    #[arg(long)]
    judge_cmd: Option<String>,
    /// Bundle directory for --judge replay
    #[arg(long)]
    replay_bundle: Option<PathBuf>,
    /// Output directory for paperproof-checkable bundle and receipt
    #[arg(long)]
    out: Option<PathBuf>,
    /// Normalization profile id or path
    #[arg(long)]
    profile: Option<String>,
    /// Allow spec seat and breaker seat from the same model family (disqualifies from scoreboard)
    #[arg(long)]
    allow_same_family: bool,
    /// Override spec seat model family
    #[arg(long)]
    spec_family: Option<String>,
    /// Override spec seat model id
    #[arg(long)]
    spec_model: Option<String>,
    /// Override breaker seat model family
    #[arg(long)]
    breaker_family: Option<String>,
    /// Override breaker seat model id
    #[arg(long)]
    breaker_model: Option<String>,
    /// Override rival.rs path
    #[arg(long)]
    rival: Option<PathBuf>,
    /// Override rival_proof.lean path
    #[arg(long)]
    rival_proof: Option<PathBuf>,
    /// Sample count for sampled domains
    #[arg(long)]
    samples: Option<u64>,
    /// PRNG seed for sampled search
    #[arg(long)]
    seed: Option<u64>,
    /// Recorded input tokens spent by breaker
    #[arg(long)]
    tokens_in: Option<u64>,
    /// Recorded output tokens spent by breaker
    #[arg(long)]
    tokens_out: Option<u64>,
    /// Recorded attempts made by breaker
    #[arg(long)]
    attempts: Option<u64>,
    /// Explicit break cost in USD
    #[arg(long)]
    cost_usd: Option<f64>,
}

#[derive(Debug, Subcommand)]
enum Commands {
    /// Run a specbreak round from a manifest (specbreak.toml)
    Run(Box<RunArgs>),
    /// Verify a receipt JSON file or bundle directory offline
    Verify {
        /// Path to receipt.json or bundle directory
        path: PathBuf,
    },
    /// Re-run differential and digest checks against a recorded bundle using replay backend
    Replay {
        /// Path to bundle directory
        bundle: PathBuf,
    },
    /// Generate offline SVG and shields.io endpoint JSON from a receipt
    Badge {
        /// Path to receipt.json
        receipt: PathBuf,
        /// Path to write badge SVG (defaults to badge.svg beside receipt or --svg)
        #[arg(long)]
        svg: Option<PathBuf>,
        /// Path to write shields.io endpoint JSON
        #[arg(long = "endpoint-json")]
        endpoint_json: Option<PathBuf>,
    },
    /// Inspect host environment, judge backends, sandboxes, and pinned anneal tag
    Doctor,
    /// Print an embedded JSON schema (receipt, witness, judge, profile)
    Schema {
        /// Schema name: receipt, witness, judge, or profile
        name: String,
    },
    /// Benchmark suite commands
    Bench {
        #[command(subcommand)]
        action: BenchAction,
    },
}

#[derive(Debug, Subcommand)]
enum BenchAction {
    /// List benchmark targets under a directory
    List {
        /// Path to benchmark directory
        #[arg(long, default_value = "benchmark")]
        root: PathBuf,
    },
}

#[derive(Debug, Serialize)]
struct DoctorReport {
    os: &'static str,
    arch: &'static str,
    anneal_pin: &'static str,
    local_judge_supported: bool,
    local_judge_reason: Option<String>,
    docker_available: bool,
    rustc_available: bool,
    mayflybox_available: bool,
    differential_sandbox: &'static str,
}

#[derive(Debug, Serialize)]
struct ErrorPayload {
    error: String,
    exit_code: u8,
}

fn main() -> ExitCode {
    let cli = match Cli::try_parse() {
        Ok(c) => c,
        Err(err) => {
            let is_help_or_version = matches!(
                err.kind(),
                clap::error::ErrorKind::DisplayHelp | clap::error::ErrorKind::DisplayVersion
            );
            let _ = err.print();
            if is_help_or_version {
                return ExitCode::from(exit_codes::UNBROKEN_OR_OK);
            }
            return ExitCode::from(exit_codes::USAGE_ERROR);
        }
    };

    let format = if cli.json {
        OutputFormat::Json
    } else {
        cli.format
    };

    match dispatch(cli.command, format) {
        Ok(code) => ExitCode::from(code),
        Err(err) => {
            let code = err.exit_code();
            if format == OutputFormat::Json {
                let payload = ErrorPayload {
                    error: err.to_string(),
                    exit_code: code,
                };
                if let Ok(s) = canonical_json_string(&payload) {
                    println!("{s}");
                } else {
                    eprintln!("error: {err}");
                }
            } else {
                eprintln!("error: {err}");
            }
            ExitCode::from(code)
        }
    }
}

fn dispatch(cmd: Commands, format: OutputFormat) -> Result<u8> {
    match cmd {
        Commands::Run(args) => {
            let RunArgs {
                manifest,
                judge,
                docker_image,
                judge_cmd,
                replay_bundle,
                out,
                profile,
                allow_same_family,
                spec_family,
                spec_model,
                breaker_family,
                breaker_model,
                rival,
                rival_proof,
                samples,
                seed,
                tokens_in,
                tokens_out,
                attempts,
                cost_usd,
            } = *args;
            let backend: Box<dyn JudgeBackend> = match judge.as_str() {
                "docker" => Box::new(DockerJudge::new(docker_image)),
                "local" => Box::new(LocalJudge::default()),
                "command" => {
                    let cmd_str = judge_cmd.ok_or_else(|| {
                        SpecbreakError::UsageError(
                            "--judge command requires --judge-cmd <CMD>".to_owned(),
                        )
                    })?;
                    Box::new(CommandJudge::new(cmd_str))
                }
                "replay" => {
                    let bdir = replay_bundle.ok_or_else(|| {
                        SpecbreakError::UsageError(
                            "--judge replay requires --replay-bundle <DIR>".to_owned(),
                        )
                    })?;
                    Box::new(ReplayJudge::from_bundle_dir(&bdir)?)
                }
                other => {
                    return Err(SpecbreakError::MalformedInput(format!(
                        "unknown judge backend '{other}'"
                    )))
                }
            };

            let spec_fam = spec_family.as_deref().map(ModelFamily::parse).transpose()?;
            let breaker_fam = breaker_family
                .as_deref()
                .map(ModelFamily::parse)
                .transpose()?;

            let opts = RunOptions {
                manifest_path: manifest,
                out_dir: out,
                profile,
                allow_same_family,
                spec_family: spec_fam,
                spec_model,
                breaker_family: breaker_fam,
                breaker_model,
                samples,
                seed,
                tokens_in,
                tokens_out,
                attempts,
                cost_usd,
                rival_override: rival,
                rival_proof_override: rival_proof,
            };
            let outcome = run_round(&opts, backend.as_ref())?;
            if format == OutputFormat::Json {
                println!("{}", canonical_json_string(&outcome.receipt)?);
            } else {
                println!(
                    "{} | {} ({})",
                    outcome.receipt.badge.label,
                    outcome.receipt.badge.message,
                    outcome.receipt.search.mode.mode_label()
                );
                if let Some(w) = &outcome.receipt.witness {
                    let ins: Vec<String> = w
                        .input_vector
                        .iter()
                        .map(|v| format!("{}: {}", v.ty.rust_type(), v.value))
                        .collect();
                    println!("witness input: [{}]", ins.join(", "));
                    println!(
                        "reference: {:?}, rival: {:?}",
                        w.reference_output
                            .value
                            .as_deref()
                            .or(w.reference_output.message.as_deref()),
                        w.rival_output
                            .value
                            .as_deref()
                            .or(w.rival_output.message.as_deref())
                    );
                }
                println!("receipt_id: {}", outcome.receipt.receipt_id);
                if let Some(b) = &outcome.bundle_dir {
                    println!("bundle: {b}");
                }
            }
            Ok(outcome.exit_code)
        }
        Commands::Verify { path } | Commands::Replay { bundle: path } => {
            let report = verify_path(&path)?;
            if format == OutputFormat::Json {
                println!("{}", canonical_json_string(&report)?);
            } else {
                println!(
                    "verified {} (verdict={}, receipt_id={}, replayed_diff={})",
                    report.path,
                    report.verdict.as_str(),
                    report.receipt_id,
                    report.replayed_differential
                );
            }
            Ok(exit_codes::UNBROKEN_OR_OK)
        }
        Commands::Badge {
            receipt,
            svg,
            endpoint_json,
        } => {
            if !receipt.is_file() {
                return Err(SpecbreakError::MissingInput(receipt.display().to_string()));
            }
            let raw = std::fs::read(&receipt)?;
            let rec: Receipt = serde_json::from_slice(&raw).map_err(|e| {
                SpecbreakError::MalformedInput(format!(
                    "invalid receipt {}: {e}",
                    receipt.display()
                ))
            })?;
            rec.validate()?;
            let svg_str = render_svg(&rec.badge);
            let endpoint = to_shields_endpoint(&rec.badge);

            let parent = receipt.parent().unwrap_or_else(|| Path::new("."));
            let svg_path = svg.unwrap_or_else(|| parent.join("badge.svg"));
            let json_path = endpoint_json.unwrap_or_else(|| parent.join("badge.json"));
            std::fs::write(&svg_path, svg_str.as_bytes())?;
            std::fs::write(
                &json_path,
                format!("{}\n", canonical_json_string(&endpoint)?),
            )?;

            if format == OutputFormat::Json {
                let out = serde_json::json!({
                    "badge": rec.badge,
                    "endpoint": endpoint,
                    "svg_path": svg_path.display().to_string(),
                    "endpoint_json_path": json_path.display().to_string(),
                });
                println!("{}", canonical_json_string(&out)?);
            } else {
                println!("{} | {}", rec.badge.label, rec.badge.message);
                println!("svg: {}", svg_path.display());
                println!("json: {}", json_path.display());
            }
            Ok(exit_codes::UNBROKEN_OR_OK)
        }
        Commands::Doctor => {
            let sandbox = SandboxRunner::detect();
            let local_ok =
                LocalJudge::is_supported_host() && LocalJudge::default().resolve_binary().is_ok();
            let local_reason = if !LocalJudge::is_supported_host() {
                Some(LocalJudge::host_unsupported_reason())
            } else if LocalJudge::default().resolve_binary().is_err() {
                Some("cargo-anneal binary not found in PATH or SPECBREAK_ANNEAL_BIN".to_owned())
            } else {
                None
            };
            let report = DoctorReport {
                os: std::env::consts::OS,
                arch: std::env::consts::ARCH,
                anneal_pin: ANNEAL_PIN,
                local_judge_supported: local_ok,
                local_judge_reason: local_reason,
                docker_available: find_in_path("docker").is_some(),
                rustc_available: find_in_path("rustc").is_some()
                    || std::env::var_os("HOME")
                        .map(|h| PathBuf::from(h).join(".cargo/bin/rustc").is_file())
                        .unwrap_or(false),
                mayflybox_available: sandbox.mayflybox_path().is_some(),
                differential_sandbox: sandbox.kind().as_str(),
            };
            if format == OutputFormat::Json {
                println!("{}", canonical_json_string(&report)?);
            } else {
                println!("specbreak doctor (anneal pin: {})", report.anneal_pin);
                println!("host: {}/{}", report.os, report.arch);
                println!("local judge supported: {}", report.local_judge_supported);
                if let Some(reason) = &report.local_judge_reason {
                    println!("local judge note: {reason}");
                }
                println!("docker available: {}", report.docker_available);
                println!("rustc available: {}", report.rustc_available);
                println!("differential sandbox: {}", report.differential_sandbox);
            }
            Ok(exit_codes::UNBROKEN_OR_OK)
        }
        Commands::Schema { name } => {
            let raw = schema_by_name(&name)?;
            if format == OutputFormat::Json {
                let val: serde_json::Value = serde_json::from_str(raw)
                    .map_err(|e| SpecbreakError::MalformedInput(e.to_string()))?;
                println!("{}", canonical_json_string(&val)?);
            } else {
                print!("{raw}");
            }
            Ok(exit_codes::UNBROKEN_OR_OK)
        }
        Commands::Bench { action } => match action {
            BenchAction::List { root } => {
                let entries = discover_benchmarks(&root)?;
                if format == OutputFormat::Json {
                    println!("{}", canonical_json_string(&entries)?);
                } else {
                    for e in &entries {
                        println!(
                            "{:<28} {:<8} {:<10} expected={:<8} bundle={}",
                            e.name,
                            e.kind,
                            e.search_mode.mode_label(),
                            e.expected_verdict.as_str(),
                            e.has_committed_bundle
                        );
                    }
                }
                Ok(exit_codes::UNBROKEN_OR_OK)
            }
        },
    }
}

trait ModeLabel {
    fn mode_label(&self) -> &'static str;
}

impl ModeLabel for specbreak::protocol::SearchMode {
    fn mode_label(&self) -> &'static str {
        match self {
            specbreak::protocol::SearchMode::Exhaustive => "exhaustive",
            specbreak::protocol::SearchMode::Sampled => "sampled",
        }
    }
}
