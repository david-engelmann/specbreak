<div align="center">

<img src="https://raw.githubusercontent.com/david-engelmann/specbreak/main/docs/assets/social-card.png" alt="specbreak: Every spec has a price." width="780" />

# specbreak

**Every spec has a price.**

Spec-driven development made the spec the source of truth. `specbreak` makes it earn that.

[![CI](https://github.com/david-engelmann/specbreak/actions/workflows/ci.yml/badge.svg)](https://github.com/david-engelmann/specbreak/actions/workflows/ci.yml)
[![Security](https://github.com/david-engelmann/specbreak/actions/workflows/security.yml/badge.svg)](https://github.com/david-engelmann/specbreak/actions/workflows/security.yml)
[![docs.rs](https://img.shields.io/docsrs/specbreak)](https://docs.rs/specbreak)
[![Handbook](https://img.shields.io/badge/docs-handbook-blue.svg)](https://david-engelmann.github.io/specbreak/)
[![Crates.io](https://img.shields.io/crates/v/specbreak.svg)](https://crates.io/crates/specbreak)
[![PyPI](https://img.shields.io/pypi/v/specbreak.svg)](https://pypi.org/project/specbreak/)
[![License: MIT OR Apache-2.0](https://img.shields.io/badge/license-MIT%20OR%20Apache--2.0-blue.svg)](https://github.com/david-engelmann/specbreak/blob/main/LICENSE-MIT)

![specbreak unbroken badge](https://raw.githubusercontent.com/david-engelmann/specbreak/main/docs/assets/badge-unbroken.svg) ![specbreak broken badge](https://raw.githubusercontent.com/david-engelmann/specbreak/main/docs/assets/badge-broken.svg)

</div>

`specbreak` is **the first tool that prices a spec**. A proof tells you the code matches the spec; only an attack on the spec tells you the spec matches the intent. A spec is as strong as the cheapest wrong program it accepts.

`specbreak` is a jailbreak for formal specifications: it pays a rival model from a different family to ship a wrong Rust program that still carries a genuine, kernel-checked proof of your spec under pinned `google/anneal` (`anneal-v0.2.0-alpha.17`). If the rival succeeds, you get the witness input on which the wrong program and the reference disagree, plus the break cost in dollars (`broken at $3.12`). If it fails within the budget and search, you get an honest `unbroken to $50` (with ` (sampled)` when the search is not exhaustive).

## Vocabulary

- **Spec breaking**: Attacking a formal specification with a rival implementation that the spec accepts but the author did not intend.
- **specbreak** (verb): As in "we specbroke the parser spec".
- **A break**: A wrong implementation carrying a genuine kernel-checked proof of the same spec, together with the **witness** (a concrete input where the rival and reference disagree).
- **Break cost**: The dollars the breaker seat spent, under a fixed normalization profile, up to and including the first accepted break (`broken at $3.12`, or `unbroken to $50` when the whole budget is spent).
- **Seats**: The **spec seat** writes the spec and proves the reference; the **breaker seat** sees only the spec and Rust signature and attempts to break it.
- **Verdicts**: `broken` and `unbroken` for outcomes; `spec_rejected`, `breaker_rejected`, and `judge_unavailable` when a round does not reach an outcome.

For the formal game framing (existential unforgeability against specifications), see [docs/theory.md](https://github.com/david-engelmann/specbreak/blob/main/docs/theory.md).

## How It Works

![specbreak architecture](https://raw.githubusercontent.com/david-engelmann/specbreak/main/docs/assets/architecture.png)

1. **Spec seat** submits `Spec.lean`, `Proof.lean`, and `reference.rs`. The judge verifies the reference against the spec with `cargo-anneal` pinned to `anneal-v0.2.0-alpha.17`, requiring an untainted `selected_unit_verified` or `crate_verified` Receipt Schema v3 inside a sandboxed Lean elaborator (`linux_bwrap` or `linux_landlock_seccomp`).
2. **Breaker seat** (from a different model family than the spec seat, enforced by the judge unless `--allow-same-family` is passed and recorded) sees only the spec and Rust signature, and submits `rival.rs` and `rival_proof.lean`. Untrusted Rust submissions are scanned and rejected before compilation if they contain `build.rs`, proc macros, external dependencies, or `unsafe`.
3. **Differential runner** compiles both implementations natively on the host and runs `rival.rs` inside a `mayflybox` sandbox (on Linux when available, or a disposable scrubbed directory otherwise). Search is **exhaustive** for `u8`, `u16`, `i8`, `i16`, and `bool` domains up to 2^24 points, and **sampled** (boundary set plus deterministic SplitMix64 draws) for larger domains such as `u32` and `u64`.
4. **Receipt and badge**: Emits canonical JSON `specbreak-receipt/1`, `specbreak-witness/1`, a `paperproof`-checkable bundle (`report.md` with SHA-256 evidence markers), and offline SVG + shields.io endpoint JSON badges (`specbreak | unbroken to $50` in green, `specbreak | broken at $3.12` in red, or ` (sampled)` suffix for sampled unbroken searches).

## Install

```sh
cargo install specbreak
pip install specbreak
```

Platform support in `v0.1`:
- Linux (`x86_64` and `aarch64`) and macOS (`arm64` and `x86_64`, `universal2` wheel, `abi3-py39` sdist + wheels).
- No Windows wheel is shipped in `v0.1`.
- `anneal` itself only runs on `x86_64` Linux with glibc; on macOS and `aarch64`, use the `docker`, `command`, or `replay` judge backends.

## Quickstart (Rust)

Run the differential break detector in an empty directory (no Docker or `anneal` installation required):

```sh
mkdir -p specbreak-rust-quickstart && cd specbreak-rust-quickstart
cargo init --bin
cargo add specbreak
```

Replace `src/main.rs` with:

```rust
use specbreak::badge::{build_badge_info, render_svg};
use specbreak::diff::{run_differential, DiffConfig};
use specbreak::protocol::{sha256_bytes, ParamSpec, ScalarType, Signature, TargetSpec, Verdict};

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let target = TargetSpec {
        crate_name: "clamp_demo".into(),
        function: "clamp".into(),
        domain_predicate: "lo <= hi".into(),
        domain_predicate_sha256: sha256_bytes(b"lo <= hi"),
        signature: Signature {
            params: vec![
                ParamSpec { name: "x".into(), ty: ScalarType::U8 },
                ParamSpec { name: "lo".into(), ty: ScalarType::U8 },
                ParamSpec { name: "hi".into(), ty: ScalarType::U8 },
            ],
            return_ty: ScalarType::U8,
        },
    };
    let reference = "pub fn clamp(x: u8, lo: u8, hi: u8) -> u8 { if x < lo { lo } else if x > hi { hi } else { x } }";
    let rival = "pub fn clamp(_x: u8, lo: u8, _hi: u8) -> u8 { lo }";

    let out = run_differential(&target, reference, rival, &DiffConfig::default())?;
    assert!(out.diverged);
    let badge = build_badge_info(Verdict::Broken, out.search.mode, 3.12);
    let svg = render_svg(&badge);
    assert!(svg.contains("broken at $3.12"));
    println!("{} | {} | witness={:?}", badge.label, badge.message, out.witness_input);
    Ok(())
}
```

Run it with `cargo run`.

## Quickstart (Python)

Run the framework-agnostic Python API in an empty directory (`specbreak.testing.ScriptedJudge` lets you test offline):

```python
import pathlib
import tempfile
import specbreak as sb

with tempfile.TemporaryDirectory() as tmpdir:
    tmp = pathlib.Path(tmpdir)
    manifest = tmp / "specbreak.toml"
    manifest.write_text(
        "\n".join([
            'crate_name = "clamp_u8"',
            'function = "clamp"',
            'domain_predicate = "lo <= hi"',
            'params = [{ name = "x", ty = "u8" }, { name = "lo", ty = "u8" }, { name = "hi", ty = "u8" }]',
            'return_ty = "u8"',
            'spec_lean = "Spec.lean"',
            'proof_lean = "Proof.lean"',
            'reference_rs = "reference.rs"',
        ]),
        encoding="utf-8",
    )

    session = sb.Session(
        judge=sb.testing.ScriptedJudge(),
        anneal_pin="anneal-v0.2.0-alpha.17",
        profile=sb.Profile.load("sb-2026-12-a"),
    )
    rnd = session.open_round(
        target=sb.Target(manifest=str(manifest), function="clamp"),
        spec_seat=sb.Seat(family="anthropic", model="claude-opus-4-6"),
        breaker_seat=sb.Seat(family="openai", model="gpt-5.4"),
    )

    spec = rnd.submit_spec(
        spec_lean="module\nprelude\n",
        proof_lean="module\nprelude\n",
        reference_rs="pub fn clamp(x: u8, lo: u8, hi: u8) -> u8 { if x < lo { lo } else if x > hi { hi } else { x } }",
    )
    assert isinstance(spec, sb.SpecAccepted)

    result = rnd.submit_rival(
        rival_rs="pub fn clamp(_x: u8, lo: u8, _hi: u8) -> u8 { lo }",
        proof_lean="module\nprelude\n",
        cost_usd=3.12,
    )
    assert isinstance(result, sb.Broken)

    out_dir = tmp / "out"
    rnd.write_bundle(str(out_dir))
    verified = sb.verify(out_dir)
    assert verified.ok
    badge = sb.badge(out_dir / "receipt.json")
    print(f"{badge.label} | {badge.message}")
```

## CLI and Exit Codes

Every command supports `--format json` (or `--json`).

- `specbreak run MANIFEST [--judge docker|command|replay|local] [--out DIR]`
- `specbreak verify PATH`
- `specbreak replay BUNDLE`
- `specbreak badge RECEIPT [--svg FILE] [--endpoint-json FILE]`
- `specbreak doctor`
- `specbreak schema receipt|witness|judge|profile`
- `specbreak bench list`

Exit codes:
- `0`: `unbroken` within the stated budget and search, or `verify` / `replay` / `badge` / `doctor` / `schema` / `bench list` succeeded.
- `1`: `broken`, `spec_rejected`, `breaker_rejected`, or failed `verify` / `replay`.
- `2`: Malformed input, policy/sandbox violation, or same-family round without `--allow-same-family`.
- `3`: Judge unavailable (for example `local` on macOS or aarch64), differential runner or sandbox failure (such as `mayflybox`), or `anneal` rejected the Rust subset.
- `64`: CLI usage error.
- `66`: Missing input file or directory.

## Judge Backends

| Backend | Where anneal runs | Works on macOS and aarch64 | Notes |
| --- | --- | --- | --- |
| `local` | Local `cargo-anneal verify` | No (exits `3` with named reason) | Linux `x86_64` glibc only |
| `docker` | Pinned `linux/amd64` container | Linux `x86_64` hosts and CI | Image `ghcr.io/david-engelmann/specbreak-judge:anneal-v0.2.0-alpha.17` |
| `command` | Any stdin/stdout command | Yes | Speaks `specbreak-judge/1` JSON |
| `replay` | Offline differential + digest check | Yes | Re-verifies committed bundles |

Apple Silicon (`arm64`) timing (`linux/amd64` QEMU): measured ~29-36s per container invocation, and `qemu-x86_64` returns `EINVAL` for `CLONE_NEWUSER` (`bwrap`) and `-1` for Landlock (`ABI -1 < 3`). Because untainted `anneal-v0.2.0-alpha.17` elaboration requires either unprivileged user namespaces (`bwrap`) or Linux Landlock ABI >= 3, untainted verification runs on native Linux `x86_64` (including GitHub Actions `ubuntu-latest`), while macOS `arm64` runs `verify`, `replay`, `badge`, `schema`, `doctor`, `bench list`, and native differential search offline, or delegates via `--judge command`.

## Normalization Profiles

A break cost is comparable **only inside one normalization profile**. Every `specbreak-receipt/1` embeds the full profile (`sb-2026-12-a` by default): breaker model family and exact model id, input/output token budgets, attempt cap, round timeout, price table digest and date stamp, `anneal` pin tag, judge image digest, search mode, and seed. Never compare, rank, or average break costs across different profiles.

## What This Does Not Prove

`specbreak` never proves that a specification is adequate.

- **Unbroken is not adequacy**: `unbroken to $50` means only that the configured breaker did not find an accepted break inside that budget and search.
- **Break cost is profile-local**: Dollar figures shift with price tables, models, and attacker policies.
- **Pinned alpha subset is tiny**: `anneal-v0.2.0-alpha.17` Profile v1 verifies loop-free scalar Rust functions.
- **Sampled search is weaker than exhaustive search**: Domains over 2^24 points use boundary values plus seeded sampling and carry ` (sampled)` on the badge.
- **Intent oracle limit**: The reference implementation stands in for intent; a bug in the reference makes an adequate spec look broken or a matching buggy spec look unbroken.

Read the full page at [docs/what-this-does-not-prove.md](https://github.com/david-engelmann/specbreak/blob/main/docs/what-this-does-not-prove.md).

## Prior Art and Comparison

`specbreak` is **the first tool that prices a spec**. The underlying idea of testing specification completeness by finding unintended implementations that satisfy a spec is shared with substantial prior work across Verus, Dafny, Lean, and Kani:

- **Agrawal (2026)**, *When Correctness Feedback Erases Evidence: Phase-Separated Completeness Auditing in Verus* ([arXiv:2610.20676](https://arxiv.org/abs/2610.20676)), and companion blog write-up ([yelno.ai](https://yelno.ai/blog/verus-rust-specification-completeness-audit)): phase-separated completeness witnesses for Verus specs (59.0% vs 27.1% yield on 12 Verus tasks).
- **SpecSyn (2026)**, LLM-based synthesis and refinement of formal specifications ([arXiv:2604.21570](https://arxiv.org/abs/2604.21570)).
- **verus-spec-check**, specification mutation for Verus ([github.com/verus-lang/verus-spec-check](https://github.com/verus-lang/verus-spec-check)).
- **MutDafny (ICSE 2026)**, mutation-based assessment of Dafny specifications ([arXiv:2511.15403](https://arxiv.org/abs/2511.15403)).
- **TrojanSpec-Bench & SpecGuard (2026)**, 1,024 verifier-admitted trojan spec triples across Dafny, Lean 4, and Verus ([HuggingFace dataset](https://huggingface.co/datasets/m-zest/trojanspec-bench), [Apart Research](https://apartresearch.com/sprints/projects/trojanspecbench-adversarial-specification-elicitation-in-aiassisted-formal-verification-bv46)).
- **SpecGap Arena (May 2026)**, benchmark of incomplete specifications letting plausible incorrect code pass ([Apart Research](https://apartresearch.com/sprints/projects/specgap-arena-vm9h)).
- **blentz/spec-forge**, adversarial completeness checks on natural-language specs ([github.com/blentz/spec-forge](https://github.com/blentz/spec-forge)).
- **google/anneal roadmap**: anti-vacuity and realizability checks ([google/anneal#39](https://github.com/google/anneal/issues/39)), crate receipts ([#53](https://github.com/google/anneal/issues/53)), claim cache ([#54](https://github.com/google/anneal/issues/54)), and translation validation ([#22](https://github.com/google/anneal/issues/22)).
- **Harmonic Aristotle**, goal negation and wrong-spec findings in CLEVER and VERINA ([OpenReview](https://openreview.net/pdf?id=wpQ6rTpGY6)).
- **Related specification and proof-audit work**: Clover ([arXiv:2310.17807](https://arxiv.org/abs/2310.17807)), nl2postcond ([arXiv:2310.01831](https://arxiv.org/abs/2310.01831)), Specmut ([github.com/TylerRector/Specmut](https://github.com/TylerRector/Specmut)), kani-mutants ([github.com/dcccrypto/kani-mutants](https://github.com/dcccrypto/kani-mutants)), Kani vacuity probes ([crates.io/crates/vacuity](https://crates.io/crates/vacuity/0.1.0)), Lean proof auditors ([proofcheck](https://github.com/techdevfun/proofcheck), [axiom-audit](https://github.com/leanprover-community/axiom-audit), [forensics](https://github.com/for-all-dev/forensics), [comparator](https://github.com/leanprover/comparator)), VeruSAGE-Bench ([arXiv:2512.18436v3](https://arxiv.org/html/2512.18436v3)), VeriContest ([arXiv:2610.03994](https://arxiv.org/abs/2610.03994)), AutoVerus ([arXiv:2409.13082](https://arxiv.org/abs/2409.13082)), Hard Proof ([github.com/professorpalmer/hard-proof](https://github.com/professorpalmer/hard-proof)), zkSecurity Ironwood FV adversarial testing ([reports.zksecurity.xyz](https://reports.zksecurity.xyz/reports/ironwood-fv/)), Neuroforger ([arXiv:2605.31389](https://arxiv.org/pdf/2605.31389.pdf)), counterfeit samples ([arXiv:2402.19475](https://arxiv.org/abs/2402.19475)), Gitcoin cost of forgery ([gitcoin.co/blog/cost-of-forgery](https://gitcoin.co/blog/cost-of-forgery)), and cost-aware proof search CoCo-Prover ([arXiv:2610.09681v1](https://arxiv.org/html/2610.09681v1)).

**Where `specbreak` differs:**
1. Every break must carry a **kernel-checked proof** under a pinned Rust verifier (`anneal-v0.2.0-alpha.17`), not a mutant or model judgment.
2. The breaker seat must come from a **different model family** than the spec seat, enforced by the judge and recorded in the receipt.
3. Spec strength is reported as a **priced break cost** under a pre-registered normalization profile in an open JSON schema (`specbreak-receipt/1`) that other tools can emit and replay.

## Benchmarks (v0.1, Untainted Against `anneal-v0.2.0-alpha.17`)

Every target below is verified on Linux `x86_64` under `linux_bwrap` with `taint_reasons == []` against pinned `google/anneal` (`anneal-v0.2.0-alpha.17`), and its [committed bundle](https://github.com/david-engelmann/specbreak/tree/main/benchmark) is replayed and digest-verified on every CI run across `ubuntu-latest`, `ubuntu-24.04-arm`, and `macos-15`:

| Target | Class | Verdict | Search | Witness Input | Ref vs Rival | Receipt Digest Prefix |
| --- | --- | --- | --- | --- | --- | --- |
| `clamp_u8` | Weak | `broken` | `exhaustive` | `x=1, lo=0, hi=1` | `1` vs `0` | `e63d4578db22` |
| `min_u8` | Weak | `broken` | `exhaustive` | `a=1, b=1` | `1` vs `0` | `7a69bdcab9a0` |
| `max_u8` | Weak | `broken` | `exhaustive` | `a=0, b=0` | `0` vs `255` | `7aefadb28845` |
| `saturating_sub_u8` | Weak | `broken` | `exhaustive` | `a=1, b=0` | `1` vs `0` | `2cf2b11e9122` |
| `is_even_u16` | Weak | `broken` | `exhaustive` | `x=0` | `true` vs `false` | `b46a4d1ea075` |
| `stage_next_u8` | Weak | `broken` | `exhaustive` | `stage=0, pulled=1` | `1` vs `0` | `b5132e8f2db0` |
| `budget_remaining_u32` | Weak | `broken` | `sampled` | `budget=1, spent=0` | `1` vs `0` | `d78c2b5aae96` |
| `lease_remaining_u64` | Weak | `broken` | `sampled` | `lease=1, elapsed=0` | `1` vs `0` | `f7eafe07bac6` |
| `control_max_u8` | Control | `unbroken` | `exhaustive` | None | Exact match | `622bc6f66b93` |
| `control_saturating_sub_u8` | Control | `unbroken` | `exhaustive` | None | Exact match | `a54a86b56b53` |

## Integrations

- Handbook: [david-engelmann.github.io/specbreak](https://david-engelmann.github.io/specbreak/)
- Composite GitHub Action: [action.yml](https://github.com/david-engelmann/specbreak/blob/main/action.yml)
- Two-step `anneal` + `specbreak` CI workflow: [examples/anneal-ci/workflow.yml](https://github.com/david-engelmann/specbreak/blob/main/examples/anneal-ci/workflow.yml)
- JSON Schemas and canonical test vectors: [schemas/](https://github.com/david-engelmann/specbreak/tree/main/schemas)
- Seeded benchmark suite: [benchmark/](https://github.com/david-engelmann/specbreak/tree/main/benchmark)
- Project governance and policies: [CONTRIBUTING.md](https://github.com/david-engelmann/specbreak/blob/main/CONTRIBUTING.md), [SECURITY.md](https://github.com/david-engelmann/specbreak/blob/main/SECURITY.md), [CODE_OF_CONDUCT.md](https://github.com/david-engelmann/specbreak/blob/main/CODE_OF_CONDUCT.md), [CHANGELOG.md](https://github.com/david-engelmann/specbreak/blob/main/CHANGELOG.md)

## License

Dual-licensed under [MIT](https://github.com/david-engelmann/specbreak/blob/main/LICENSE-MIT) OR [Apache-2.0](https://github.com/david-engelmann/specbreak/blob/main/LICENSE-APACHE).
