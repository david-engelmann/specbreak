# Quickstarts

## Rust Library

Install `specbreak` with `cargo add specbreak` and run the differential break detector offline in any project:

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

## Python (`pip install specbreak`)

Run offline tests with `specbreak.testing.ScriptedJudge`:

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
    assert isinstance(rnd.submit_spec("module\nprelude\n", "module\nprelude\n", "pub fn clamp(x: u8, lo: u8, hi: u8) -> u8 { if x < lo { lo } else if x > hi { hi } else { x } }"), sb.SpecAccepted)
    assert isinstance(rnd.submit_rival("pub fn clamp(_x: u8, lo: u8, _hi: u8) -> u8 { lo }", "module\nprelude\n", cost_usd=3.12), sb.Broken)
```
