from __future__ import annotations

import pathlib
import tempfile

import specbreak as sb


def run_quickstart() -> None:
    with tempfile.TemporaryDirectory() as tmpdir:
        tmp = pathlib.Path(tmpdir)
        manifest = tmp / "specbreak.toml"
        manifest.write_text(
            '\n'.join(
                [
                    'crate_name = "clamp_u8"',
                    'function = "clamp"',
                    'domain_predicate = "lo <= hi"',
                    'params = [{ name = "x", ty = "u8" }, { name = "lo", ty = "u8" }, { name = "hi", ty = "u8" }]',
                    'return_ty = "u8"',
                    'spec_lean = "Spec.lean"',
                    'proof_lean = "Proof.lean"',
                    'reference_rs = "reference.rs"',
                ]
            ),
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


if __name__ == "__main__":
    run_quickstart()
