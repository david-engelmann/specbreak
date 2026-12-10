from __future__ import annotations

import json
import pathlib
import tempfile
import unittest

import specbreak as sb


class TestSpecbreakAPI(unittest.TestCase):
    def test_broken_and_unbroken_roundtrip_and_match(self) -> None:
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
            spec_text = "module\nprelude\n"
            proof_text = "module\nprelude\n"
            ref_text = "pub fn clamp(x: u8, lo: u8, hi: u8) -> u8 { if x < lo { lo } else if x > hi { hi } else { x } }"
            rival_bad = "pub fn clamp(_x: u8, lo: u8, _hi: u8) -> u8 { lo }"
            rival_good = "pub fn clamp(x: u8, lo: u8, hi: u8) -> u8 { if x > hi { hi } else if x < lo { lo } else { x } }"

            judge = sb.testing.ScriptedJudge()
            session = sb.Session(
                judge=judge,
                anneal_pin="anneal-v0.2.0-alpha.17",
                profile=sb.Profile.load("sb-2026-12-a"),
            )
            rnd = session.open_round(
                target=sb.Target(manifest=str(manifest), function="clamp"),
                spec_seat=sb.Seat(family="anthropic", model="claude-opus-4-6"),
                breaker_seat=sb.Seat(family="openai", model="gpt-5.4"),
            )

            spec_res = rnd.submit_spec(
                spec_lean=spec_text,
                proof_lean=proof_text,
                reference_rs=ref_text,
            )
            match spec_res:
                case sb.SpecAccepted(receipt=rec):
                    self.assertEqual(rec.status, "selected_unit_verified")
                case sb.SpecRejected(diagnostics=diags):
                    self.fail(f"unexpected SpecRejected: {diags}")

            broken_res = rnd.submit_rival(
                rival_rs=rival_bad,
                proof_lean=proof_text,
                tokens_in=100_000,
                tokens_out=20_000,
                attempts=1,
                cost_usd=3.12,
            )
            match broken_res:
                case sb.Broken(witness=w, cost=c, search=s, receipt=r):
                    self.assertEqual(c.usd, 3.12)
                    self.assertEqual(s.mode, "exhaustive")
                    self.assertGreater(len(w.input_vector), 0)
                    self.assertEqual(r["badge"]["message"], "broken at $3.12")
                case _:
                    self.fail(f"expected Broken, got {broken_res!r}")

            out_dir = tmp / "out"
            rnd.write_bundle(str(out_dir))
            verified = sb.verify(out_dir)
            self.assertTrue(verified.ok)
            self.assertTrue(verified.replayed_differential)
            self.assertEqual(verified.verdict, "broken")

            badge = sb.badge(out_dir / "receipt.json")
            self.assertEqual(badge.message, "broken at $3.12")
            self.assertEqual(badge.color, "red")
            self.assertTrue((out_dir / "badge.svg").is_file())
            self.assertTrue((out_dir / "badge.json").is_file())

            # Test unbroken path on equivalent rival
            rnd2 = session.open_round(
                target=sb.Target(manifest=str(manifest), function="clamp"),
                spec_seat=sb.Seat(family="anthropic", model="claude-opus-4-6"),
                breaker_seat=sb.Seat(family="openai", model="gpt-5.4"),
            )
            rnd2.submit_spec(spec_lean=spec_text, proof_lean=proof_text, reference_rs=ref_text)
            ok_res = rnd2.submit_rival(rival_rs=rival_good, proof_lean=proof_text)
            match ok_res:
                case sb.Unbroken(unbroken_to=b, search=s):
                    self.assertEqual(b.usd, 50.0)
                    self.assertEqual(s.mode, "exhaustive")
                case _:
                    self.fail(f"expected Unbroken, got {ok_res!r}")

    def test_same_family_refused_and_error_exit_codes(self) -> None:
        with tempfile.TemporaryDirectory() as tmpdir:
            tmp = pathlib.Path(tmpdir)
            manifest = tmp / "specbreak.toml"
            manifest.write_text(
                'crate_name = "c"\nfunction = "f"\nparams = [{ name = "x", ty = "u8" }]\nreturn_ty = "u8"\nspec_lean = "S.lean"\nproof_lean = "P.lean"\nreference_rs = "r.rs"\n',
                encoding="utf-8",
            )
            session = sb.Session(judge=sb.testing.ScriptedJudge())
            with self.assertRaises(sb.SameFamilyError) as ctx:
                session.open_round(
                    target=sb.Target(manifest=str(manifest), function="f"),
                    spec_seat=sb.Seat(family="anthropic", model="a"),
                    breaker_seat=sb.Seat(family="anthropic", model="b"),
                )
            self.assertEqual(ctx.exception.exit_code, 2)

            with self.assertRaises(sb.MissingInputError) as mctx:
                sb.verify(tmp / "does-not-exist")
            self.assertEqual(mctx.exception.exit_code, 66)

    def test_canonical_json_matches_vectors(self) -> None:
        root = pathlib.Path(__file__).resolve().parents[3]
        for vec in sorted((root / "schemas" / "vectors").glob("0*.json")):
            raw_bytes = vec.read_bytes()
            parsed = json.loads(raw_bytes.decode("utf-8"))
            canon = sb._native.canonical_json(json.dumps(parsed)).encode("utf-8") + b"\n"
            self.assertEqual(canon, raw_bytes, f"canonical mismatch for {vec.name}")


if __name__ == "__main__":
    unittest.main()
