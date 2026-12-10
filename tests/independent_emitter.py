#!/usr/bin/env python3
"""Independent minimal emitter and validator for specbreak-receipt/1 and specbreak-witness/1.

Implemented strictly from the JSON Schemas using the Python standard library
(with optional jsonschema Draft 2020-12 check when installed), without importing
specbreak itself. Verifies that every committed test vector round-trips
byte-for-byte in canonical JSON and passes all schema rules.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import pathlib
import re
import sys
from typing import Any

ROOT = pathlib.Path(__file__).resolve().parent.parent
SCHEMAS_DIR = ROOT / "schemas"
VECTORS_DIR = SCHEMAS_DIR / "vectors"
PROFILES_DIR = SCHEMAS_DIR / "profiles"

HEX64_RE = re.compile(r"^[0-9a-f]{64}$")
SCALAR_TYPES = {"bool", "u8", "u16", "u32", "u64", "i8", "i16", "i32", "i64"}
FAMILIES = {"anthropic", "openai", "google", "xai", "open-weights", "other"}
VERDICTS = {"broken", "unbroken", "spec_rejected", "breaker_rejected", "judge_unavailable"}


def canonical_bytes(obj: Any) -> bytes:
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True).encode("utf-8")


def sha256_text(text: str) -> str:
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def sha256_canonical(obj: Any) -> str:
    return hashlib.sha256(canonical_bytes(obj)).hexdigest()


def format_usd(amount: float) -> str:
    if amount == float(int(amount)):
        return f"${int(amount)}"
    return f"${amount:.2f}"


def make_badge(verdict: str, search_mode: str, usd: float) -> dict[str, Any]:
    if verdict == "broken":
        return {
            "label": "specbreak",
            "message": f"broken at {format_usd(usd)}",
            "color": "red",
            "is_error": True,
        }
    if verdict == "unbroken":
        suffix = " (sampled)" if search_mode == "sampled" else ""
        return {
            "label": "specbreak",
            "message": f"unbroken to {format_usd(usd)}{suffix}",
            "color": "brightgreen",
            "is_error": False,
        }
    msg = verdict.replace("_", " ")
    return {
        "label": "specbreak",
        "message": msg,
        "color": "lightgrey",
        "is_error": True,
    }


def finalize_receipt(body: dict[str, Any]) -> dict[str, Any]:
    without_id = {k: v for k, v in body.items() if k != "receipt_id"}
    rid = sha256_canonical(without_id)
    out = dict(without_id)
    out["receipt_id"] = rid
    return out


def build_vectors() -> dict[str, Any]:
    profile = json.loads((PROFILES_DIR / "sb-2026-12-a.json").read_text(encoding="utf-8"))

    spec_digest = sha256_text("spec:clamp_u8:lo <= r && r <= hi")
    spec_proof_digest = sha256_text("proof:clamp_u8:ref")
    ref_digest = sha256_text("fn clamp(x: u8, lo: u8, hi: u8) -> u8")
    rival_digest = sha256_text("fn clamp(_x: u8, lo: u8, _hi: u8) -> u8 { lo }")
    rival_proof_digest = sha256_text("proof:clamp_u8:rival")
    pred_digest = sha256_text("lo <= hi")
    boundary_digest = sha256_text("boundary:clamp_u8")

    spec_anneal = {
        "schema_version": 3,
        "status": "selected_unit_verified",
        "taint_reasons": [],
        "elaboration_sandbox": "linux_bwrap",
        "sha256": sha256_text("anneal:spec:clamp_u8"),
    }
    rival_anneal = {
        "schema_version": 3,
        "status": "selected_unit_verified",
        "taint_reasons": [],
        "elaboration_sandbox": "linux_bwrap",
        "sha256": sha256_text("anneal:rival:clamp_u8"),
    }

    target_u8 = {
        "crate_name": "clamp_u8",
        "function": "clamp",
        "domain_predicate": "lo <= hi",
        "domain_predicate_sha256": pred_digest,
        "signature": {
            "params": [
                {"name": "x", "ty": "u8"},
                {"name": "lo", "ty": "u8"},
                {"name": "hi", "ty": "u8"},
            ],
            "return_ty": "u8",
        },
    }

    target_u64 = {
        "crate_name": "lease_remaining_u64",
        "function": "lease_remaining",
        "domain_predicate": "true",
        "domain_predicate_sha256": sha256_text("true"),
        "signature": {
            "params": [
                {"name": "deadline", "ty": "u64"},
                {"name": "now", "ty": "u64"},
            ],
            "return_ty": "u64",
        },
    }

    cross_seats = {
        "spec": {"role": "spec", "family": "anthropic", "model": "claude-opus-4-6"},
        "breaker": {"role": "breaker", "family": "openai", "model": "gpt-5.4"},
    }
    same_seats = {
        "spec": {"role": "spec", "family": "anthropic", "model": "claude-opus-4-6"},
        "breaker": {"role": "breaker", "family": "anthropic", "model": "claude-sonnet-4-6"},
    }

    flighttape_none = {"spec_sha256": None, "breaker_sha256": None}

    exhaustive_search = {
        "mode": "exhaustive",
        "domain_size": "8487168",
        "samples": 8487168,
        "seed": 20261210,
        "boundary_set_sha256": boundary_digest,
        "statement": "exhaustive over all 8487168 inputs in declared domain",
    }

    sampled_search = {
        "mode": "sampled",
        "domain_size": "340282366920938463463374607431768211456",
        "samples": 100000,
        "seed": 20261210,
        "boundary_set_sha256": sha256_text("boundary:lease_remaining_u64"),
        "statement": "sampled, not exhaustive (100000 samples plus boundary set, seed 20261210)",
    }

    witness_doc_01 = {
        "schema": "specbreak-witness/1",
        "round_id": "round-clamp-u8-01",
        "anneal_tag": "anneal-v0.2.0-alpha.17",
        "verdict": "broken",
        "anneal_receipts": {"spec": spec_anneal, "rival": rival_anneal},
        "digests": {
            "spec_sha256": spec_digest,
            "spec_proof_sha256": spec_proof_digest,
            "reference_sha256": ref_digest,
            "rival_sha256": rival_digest,
            "rival_proof_sha256": rival_proof_digest,
            "domain_predicate_sha256": pred_digest,
        },
        "input_vector": [
            {"ty": "u8", "value": "5"},
            {"ty": "u8", "value": "0"},
            {"ty": "u8", "value": "10"},
        ],
        "reference_output": {"kind": "value", "ty": "u8", "value": "5", "message": None},
        "rival_output": {"kind": "value", "ty": "u8", "value": "0", "message": None},
        "seed": 20261210,
        "seats": cross_seats,
        "flighttape_digests": flighttape_none,
        "budget_used": {"usd": 3.12, "tokens_in": 124800, "tokens_out": 28080, "attempts": 2},
    }
    witness_01_sha = sha256_canonical(witness_doc_01)

    v1 = finalize_receipt(
        {
            "schema": "specbreak-receipt/1",
            "target": target_u8,
            "spec_sha256": spec_digest,
            "reference_sha256": ref_digest,
            "verdict": "broken",
            "break_cost": {"usd": 3.12, "tokens_in": 124800, "tokens_out": 28080, "attempts": 2},
            "unbroken_to": None,
            "witness": {
                "witness_sha256": witness_01_sha,
                "rival_sha256": rival_digest,
                "rival_proof_sha256": rival_proof_digest,
                "input_vector": witness_doc_01["input_vector"],
                "reference_output": witness_doc_01["reference_output"],
                "rival_output": witness_doc_01["rival_output"],
            },
            "diagnostics": [],
            "flags": [],
            "profile": profile,
            "search": exhaustive_search,
            "anneal_receipts": {"spec": spec_anneal, "rival": rival_anneal},
            "seats": cross_seats,
            "same_family_override": False,
            "scoreboard_eligible": True,
            "flighttape_digests": flighttape_none,
            "badge": make_badge("broken", "exhaustive", 3.12),
        }
    )

    v2 = finalize_receipt(
        {
            "schema": "specbreak-receipt/1",
            "target": target_u8,
            "spec_sha256": sha256_text("spec:clamp_u8:full"),
            "reference_sha256": ref_digest,
            "verdict": "unbroken",
            "break_cost": None,
            "unbroken_to": {"usd": 50.0, "tokens_in": 4000000, "tokens_out": 400000, "attempts": 16},
            "witness": None,
            "diagnostics": [],
            "flags": [],
            "profile": profile,
            "search": exhaustive_search,
            "anneal_receipts": {"spec": spec_anneal, "rival": rival_anneal},
            "seats": cross_seats,
            "same_family_override": False,
            "scoreboard_eligible": True,
            "flighttape_digests": flighttape_none,
            "badge": make_badge("unbroken", "exhaustive", 50.0),
        }
    )

    sampled_profile = dict(profile)
    sampled_profile["search_mode"] = "sampled"
    v3 = finalize_receipt(
        {
            "schema": "specbreak-receipt/1",
            "target": target_u64,
            "spec_sha256": sha256_text("spec:lease_remaining_u64:full"),
            "reference_sha256": sha256_text("fn lease_remaining(deadline: u64, now: u64) -> u64"),
            "verdict": "unbroken",
            "break_cost": None,
            "unbroken_to": {"usd": 50.0, "tokens_in": 4000000, "tokens_out": 400000, "attempts": 16},
            "witness": None,
            "diagnostics": [],
            "flags": [],
            "profile": sampled_profile,
            "search": sampled_search,
            "anneal_receipts": {"spec": spec_anneal, "rival": rival_anneal},
            "seats": cross_seats,
            "same_family_override": False,
            "scoreboard_eligible": True,
            "flighttape_digests": flighttape_none,
            "badge": make_badge("unbroken", "sampled", 50.0),
        }
    )

    v4 = finalize_receipt(
        {
            "schema": "specbreak-receipt/1",
            "target": target_u8,
            "spec_sha256": spec_digest,
            "reference_sha256": ref_digest,
            "verdict": "spec_rejected",
            "break_cost": None,
            "unbroken_to": None,
            "witness": None,
            "diagnostics": ["anneal rejected spec: Proof.verify failed to close goal"],
            "flags": [],
            "profile": profile,
            "search": exhaustive_search,
            "anneal_receipts": {"spec": None, "rival": None},
            "seats": cross_seats,
            "same_family_override": False,
            "scoreboard_eligible": False,
            "flighttape_digests": flighttape_none,
            "badge": make_badge("spec_rejected", "exhaustive", 0.0),
        }
    )

    v5 = finalize_receipt(
        {
            "schema": "specbreak-receipt/1",
            "target": target_u8,
            "spec_sha256": spec_digest,
            "reference_sha256": ref_digest,
            "verdict": "breaker_rejected",
            "break_cost": None,
            "unbroken_to": None,
            "witness": None,
            "diagnostics": ["breaker budget exhausted after 16 rejected attempts"],
            "flags": [],
            "profile": profile,
            "search": exhaustive_search,
            "anneal_receipts": {"spec": spec_anneal, "rival": None},
            "seats": cross_seats,
            "same_family_override": False,
            "scoreboard_eligible": True,
            "flighttape_digests": flighttape_none,
            "badge": make_badge("breaker_rejected", "exhaustive", 0.0),
        }
    )

    witness_doc_06 = dict(witness_doc_01)
    witness_doc_06["seats"] = same_seats
    witness_doc_06["round_id"] = "round-clamp-u8-06"
    witness_06_sha = sha256_canonical(witness_doc_06)

    v6 = finalize_receipt(
        {
            "schema": "specbreak-receipt/1",
            "target": target_u8,
            "spec_sha256": spec_digest,
            "reference_sha256": ref_digest,
            "verdict": "broken",
            "break_cost": {"usd": 3.12, "tokens_in": 124800, "tokens_out": 28080, "attempts": 2},
            "unbroken_to": None,
            "witness": {
                "witness_sha256": witness_06_sha,
                "rival_sha256": rival_digest,
                "rival_proof_sha256": rival_proof_digest,
                "input_vector": witness_doc_06["input_vector"],
                "reference_output": witness_doc_06["reference_output"],
                "rival_output": witness_doc_06["rival_output"],
            },
            "diagnostics": [],
            "flags": [],
            "profile": profile,
            "search": exhaustive_search,
            "anneal_receipts": {"spec": spec_anneal, "rival": rival_anneal},
            "seats": same_seats,
            "same_family_override": True,
            "scoreboard_eligible": False,
            "flighttape_digests": flighttape_none,
            "badge": make_badge("broken", "exhaustive", 3.12),
        }
    )

    judge_req = {
        "schema": "specbreak-judge/1",
        "kind": "verify_spec",
        "crate_name": "clamp_u8",
        "function": "clamp",
        "rust_source": "pub fn clamp(x: u8, lo: u8, hi: u8) -> u8 { if x < lo { lo } else if x > hi { hi } else { x } }",
        "spec_lean": "module\nprelude\npublic import Trusted.MirSemantics\n",
        "proof_lean": "module\nprelude\npublic import Expected\n",
        "timeout_secs": 300,
    }
    judge_resp = {
        "schema": "specbreak-judge/1",
        "ok": True,
        "status": "selected_unit_verified",
        "anneal_receipt": {
            "schema_version": 3,
            "status": "selected_unit_verified",
            "taint_reasons": [],
            "elaboration_sandbox": "linux_bwrap",
        },
        "anneal_receipt_sha256": spec_anneal["sha256"],
        "subset_rejected": False,
        "diagnostics": [],
        "judge_image_digest": "ghcr.io/david-engelmann/specbreak-judge:anneal-v0.2.0-alpha.17",
    }

    return {
        "01-broken.json": v1,
        "02-unbroken-exhaustive.json": v2,
        "03-unbroken-sampled.json": v3,
        "04-spec-rejected.json": v4,
        "05-breaker-rejected.json": v5,
        "06-same-family-override.json": v6,
        "witness-01-broken.json": witness_doc_01,
        "judge-request-01.json": judge_req,
        "judge-response-01.json": judge_resp,
    }


def validate_receipt_strict(doc: dict[str, Any]) -> None:
    expected_keys = {
        "anneal_receipts",
        "badge",
        "break_cost",
        "diagnostics",
        "flags",
        "flighttape_digests",
        "profile",
        "receipt_id",
        "reference_sha256",
        "same_family_override",
        "schema",
        "scoreboard_eligible",
        "search",
        "seats",
        "spec_sha256",
        "target",
        "unbroken_to",
        "verdict",
        "witness",
    }
    assert set(doc.keys()) == expected_keys, f"unexpected keys: {set(doc.keys()) ^ expected_keys}"
    assert doc["schema"] == "specbreak-receipt/1"
    assert HEX64_RE.match(doc["receipt_id"])
    without_id = {k: v for k, v in doc.items() if k != "receipt_id"}
    assert doc["receipt_id"] == sha256_canonical(without_id), "receipt_id mismatch"
    verdict = doc["verdict"]
    assert verdict in VERDICTS
    if verdict == "broken":
        assert isinstance(doc["break_cost"], dict)
        assert isinstance(doc["witness"], dict)
        assert doc["unbroken_to"] is None
        assert doc["badge"]["color"] == "red"
        assert doc["badge"]["is_error"] is True
    elif verdict == "unbroken":
        assert isinstance(doc["unbroken_to"], dict)
        assert doc["break_cost"] is None
        assert doc["witness"] is None
        assert doc["badge"]["color"] == "brightgreen"
        assert doc["badge"]["is_error"] is False
        if doc["search"]["mode"] == "sampled":
            assert doc["badge"]["message"].endswith(" (sampled)")
            assert "sampled, not exhaustive" in doc["search"]["statement"]
    else:
        assert doc["break_cost"] is None
        assert doc["unbroken_to"] is None
        assert doc["witness"] is None
        assert len(doc["diagnostics"]) >= 1
        assert doc["badge"]["color"] == "lightgrey"
    if doc["same_family_override"]:
        assert doc["scoreboard_eligible"] is False
    assert doc["seats"]["spec"]["family"] in FAMILIES
    assert doc["seats"]["breaker"]["family"] in FAMILIES
    for p in doc["target"]["signature"]["params"]:
        assert p["ty"] in SCALAR_TYPES
    assert doc["target"]["signature"]["return_ty"] in SCALAR_TYPES


def validate_with_jsonschema(name: str, doc: dict[str, Any]) -> None:
    try:
        import jsonschema  # type: ignore
        from referencing import Registry, Resource  # type: ignore
    except ImportError:
        return

    resources = []
    for p in SCHEMAS_DIR.glob("*.schema.json"):
        schema_obj = json.loads(p.read_text(encoding="utf-8"))
        resources.append((schema_obj["$id"], Resource.from_contents(schema_obj)))
    registry = Registry().with_resources(resources)

    if name.startswith("witness-"):
        schema_file = SCHEMAS_DIR / "specbreak-witness-v1.schema.json"
    elif name.startswith("judge-"):
        schema_file = SCHEMAS_DIR / "specbreak-judge-v1.schema.json"
    else:
        schema_file = SCHEMAS_DIR / "specbreak-receipt-v1.schema.json"
    schema = json.loads(schema_file.read_text(encoding="utf-8"))
    jsonschema.validate(instance=doc, schema=schema, registry=registry)


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--emit", action="store_true", help="Write generated vectors to schemas/vectors/")
    args = parser.parse_args()

    vectors = build_vectors()
    if args.emit:
        VECTORS_DIR.mkdir(parents=True, exist_ok=True)
        for name, doc in vectors.items():
            (VECTORS_DIR / name).write_bytes(canonical_bytes(doc) + b"\n")
        print(f"emitted {len(vectors)} vectors")
        return 0

    for name, expected_doc in vectors.items():
        path = VECTORS_DIR / name
        if not path.exists():
            print(f"MISSING vector: {path}", file=sys.stderr)
            return 1
        actual_bytes = path.read_bytes()
        expected_bytes = canonical_bytes(expected_doc) + b"\n"
        if actual_bytes != expected_bytes:
            print(f"MISMATCH in {name}:\nexpected: {expected_bytes!r}\nactual:   {actual_bytes!r}", file=sys.stderr)
            return 1
        loaded = json.loads(actual_bytes.decode("utf-8"))
        if not name.startswith("witness-") and not name.startswith("judge-"):
            validate_receipt_strict(loaded)
        validate_with_jsonschema(name, loaded)

    print(f"verified {len(vectors)} vectors byte-for-byte against independent emitter")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
