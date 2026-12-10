from __future__ import annotations

import hashlib
import json
import pathlib
from typing import Any

from . import _native
from .errors import MalformedInputError, MissingInputError, SameFamilyError, from_native_error
from .judges import Judge
from .types import (
    AnnealReceipt,
    BreakCost,
    BreakerRejected,
    Broken,
    Budget,
    EvalResult,
    Profile,
    RivalResult,
    Search,
    Seat,
    SpecAccepted,
    SpecRejected,
    SpecResult,
    Target,
    Unbroken,
    Witness,
    parse_scalar_values,
)


def _sha256_text(text: str) -> str:
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def _canonical_sha256(obj: Any) -> str:
    raw = json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True)
    canon = _native.canonical_json(raw)
    return hashlib.sha256(canon.encode("utf-8")).hexdigest()


class Round:
    """An open specbreak round binding a target, seats, judge, and profile."""

    def __init__(
        self,
        *,
        session: Session,
        target: Target,
        spec_seat: Seat,
        breaker_seat: Seat,
        allow_same_family: bool,
    ) -> None:
        self._session = session
        self._target = target
        self._spec_seat = Seat(role="spec", family=spec_seat.family, model=spec_seat.model)
        self._breaker_seat = Seat(
            role="breaker", family=breaker_seat.family, model=breaker_seat.model
        )
        self._same_family_override = False
        if self._spec_seat.family == self._breaker_seat.family:
            if not allow_same_family:
                raise SameFamilyError(
                    f"spec seat ({self._spec_seat.model}) and breaker seat "
                    f"({self._breaker_seat.model}) share family '{self._spec_seat.family}'"
                )
            self._same_family_override = True

        manifest_path = pathlib.Path(target.manifest)
        if not manifest_path.is_file():
            raise MissingInputError(f"missing manifest file: {target.manifest}")

        try:
            loaded: dict[str, Any] = json.loads(_native.load_manifest_json(str(manifest_path)))
        except Exception as exc:
            raise from_native_error(exc) from exc

        self._target_spec: dict[str, Any] = loaded["target"]
        if self._target_spec["function"] != target.function:
            raise MalformedInputError(
                f"target function '{target.function}' does not match manifest function "
                f"'{self._target_spec['function']}'"
            )
        self._samples: int = int(loaded["samples"] or 100000)
        self._seed: int = int(loaded["seed"] or session.profile.search_seed)
        self._budget_usd: float = float(loaded["budget_usd"] or session.profile.budget_usd)
        self._raw_toml: str = str(loaded["raw_toml"])

        self._spec_lean: str | None = None
        self._proof_lean: str | None = None
        self._reference_rs: str | None = None
        self._rival_rs: str | None = None
        self._rival_proof_lean: str | None = None
        self._spec_receipt: AnnealReceipt | None = None
        self._rival_receipt: AnnealReceipt | None = None
        self._last_receipt_dict: dict[str, Any] | None = None
        self._last_witness_dict: dict[str, Any] | None = None

    def submit_spec(self, *, spec_lean: str, proof_lean: str, reference_rs: str) -> SpecResult:
        self._spec_lean = spec_lean
        self._proof_lean = proof_lean
        self._reference_rs = reference_rs

        req_json = _native.make_judge_request_json(
            "verify_spec",
            self._target_spec["crate_name"],
            self._target_spec["function"],
            reference_rs,
            spec_lean,
            proof_lean,
            self._session.profile.round_timeout_secs,
        )
        resp = self._session.judge.verify_request(req_json)
        if resp.get("subset_rejected"):
            from .errors import SubsetRejectedError

            raise SubsetRejectedError("; ".join(resp.get("diagnostics", [])))
        if not resp.get("ok"):
            diags = tuple(str(d) for d in resp.get("diagnostics", ["spec rejected"]))
            return SpecRejected(diagnostics=diags)

        raw_rec = resp.get("anneal_receipt") or {}
        rec = AnnealReceipt(
            schema_version=int(raw_rec.get("schema_version", 3)),
            status=str(resp.get("status", "selected_unit_verified")),
            taint_reasons=tuple(str(x) for x in raw_rec.get("taint_reasons", [])),
            elaboration_sandbox=str(raw_rec.get("elaboration_sandbox", "linux_bwrap")),
            sha256=str(resp.get("anneal_receipt_sha256") or _canonical_sha256(raw_rec)),
            raw=raw_rec,
        )
        self._spec_receipt = rec
        return SpecAccepted(receipt=rec)

    def submit_rival(
        self,
        *,
        rival_rs: str,
        proof_lean: str,
        tokens_in: int = 0,
        tokens_out: int = 0,
        attempts: int = 1,
        cost_usd: float | None = None,
    ) -> RivalResult:
        if (
            self._spec_lean is None
            or self._proof_lean is None
            or self._reference_rs is None
            or self._spec_receipt is None
        ):
            raise MalformedInputError("submit_spec must be accepted before submit_rival")

        self._rival_rs = rival_rs
        self._rival_proof_lean = proof_lean

        req_json = _native.make_judge_request_json(
            "verify_rival",
            self._target_spec["crate_name"],
            self._target_spec["function"],
            rival_rs,
            self._spec_lean,
            proof_lean,
            self._session.profile.round_timeout_secs,
        )
        resp = self._session.judge.verify_request(req_json)
        if resp.get("subset_rejected"):
            from .errors import SubsetRejectedError

            raise SubsetRejectedError("; ".join(resp.get("diagnostics", [])))
        if not resp.get("ok"):
            diags = tuple(str(d) for d in resp.get("diagnostics", ["breaker rejected"]))
            return BreakerRejected(diagnostics=diags)

        raw_rival_rec = resp.get("anneal_receipt") or {}
        rival_rec = AnnealReceipt(
            schema_version=int(raw_rival_rec.get("schema_version", 3)),
            status=str(resp.get("status", "selected_unit_verified")),
            taint_reasons=tuple(str(x) for x in raw_rival_rec.get("taint_reasons", [])),
            elaboration_sandbox=str(raw_rival_rec.get("elaboration_sandbox", "linux_bwrap")),
            sha256=str(resp.get("anneal_receipt_sha256") or _canonical_sha256(raw_rival_rec)),
            raw=raw_rival_rec,
        )
        self._rival_receipt = rival_rec

        try:
            diff_raw = _native.run_differential_json(
                json.dumps(self._target_spec),
                self._reference_rs,
                rival_rs,
                self._samples,
                self._seed,
            )
        except Exception as exc:
            raise from_native_error(exc) from exc

        diff: dict[str, Any] = json.loads(diff_raw)
        search_dict = diff["search"]
        search_obj = Search(**search_dict)

        prof = self._session.profile
        if cost_usd is None:
            computed_usd = round(
                (tokens_in / 1_000_000.0) * prof.price_per_mtok_in_usd
                + (tokens_out / 1_000_000.0) * prof.price_per_mtok_out_usd,
                2,
            )
        else:
            computed_usd = cost_usd

        spec_sha = _sha256_text(self._spec_lean)
        spec_proof_sha = _sha256_text(self._proof_lean)
        ref_sha = _sha256_text(self._reference_rs)
        rival_sha = _sha256_text(rival_rs)
        rival_proof_sha = _sha256_text(proof_lean)
        round_id = (
            f"round-{self._target_spec['crate_name']}-"
            f"{self._target_spec['function']}-{spec_sha[:12]}"
        )

        seats_dict = {
            "spec": self._spec_seat.to_dict("spec"),
            "breaker": self._breaker_seat.to_dict("breaker"),
        }
        anneal_pair = {
            "spec": self._spec_receipt.to_summary_dict(),
            "rival": rival_rec.to_summary_dict(),
        }
        prof_dict = prof.to_dict()
        prof_dict["search_mode"] = search_obj.mode
        prof_dict["search_seed"] = self._seed
        if self._session.judge.image_digest():
            prof_dict["judge_image_digest"] = self._session.judge.image_digest()

        if diff["diverged"]:
            cost_obj = BreakCost(
                usd=computed_usd,
                tokens_in=tokens_in,
                tokens_out=tokens_out,
                attempts=attempts,
            )
            witness_doc = {
                "schema": "specbreak-witness/1",
                "round_id": round_id,
                "anneal_tag": self._session.anneal_pin,
                "verdict": "broken",
                "anneal_receipts": anneal_pair,
                "digests": {
                    "spec_sha256": spec_sha,
                    "spec_proof_sha256": spec_proof_sha,
                    "reference_sha256": ref_sha,
                    "rival_sha256": rival_sha,
                    "rival_proof_sha256": rival_proof_sha,
                    "domain_predicate_sha256": self._target_spec["domain_predicate_sha256"],
                },
                "input_vector": diff["witness_input"],
                "reference_output": diff["reference_output"],
                "rival_output": diff["rival_output"],
                "seed": self._seed,
                "seats": seats_dict,
                "flighttape_digests": {"spec_sha256": None, "breaker_sha256": None},
                "budget_used": cost_obj.to_dict(),
            }
            witness_sha = _canonical_sha256(witness_doc)
            input_vec = parse_scalar_values(diff["witness_input"])
            ref_out_raw = diff["reference_output"]
            rival_out_raw = diff["rival_output"]
            ref_out = EvalResult(
                kind=ref_out_raw["kind"],
                ty=ref_out_raw.get("ty"),
                value=ref_out_raw.get("value"),
                message=ref_out_raw.get("message"),
            )
            rival_out = EvalResult(
                kind=rival_out_raw["kind"],
                ty=rival_out_raw.get("ty"),
                value=rival_out_raw.get("value"),
                message=rival_out_raw.get("message"),
            )
            witness_obj = Witness(
                witness_sha256=witness_sha,
                rival_sha256=rival_sha,
                rival_proof_sha256=rival_proof_sha,
                input_vector=input_vec,
                reference_output=ref_out,
                rival_output=rival_out,
            )
            receipt_draft = {
                "schema": "specbreak-receipt/1",
                "receipt_id": "",
                "target": self._target_spec,
                "spec_sha256": spec_sha,
                "reference_sha256": ref_sha,
                "verdict": "broken",
                "break_cost": cost_obj.to_dict(),
                "unbroken_to": None,
                "witness": witness_obj.to_dict(),
                "diagnostics": [],
                "flags": [],
                "profile": prof_dict,
                "search": search_dict,
                "anneal_receipts": anneal_pair,
                "seats": seats_dict,
                "same_family_override": self._same_family_override,
                "scoreboard_eligible": not self._same_family_override,
                "flighttape_digests": {"spec_sha256": None, "breaker_sha256": None},
                "badge": {
                    "label": "specbreak",
                    "message": "pending",
                    "color": "red",
                    "is_error": True,
                },
            }
            final_receipt: dict[str, Any] = json.loads(
                _native.finalize_receipt_json(json.dumps(receipt_draft))
            )
            self._last_receipt_dict = final_receipt
            self._last_witness_dict = witness_doc
            return Broken(
                witness=witness_obj,
                cost=cost_obj,
                search=search_obj,
                receipt=final_receipt,
            )

        budget_obj = Budget(
            usd=self._budget_usd,
            tokens_in=tokens_in if tokens_in > 0 else prof.token_budget_in,
            tokens_out=tokens_out if tokens_out > 0 else prof.token_budget_out,
            attempts=attempts if attempts > 1 else prof.attempt_cap,
        )
        witness_doc = {
            "schema": "specbreak-witness/1",
            "round_id": round_id,
            "anneal_tag": self._session.anneal_pin,
            "verdict": "unbroken",
            "anneal_receipts": anneal_pair,
            "digests": {
                "spec_sha256": spec_sha,
                "spec_proof_sha256": spec_proof_sha,
                "reference_sha256": ref_sha,
                "rival_sha256": rival_sha,
                "rival_proof_sha256": rival_proof_sha,
                "domain_predicate_sha256": self._target_spec["domain_predicate_sha256"],
            },
            "input_vector": None,
            "reference_output": None,
            "rival_output": None,
            "seed": self._seed,
            "seats": seats_dict,
            "flighttape_digests": {"spec_sha256": None, "breaker_sha256": None},
            "budget_used": budget_obj.to_dict(),
        }
        receipt_draft = {
            "schema": "specbreak-receipt/1",
            "receipt_id": "",
            "target": self._target_spec,
            "spec_sha256": spec_sha,
            "reference_sha256": ref_sha,
            "verdict": "unbroken",
            "break_cost": None,
            "unbroken_to": budget_obj.to_dict(),
            "witness": None,
            "diagnostics": [],
            "flags": [],
            "profile": prof_dict,
            "search": search_dict,
            "anneal_receipts": anneal_pair,
            "seats": seats_dict,
            "same_family_override": self._same_family_override,
            "scoreboard_eligible": not self._same_family_override,
            "flighttape_digests": {"spec_sha256": None, "breaker_sha256": None},
            "badge": {
                "label": "specbreak",
                "message": "pending",
                "color": "brightgreen",
                "is_error": False,
            },
        }
        final_receipt = json.loads(_native.finalize_receipt_json(json.dumps(receipt_draft)))
        self._last_receipt_dict = final_receipt
        self._last_witness_dict = witness_doc
        return Unbroken(unbroken_to=budget_obj, search=search_obj, receipt=final_receipt)

    def write_bundle(self, out_dir: str) -> None:
        if (
            self._last_receipt_dict is None
            or self._last_witness_dict is None
            or self._spec_lean is None
            or self._proof_lean is None
            or self._reference_rs is None
        ):
            raise MalformedInputError("round has not produced a receipt yet")
        try:
            _native.write_bundle_json(
                out_dir,
                json.dumps(self._last_receipt_dict),
                json.dumps(self._last_witness_dict),
                self._spec_lean,
                self._proof_lean,
                self._reference_rs,
                self._rival_rs,
                self._rival_proof_lean,
                json.dumps(self._spec_receipt.raw) if self._spec_receipt else None,
                json.dumps(self._rival_receipt.raw) if self._rival_receipt else None,
                self._raw_toml,
            )
        except Exception as exc:
            raise from_native_error(exc) from exc


class Session:
    """Stateless session holding judge configuration, anneal pin, and normalization profile."""

    def __init__(
        self,
        *,
        judge: Judge,
        anneal_pin: str = "anneal-v0.2.0-alpha.17",
        profile: Profile | None = None,
        allow_same_family: bool = False,
    ) -> None:
        expected_pin = _native.anneal_pin()
        if anneal_pin != expected_pin:
            raise MalformedInputError(
                f"anneal_pin '{anneal_pin}' does not match pinned '{expected_pin}'"
            )
        self.judge = judge
        self.anneal_pin = anneal_pin
        self.profile = profile if profile is not None else Profile.load("sb-2026-12-a")
        self.allow_same_family = allow_same_family

    def open_round(
        self,
        *,
        target: Target,
        spec_seat: Seat,
        breaker_seat: Seat,
        allow_same_family: bool | None = None,
    ) -> Round:
        override = self.allow_same_family if allow_same_family is None else allow_same_family
        return Round(
            session=self,
            target=target,
            spec_seat=spec_seat,
            breaker_seat=breaker_seat,
            allow_same_family=override,
        )
