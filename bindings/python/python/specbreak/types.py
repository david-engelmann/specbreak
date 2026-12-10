from __future__ import annotations

import json
from dataclasses import dataclass
from typing import Any, Literal, Union

from . import _native
from .errors import MalformedInputError, from_native_error

ModelFamily = Literal["anthropic", "openai", "google", "xai", "open-weights", "other"]
ScalarType = Literal["bool", "u8", "u16", "u32", "u64", "i8", "i16", "i32", "i64"]
SearchMode = Literal["exhaustive", "sampled"]
VerdictKind = Literal[
    "broken",
    "unbroken",
    "spec_rejected",
    "breaker_rejected",
    "judge_unavailable",
]


def _to_canonical_json(obj: Any) -> str:
    raw = json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True)
    return _native.canonical_json(raw)


@dataclass(frozen=True)
class ScalarValue:
    ty: ScalarType
    value: str

    def to_dict(self) -> dict[str, Any]:
        return {"ty": self.ty, "value": self.value}


@dataclass(frozen=True)
class EvalResult:
    kind: Literal["value", "panic"]
    ty: ScalarType | None = None
    value: str | None = None
    message: str | None = None

    def to_dict(self) -> dict[str, Any]:
        return {
            "kind": self.kind,
            "ty": self.ty,
            "value": self.value,
            "message": self.message,
        }


@dataclass(frozen=True)
class Seat:
    family: ModelFamily
    model: str
    role: Literal["spec", "breaker"] = "spec"

    def to_dict(self, role: Literal["spec", "breaker"] | None = None) -> dict[str, Any]:
        return {
            "role": role if role is not None else self.role,
            "family": self.family,
            "model": self.model,
        }


@dataclass(frozen=True)
class Target:
    manifest: str
    function: str


@dataclass(frozen=True)
class Profile:
    schema: str
    profile_id: str
    date_stamp: str
    breaker_family: ModelFamily
    breaker_model: str
    token_budget_in: int
    token_budget_out: int
    attempt_cap: int
    round_timeout_secs: int
    budget_usd: float
    price_per_mtok_in_usd: float
    price_per_mtok_out_usd: float
    price_table_sha256: str
    anneal_tag: str
    judge_image_digest: str
    search_mode: SearchMode
    search_seed: int

    @classmethod
    def load(cls, id_or_path: str) -> Profile:
        try:
            raw = _native.load_profile_json(id_or_path)
        except Exception as exc:
            raise from_native_error(exc) from exc
        data: dict[str, Any] = json.loads(raw)
        return cls(**data)

    def to_dict(self) -> dict[str, Any]:
        return {
            "anneal_tag": self.anneal_tag,
            "attempt_cap": self.attempt_cap,
            "breaker_family": self.breaker_family,
            "breaker_model": self.breaker_model,
            "budget_usd": self.budget_usd,
            "date_stamp": self.date_stamp,
            "judge_image_digest": self.judge_image_digest,
            "price_per_mtok_in_usd": self.price_per_mtok_in_usd,
            "price_per_mtok_out_usd": self.price_per_mtok_out_usd,
            "price_table_sha256": self.price_table_sha256,
            "profile_id": self.profile_id,
            "round_timeout_secs": self.round_timeout_secs,
            "schema": self.schema,
            "search_mode": self.search_mode,
            "search_seed": self.search_seed,
            "token_budget_in": self.token_budget_in,
            "token_budget_out": self.token_budget_out,
        }

    def to_canonical_json(self) -> str:
        return _to_canonical_json(self.to_dict())


@dataclass(frozen=True)
class BreakCost:
    usd: float
    tokens_in: int = 0
    tokens_out: int = 0
    attempts: int = 1

    def to_dict(self) -> dict[str, Any]:
        return {
            "attempts": self.attempts,
            "tokens_in": self.tokens_in,
            "tokens_out": self.tokens_out,
            "usd": self.usd,
        }


@dataclass(frozen=True)
class Budget:
    usd: float
    tokens_in: int = 0
    tokens_out: int = 0
    attempts: int = 0

    def to_dict(self) -> dict[str, Any]:
        return {
            "attempts": self.attempts,
            "tokens_in": self.tokens_in,
            "tokens_out": self.tokens_out,
            "usd": self.usd,
        }


@dataclass(frozen=True)
class Search:
    mode: SearchMode
    domain_size: str = "0"
    samples: int = 0
    seed: int = 20261210
    boundary_set_sha256: str = ""
    statement: str = ""

    def to_dict(self) -> dict[str, Any]:
        return {
            "boundary_set_sha256": self.boundary_set_sha256,
            "domain_size": self.domain_size,
            "mode": self.mode,
            "samples": self.samples,
            "seed": self.seed,
            "statement": self.statement,
        }


@dataclass(frozen=True)
class Witness:
    witness_sha256: str
    rival_sha256: str
    rival_proof_sha256: str
    input_vector: tuple[ScalarValue, ...]
    reference_output: EvalResult
    rival_output: EvalResult

    def to_dict(self) -> dict[str, Any]:
        return {
            "input_vector": [v.to_dict() for v in self.input_vector],
            "reference_output": self.reference_output.to_dict(),
            "rival_output": self.rival_output.to_dict(),
            "rival_proof_sha256": self.rival_proof_sha256,
            "rival_sha256": self.rival_sha256,
            "witness_sha256": self.witness_sha256,
        }


@dataclass(frozen=True)
class AnnealReceipt:
    schema_version: int
    status: str
    taint_reasons: tuple[str, ...]
    elaboration_sandbox: str
    sha256: str
    raw: dict[str, Any]

    def to_summary_dict(self) -> dict[str, Any]:
        return {
            "elaboration_sandbox": self.elaboration_sandbox,
            "schema_version": self.schema_version,
            "sha256": self.sha256,
            "status": self.status,
            "taint_reasons": list(self.taint_reasons),
        }


@dataclass(frozen=True)
class SpecAccepted:
    receipt: AnnealReceipt


@dataclass(frozen=True)
class SpecRejected:
    diagnostics: tuple[str, ...]


SpecResult = Union[SpecAccepted, SpecRejected]


@dataclass(frozen=True)
class BreakerRejected:
    diagnostics: tuple[str, ...]


@dataclass(frozen=True)
class Broken:
    witness: Witness
    cost: BreakCost
    search: Search
    receipt: dict[str, Any]

    def to_canonical_json(self) -> str:
        return _to_canonical_json(self.receipt)


@dataclass(frozen=True)
class Unbroken:
    unbroken_to: Budget
    search: Search
    receipt: dict[str, Any]

    def to_canonical_json(self) -> str:
        return _to_canonical_json(self.receipt)


RivalResult = Union[BreakerRejected, Broken, Unbroken]


@dataclass(frozen=True)
class VerifyResult:
    ok: bool
    path: str
    receipt_id: str
    witness_sha256: str | None
    verdict: VerdictKind
    replayed_differential: bool
    checks: tuple[str, ...]


@dataclass(frozen=True)
class BadgeArtifacts:
    label: str
    message: str
    color: str
    is_error: bool
    svg: str
    endpoint: dict[str, Any]


def parse_scalar_values(items: list[dict[str, Any]]) -> tuple[ScalarValue, ...]:
    out: list[ScalarValue] = []
    for item in items:
        ty = item["ty"]
        val = str(item["value"])
        if ty not in ("bool", "u8", "u16", "u32", "u64", "i8", "i16", "i32", "i64"):
            raise MalformedInputError(f"unknown scalar type {ty!r}")
        out.append(ScalarValue(ty=ty, value=val))
    return tuple(out)
