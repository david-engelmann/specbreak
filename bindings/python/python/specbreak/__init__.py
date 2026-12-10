from __future__ import annotations

import json
import pathlib
from typing import Any

from . import _native, judges, testing
from .errors import (
    BrokenError,
    JudgeUnavailableError,
    MalformedInputError,
    MissingInputError,
    PolicyRejectedError,
    SameFamilyError,
    SpecbreakError,
    SubsetRejectedError,
    UsageError,
    VerificationFailedError,
    from_native_error,
)
from .session import Round, Session
from .types import (
    AnnealReceipt,
    BadgeArtifacts,
    BreakCost,
    BreakerRejected,
    Broken,
    Budget,
    EvalResult,
    Profile,
    RivalResult,
    ScalarValue,
    Search,
    Seat,
    SpecAccepted,
    SpecRejected,
    SpecResult,
    Target,
    Unbroken,
    VerifyResult,
    Witness,
)


def anneal_pin() -> str:
    return _native.anneal_pin()


def schema(name: str) -> dict[str, Any]:
    try:
        raw = _native.schema_json(name)
    except Exception as exc:
        raise from_native_error(exc) from exc
    result: dict[str, Any] = json.loads(raw)
    return result


def verify(path: str | pathlib.Path) -> VerifyResult:
    try:
        raw = _native.verify_bundle_json(str(path))
    except Exception as exc:
        raise from_native_error(exc) from exc
    data: dict[str, Any] = json.loads(raw)
    return VerifyResult(
        ok=bool(data["ok"]),
        path=str(data["path"]),
        receipt_id=str(data["receipt_id"]),
        witness_sha256=data.get("witness_sha256"),
        verdict=data["verdict"],
        replayed_differential=bool(data["replayed_differential"]),
        checks=tuple(str(c) for c in data.get("checks", [])),
    )


def replay(path: str | pathlib.Path) -> VerifyResult:
    return verify(path)


def badge(
    receipt_path: str | pathlib.Path,
    *,
    svg_path: str | pathlib.Path | None = None,
    endpoint_json_path: str | pathlib.Path | None = None,
) -> BadgeArtifacts:
    p = pathlib.Path(receipt_path)
    try:
        raw = _native.badge_from_receipt_json(str(p))
    except Exception as exc:
        raise from_native_error(exc) from exc
    data: dict[str, Any] = json.loads(raw)
    b = data["badge"]
    svg_text = str(data["svg"])
    endpoint_obj: dict[str, Any] = data["endpoint"]

    out_svg = pathlib.Path(svg_path) if svg_path is not None else p.parent / "badge.svg"
    out_json = (
        pathlib.Path(endpoint_json_path)
        if endpoint_json_path is not None
        else p.parent / "badge.json"
    )
    out_svg.write_text(svg_text, encoding="utf-8")
    out_json.write_text(
        _native.canonical_json(json.dumps(endpoint_obj, sort_keys=True, separators=(",", ":")))
        + "\n",
        encoding="utf-8",
    )
    return BadgeArtifacts(
        label=str(b["label"]),
        message=str(b["message"]),
        color=str(b["color"]),
        is_error=bool(b["is_error"]),
        svg=svg_text,
        endpoint=endpoint_obj,
    )


__version__: str = "0.1.0"


__all__ = [
    "__version__",
    "AnnealReceipt",
    "BadgeArtifacts",
    "BreakCost",
    "BreakerRejected",
    "Broken",
    "BrokenError",
    "Budget",
    "EvalResult",
    "JudgeUnavailableError",
    "MalformedInputError",
    "MissingInputError",
    "PolicyRejectedError",
    "Profile",
    "RivalResult",
    "Round",
    "SameFamilyError",
    "ScalarValue",
    "Search",
    "Seat",
    "Session",
    "SpecAccepted",
    "SpecRejected",
    "SpecResult",
    "SpecbreakError",
    "SubsetRejectedError",
    "Target",
    "Unbroken",
    "UsageError",
    "VerificationFailedError",
    "VerifyResult",
    "Witness",
    "anneal_pin",
    "badge",
    "judges",
    "replay",
    "schema",
    "testing",
    "verify",
]
