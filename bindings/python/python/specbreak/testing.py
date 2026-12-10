from __future__ import annotations

import hashlib
import json
from dataclasses import dataclass, field
from typing import Any

from . import _native


def _sha256_canonical(obj: Any) -> str:
    raw = json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True)
    canon = _native.canonical_json(raw)
    return hashlib.sha256(canon.encode("utf-8")).hexdigest()


@dataclass
class ScriptedResponse:
    ok: bool
    status: str = "selected_unit_verified"
    diagnostics: list[str] = field(default_factory=list)
    subset_rejected: bool = False
    elaboration_sandbox: str = "linux_bwrap"
    taint_reasons: list[str] = field(default_factory=list)


class ScriptedJudge:
    """Offline fake judge for testing seat workflows without Docker or anneal."""

    def __init__(self, responses: list[ScriptedResponse] | None = None) -> None:
        self._responses: list[ScriptedResponse] = list(responses or [])
        self.requests: list[dict[str, Any]] = []

    def image_digest(self) -> str | None:
        return "scripted-judge:test"

    def verify_request(self, request_json: str) -> dict[str, Any]:
        req: dict[str, Any] = json.loads(request_json)
        self.requests.append(req)
        if self._responses:
            item = self._responses.pop(0)
        else:
            item = ScriptedResponse(ok=True)

        if item.ok:
            anneal_rec = {
                "schema_version": 3,
                "status": item.status,
                "taint_reasons": item.taint_reasons,
                "elaboration_sandbox": item.elaboration_sandbox,
            }
            return {
                "schema": "specbreak-judge/1",
                "ok": True,
                "status": item.status,
                "anneal_receipt": anneal_rec,
                "anneal_receipt_sha256": _sha256_canonical(anneal_rec),
                "subset_rejected": False,
                "diagnostics": [],
                "judge_image_digest": self.image_digest(),
            }

        return {
            "schema": "specbreak-judge/1",
            "ok": False,
            "status": "unsupported" if item.subset_rejected else "rejected",
            "anneal_receipt": None,
            "anneal_receipt_sha256": None,
            "subset_rejected": item.subset_rejected,
            "diagnostics": item.diagnostics or ["scripted rejection"],
            "judge_image_digest": self.image_digest(),
        }
