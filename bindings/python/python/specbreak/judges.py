from __future__ import annotations

import json
from dataclasses import dataclass
from typing import Any, Protocol

from . import _native
from .errors import from_native_error


class Judge(Protocol):
    def verify_request(self, request_json: str) -> dict[str, Any]: ...
    def image_digest(self) -> str | None: ...


@dataclass(frozen=True)
class Docker:
    image: str = "ghcr.io/david-engelmann/specbreak-judge:anneal-v0.2.0-alpha.17"

    def image_digest(self) -> str | None:
        return None

    def verify_request(self, request_json: str) -> dict[str, Any]:
        cfg = json.dumps({"kind": "docker", "image": self.image})
        try:
            raw = _native.judge_verify_json(cfg, request_json)
        except Exception as exc:
            raise from_native_error(exc) from exc
        result: dict[str, Any] = json.loads(raw)
        return result


@dataclass(frozen=True)
class Command:
    command: str

    def image_digest(self) -> str | None:
        return None

    def verify_request(self, request_json: str) -> dict[str, Any]:
        cfg = json.dumps({"kind": "command", "command": self.command})
        try:
            raw = _native.judge_verify_json(cfg, request_json)
        except Exception as exc:
            raise from_native_error(exc) from exc
        result: dict[str, Any] = json.loads(raw)
        return result


@dataclass(frozen=True)
class Local:
    def image_digest(self) -> str | None:
        return None

    def verify_request(self, request_json: str) -> dict[str, Any]:
        cfg = json.dumps({"kind": "local"})
        try:
            raw = _native.judge_verify_json(cfg, request_json)
        except Exception as exc:
            raise from_native_error(exc) from exc
        result: dict[str, Any] = json.loads(raw)
        return result


@dataclass(frozen=True)
class Replay:
    bundle_dir: str

    def image_digest(self) -> str | None:
        return None

    def verify_request(self, request_json: str) -> dict[str, Any]:
        cfg = json.dumps({"kind": "replay", "bundle_dir": self.bundle_dir})
        try:
            raw = _native.judge_verify_json(cfg, request_json)
        except Exception as exc:
            raise from_native_error(exc) from exc
        result: dict[str, Any] = json.loads(raw)
        return result
