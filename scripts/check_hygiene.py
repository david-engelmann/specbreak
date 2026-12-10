#!/usr/bin/env python3
"""Repository hygiene check for specbreak.

Enforces:
1. Zero em dashes (U+2014) and zero en dashes (U+2013) in all checked files.
2. No secret-like patterns in tracked or workspace source files.
"""

from __future__ import annotations

import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent

SKIP_DIRS = {
    ".git",
    "target",
    ".venv",
    ".mypy_cache",
    ".pytest_cache",
    "__pycache__",
    "book/book",
    "dist",
    "build",
}

TEXT_EXTS = {
    ".rs",
    ".py",
    ".pyi",
    ".toml",
    ".json",
    ".md",
    ".yml",
    ".yaml",
    ".lean",
    ".sh",
    ".svg",
    ".txt",
    ".Dockerfile",
}

SECRET_PATTERNS = [
    re.compile(r"ghp_[A-Za-z0-9]{20,}"),
    re.compile(r"github_pat_[A-Za-z0-9_]{20,}"),
    re.compile(r"sk-[A-Za-z0-9]{20,}"),
    re.compile(r"AKIA[0-9A-Z]{16}"),
    re.compile(r"-----BEGIN (?:RSA |EC |OPENSSH )?PRIVATE KEY-----"),
    re.compile(r"crates_io_token\s*="),
]


def should_scan(path: pathlib.Path) -> bool:
    rel = path.relative_to(ROOT)
    parts = rel.parts
    for i in range(len(parts)):
        prefix = "/".join(parts[: i + 1])
        if parts[i] in SKIP_DIRS or prefix in SKIP_DIRS:
            return False
    if path.name in {"Dockerfile", "judge.Dockerfile", "py.typed", "LICENSE-MIT", "LICENSE-APACHE"}:
        return True
    return path.suffix in TEXT_EXTS


def main() -> int:
    failures: list[str] = []
    scanned = 0
    for path in sorted(ROOT.rglob("*")):
        if not path.is_file() or not should_scan(path):
            continue
        scanned += 1
        rel = path.relative_to(ROOT).as_posix()
        try:
            text = path.read_text(encoding="utf-8")
        except UnicodeDecodeError:
            failures.append(f"{rel}: non-UTF-8 text file")
            continue

        for lineno, line in enumerate(text.splitlines(), start=1):
            if "\u2014" in line:
                failures.append(f"{rel}:{lineno}: contains em dash (U+2014)")
            if "\u2013" in line:
                failures.append(f"{rel}:{lineno}: contains en dash (U+2013)")
            for pat in SECRET_PATTERNS:
                if pat.search(line):
                    failures.append(f"{rel}:{lineno}: matches secret pattern {pat.pattern}")

    if failures:
        for f in failures:
            print(f"HYGIENE FAIL: {f}", file=sys.stderr)
        return 1

    print(f"hygiene ok ({scanned} files scanned)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
