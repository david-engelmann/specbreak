#!/usr/bin/env python3
"""Extracts and runs the Rust Quickstart snippet from README.md in an empty temp directory."""

from __future__ import annotations

import argparse
import pathlib
import re
import subprocess
import tempfile


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--repo", default=str(pathlib.Path(__file__).resolve().parent.parent))
    parser.add_argument("--offline", action="store_true", help="Pass --offline to cargo run")
    args = parser.parse_args()

    repo = pathlib.Path(args.repo).resolve()
    readme = (repo / "README.md").read_text(encoding="utf-8")
    m = re.search(
        r"## Quickstart \(Rust\).*?```rust\n(.*?)```",
        readme,
        flags=re.DOTALL,
    )
    if not m:
        raise RuntimeError("Could not locate Rust quickstart block in README.md")
    rust_code = m.group(1)

    with tempfile.TemporaryDirectory() as tmpdir:
        proj = pathlib.Path(tmpdir) / "specbreak-rust-quickstart"
        proj.mkdir()
        subprocess.run(["cargo", "init", "--bin", "--name", "specbreak-rust-quickstart"], cwd=proj, check=True)
        cargo_toml = proj / "Cargo.toml"
        cargo_toml.write_text(
            cargo_toml.read_text(encoding="utf-8")
            + f'\nspecbreak = {{ path = "{repo.as_posix()}" }}\n',
            encoding="utf-8",
        )
        lock_src = repo / "Cargo.lock"
        if lock_src.is_file():
            (proj / "Cargo.lock").write_bytes(lock_src.read_bytes())
        (proj / "src" / "main.rs").write_text(rust_code, encoding="utf-8")
        cmd = ["cargo", "run"]
        if args.offline:
            cmd.append("--offline")
        subprocess.run(cmd, cwd=proj, check=True)

    print("Rust README quickstart passed in empty directory")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
