#!/usr/bin/env python3
"""Run all benchmark targets in benchmark/targets/ and assert expected verdicts."""

from __future__ import annotations

import argparse
import json
import pathlib
import subprocess
import sys
import tempfile


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--bin", required=True, help="Path to specbreak binary")
    parser.add_argument("--judge", default="docker", choices=["local", "docker", "command"])
    parser.add_argument("--docker-image", default="specbreak-judge:anneal-v0.2.0-alpha.17")
    parser.add_argument("--root", default="benchmark")
    parser.add_argument("--commit-bundles", action="store_true", help="Write/update committed_bundle/")
    args = parser.parse_args()

    bench_list = subprocess.run(
        [args.bin, "bench", "list", "--root", args.root, "--format", "json"],
        check=True,
        capture_output=True,
        text=True,
    )
    entries = json.loads(bench_list.stdout)
    if len(entries) < 10:
        print(f"expected at least 10 benchmark entries, found {len(entries)}", file=sys.stderr)
        return 1

    weak_count = sum(1 for e in entries if e["kind"] == "weak")
    ctrl_count = sum(1 for e in entries if e["kind"] == "control")
    print(f"Running {len(entries)} benchmarks ({weak_count} weak, {ctrl_count} control) via {args.judge}")

    failures: list[str] = []
    for entry in entries:
        name = entry["name"]
        expected_verdict = entry["expected_verdict"]
        expected_rc = 1 if expected_verdict == "broken" else 0
        manifest = pathlib.Path(entry["manifest_path"])

        try:
            if args.commit_bundles:
                out_dir = manifest.parent / "committed_bundle"
                run_bench(args, name, manifest, out_dir, expected_verdict, expected_rc)
            else:
                with tempfile.TemporaryDirectory() as tmpdir:
                    out_dir = pathlib.Path(tmpdir) / name
                    run_bench(args, name, manifest, out_dir, expected_verdict, expected_rc)
        except RuntimeError as exc:
            failures.append(f"{name}: {exc}")

    if failures:
        print(f"{len(failures)} benchmark target(s) failed:", file=sys.stderr)
        for msg in failures:
            print(f"  {msg}", file=sys.stderr)
        return 1

    print("All benchmark targets passed!")
    return 0


def run_bench(
    args: argparse.Namespace,
    name: str,
    manifest: pathlib.Path,
    out_dir: pathlib.Path,
    expected_verdict: str,
    expected_rc: int,
) -> None:
    cmd = [
        args.bin,
        "run",
        str(manifest),
        "--judge",
        args.judge,
        "--out",
        str(out_dir),
        "--format",
        "json",
    ]
    if args.judge == "docker":
        cmd.extend(["--docker-image", args.docker_image])

    proc = subprocess.run(cmd, capture_output=True, text=True)
    if proc.returncode != expected_rc:
        raise RuntimeError(
            f"expected exit {expected_rc}, got {proc.returncode}\nstdout={proc.stdout}\nstderr={proc.stderr}"
        )

    receipt = json.loads((out_dir / "receipt.json").read_text(encoding="utf-8"))
    if receipt["verdict"] != expected_verdict:
        raise RuntimeError(
            f"expected verdict {expected_verdict}, got {receipt['verdict']}; "
            f"diagnostics={receipt.get('diagnostics')}"
        )

    # Verify untainted anneal receipts
    for seat in ("spec", "rival"):
        ar = receipt["anneal_receipts"][seat]
        if ar is None or ar["taint_reasons"] or ar["elaboration_sandbox"] == "none":
            raise RuntimeError(f"invalid/tainted anneal receipt for {seat}: {ar}")

    # Verify offline replay
    subprocess.run([args.bin, "verify", str(out_dir), "--format", "json"], check=True, capture_output=True)
    subprocess.run([args.bin, "replay", str(out_dir), "--format", "json"], check=True, capture_output=True)
    print(f"OK   {name:<26} verdict={receipt['verdict']:<9} mode={receipt['search']['mode']}")


if __name__ == "__main__":
    raise SystemExit(main())
