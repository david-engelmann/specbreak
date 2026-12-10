# Changelog

## v0.1.1 (2026-12-10)

Release automation and packaging hardening:
- Pin Linux release jobs in `.github/workflows/release.yml` to `ubuntu-24.04` LTS for reliable `musl-tools` installation.
- Filter `publish-pypi` artifact downloads to `wheels-*` and `sdist` (matching `publish-github-release`) before PyPI OIDC Trusted Publishing.
- End-to-end automated OIDC release across crates.io, PyPI, GitHub Releases (SHA256SUMS + SLSA attestations), and GHCR.

## v0.1.0 (2026-12-10)

Initial public release of `specbreak`:
- Rust library and CLI (`specbreak`, `specbreak-judge`) pinned to `google/anneal` `anneal-v0.2.0-alpha.17`.
- Judge backends: `docker`, `command`, `replay`, and `local` (Linux `x86_64` glibc only; exits `3` elsewhere).
- Native differential runner with exhaustive search (for `u8`, `u16`, `i8`, `i16`, `bool` up to 2^24 points) and seeded sampled search, running rival code through `mayflybox` on Linux or a disposable scrubbed directory.
- Published JSON Schemas (`specbreak-receipt/1`, `specbreak-witness/1`, `specbreak-judge/1`, `specbreak-profile/1`), normalization profile `sb-2026-12-a`, and 6+ canonical test vectors verified by an independent minimal emitter.
- Offline SVG and shields.io endpoint JSON badge generator (`specbreak badge`).
- Framework-agnostic Python bindings (`bindings/python`, `abi3-py39`, `py.typed`, `.pyi` stubs, `specbreak.testing.ScriptedJudge`).
- 10 benchmark targets (8 weak + 2 controls) under `benchmark/` verified against `anneal-v0.2.0-alpha.17`.
- Composite GitHub Action (`action.yml`) and two-step `anneal` + `specbreak` CI example (`examples/anneal-ci/`).
