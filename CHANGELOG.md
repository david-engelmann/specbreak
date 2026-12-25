# Changelog

## v0.1.4 (2026-12-25)

Synchronized release packaging fix:
- Pinned `maturin-version: "v1.16.0"` in `.github/workflows/release.yml` and `maturin>=1.7,<1.17` in `bindings/python/pyproject.toml` to avoid the `maturin 1.17.0` `sdist` hang observed during `v0.1.3` publishing.
- Synchronized crates.io, PyPI, GitHub Releases, docs.rs, and GHCR on `v0.1.4`.

## v0.1.3 (2026-12-24)

Public surface polish, unified launch tagline, and reliable macOS release runners:
- Unified the launch tagline ("Every spec has a price. Spec-driven development made the spec the source of truth. specbreak makes it earn that.") across `Cargo.toml`, `bindings/python/Cargo.toml`, `bindings/python/pyproject.toml`, `src/lib.rs`, `action.yml`, `CITATION.cff`, `README.md`, and the handbook.
- Updated `docs/assets/social-card.svg` / `.png` (1280x640) with the full two-line launch tagline and added `docs/assets/architecture.svg` / `.png` (1280x440) replacing the raw Mermaid block in `README.md` so the architecture diagram renders cleanly on GitHub, crates.io, PyPI, and the handbook.
- Added centered hero banner, Security CI badge, and docs.rs badge to `README.md`, and normalized stale `v0.1.0` labels to `v0.1` across README, handbook, and limitations docs.
- Switched macOS CI and release runners from `macos-latest` (`macos-26-arm64`) to `macos-15` so `universal2` macOS wheel publishing completes reliably without queue starvation.

## v0.1.2 (2026-12-22)

Dependency hardening, security automation, and sandbox manifest checks:
- Upgraded direct dependencies: `sha2` `0.10` to `0.11`, `toml` `0.8` to `1.2`, and `pyo3` `0.23` to `0.30` (preserving `abi3-py39`). Raised `rust-version` MSRV to `1.88` and refreshed `Cargo.lock`.
- Fixed `src/sandbox.rs` to parse `Cargo.toml` documents with `toml::from_str::<toml::Table>`, fail closed on unreadable manifests, and reject `dev-dependencies`, `target.<cfg>.*` dependencies, `[patch]`, and `[replace]` sections.
- Tightened `deny.toml` with explicit `yanked = "deny"` and removed unused license allowances.
- Updated `docker/judge.Dockerfile` builder image to `rust:1.99-bookworm` and added `apt-get upgrade -y --no-install-recommends` in the `debian:bookworm-slim` runtime stage while keeping `cargo-anneal` pinned to `0.2.0-alpha.17`.
- Upgraded GitHub Actions across all workflows, `action.yml`, and `examples/anneal-ci/workflow.yml` to Node 24-compatible major releases and replaced pinned `mdbook 0.4.40` install in CI with `taiki-e/install-action@mdbook`.
- Added `.github/workflows/security.yml` running `cargo-deny`, pull-request dependency review, and Trivy container scanning (`HIGH`/`CRITICAL`, fixable CVEs fail CI) on pushes, pull requests, and a weekly schedule.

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
