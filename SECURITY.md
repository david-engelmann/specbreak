# Security Policy

## Reporting a Vulnerability

If you discover a security vulnerability in `specbreak` (for example a sandbox bypass in pre-compile Rust scanning, `mayflybox` isolation, Receipt Schema v3 taint checking, or judge protocol handling), please report it privately via GitHub Security Advisories at:

https://github.com/david-engelmann/specbreak/security/advisories/new

Please do not open a public issue with exploit details before we have had a chance to investigate and patch it.

## Scope

- Pre-compile scanner rejecting `build.rs`, proc macros, external dependencies, and `unsafe`.
- Receipt Schema v3 fail-closed checks on `taint_reasons` and `elaboration_sandbox`.
- `specbreak-judge/1` protocol and container isolation (`docker/judge.Dockerfile`).
- Differential runner sandboxing on Linux (`mayflybox`) and macOS.
