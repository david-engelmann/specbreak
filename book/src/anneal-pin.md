# google/anneal Pin Notes

- **Pinned release tag**: `anneal-v0.2.0-alpha.17` (published `2026-12-09T22:46:57Z`)
- **Pinned crate**: `cargo-anneal 0.2.0-alpha.17`
- **Pinned Linux toolchain archive**: `anneal-toolchain-463c29e117db-2bde6c507895aa84` (`anneal-toolchain-linux-x86_64.tar.zst`, SHA-256 `2bde6c507895aa840b51a90936f3ddf821e018bc2949cd261478ae0e62ea47ce`)
- **Receipt schema**: Receipt Schema v3 (`"schema_version": 3`)

## Policy

1. Never track `google/anneal` `main`.
2. Bump this pin only in a dedicated PR that re-runs the entire `specbreak` benchmark suite and re-checks `google/anneal` open issues.
3. `specbreak` refuses any `anneal` Receipt Schema v3 whose `taint_reasons` is non-empty or whose `elaboration_sandbox` is `"none"`.

## Open Issue Snapshot (2026-12-10)

- `#39`: spec ergonomics and anti-vacuity checks (not yet an adversarial cross-family break pricer; if upstream ships adequacy/anti-vacuity outputs, `specbreak` will consume them instead of duplicating them).
- `#53`: ship specs and receipts with crates.
- `#54`: claim cache.
- `#22`: translation validation research.
- `#986`, `#987`, `#988`: recent defects in Profile v1 stepper / MIR-eval / macOS omnibus builds (`anneal` remains `x86_64` Linux glibc only for local execution).
