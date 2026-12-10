## Summary

Describe the change and why it is needed.

## Verification

- [ ] `python3 scripts/check_hygiene.py` passes (zero em/en dashes, zero secrets)
- [ ] `cargo fmt --check` and `cargo clippy --workspace --exclude specbreak-python --all-targets -- -D warnings` pass
- [ ] `cargo test --workspace --exclude specbreak-python` and `cargo test --doc -p specbreak` pass
- [ ] `python3 tests/independent_emitter.py` passes
- [ ] `mdbook build book` passes (if docs or handbook changed)
