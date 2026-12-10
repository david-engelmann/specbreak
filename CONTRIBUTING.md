# Contributing to specbreak

Contributions are welcome, especially new benchmark specifications, differential domain generators, schema tooling, and integrations.

## Development Setup

```sh
cargo test --workspace --exclude specbreak-python
cargo test --doc -p specbreak
cargo clippy --workspace --exclude specbreak-python --all-targets -- -D warnings
cargo fmt --check
python3 scripts/check_hygiene.py
python3 tests/independent_emitter.py
```

For Python bindings:

```sh
python3 -m pip install maturin mypy
maturin develop --manifest-path bindings/python/Cargo.toml
python3 -m unittest discover -s bindings/python/tests -v
mypy --strict bindings/python/python/specbreak bindings/python/tests examples/python_quickstart.py
```

## House Rules

1. Use only the name `specbreak`.
2. Zero em dashes (U+2014) and zero en dashes (U+2013) anywhere in code, docs, or commit messages. `scripts/check_hygiene.py` enforces this in CI.
3. Never track `google/anneal` `main`. Bumping `anneal-v0.2.0-alpha.17` requires a dedicated PR that re-runs every benchmark target on Linux `x86_64`.
4. Never commit `.env` files, credentials, or secrets.
5. By contributing, you agree that your contributions are dual-licensed under MIT OR Apache-2.0.
