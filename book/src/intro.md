# specbreak Handbook

![specbreak: Every spec has a price.](https://raw.githubusercontent.com/david-engelmann/specbreak/main/docs/assets/social-card.png)

**Every spec has a price.**

Spec-driven development made the spec the source of truth. `specbreak` makes it earn that.

`specbreak` is **the first tool that prices a spec**: a proof tells you the code matches the spec, whereas only an attack on the spec tells you the spec matches your intent. A specification is as strong as the cheapest wrong program it accepts.

## Two-Seat Adversarial Game

![specbreak architecture](https://raw.githubusercontent.com/david-engelmann/specbreak/main/docs/assets/architecture.png)

1. **Spec seat**: Writes a specification (`Spec.lean`) in `google/anneal`'s Lean 4 subset and proves a reference Rust implementation (`reference.rs` + `Proof.lean`) against it.
2. **Breaker seat**: Drawn from a different model family than the spec seat (enforced fail-closed unless `--allow-same-family` is recorded). Sees only the spec and Rust signature, and tries to ship a wrong Rust program (`rival.rs`) with its own valid kernel-checked proof (`rival_proof.lean`).
3. **Judge & Differential Runner**: Elaborates both proofs under pinned `google/anneal` (`anneal-v0.2.0-alpha.17`) inside an untainted sandbox (`linux_bwrap` or `linux_landlock_seccomp`), compiles both functions natively, executes the rival in a `mayflybox` sandbox path, and records the first concrete witness input on which they disagree.

## Links

- [GitHub Repository](https://github.com/david-engelmann/specbreak)
- [Crates.io](https://crates.io/crates/specbreak)
- [docs.rs](https://docs.rs/specbreak)
- [PyPI](https://pypi.org/project/specbreak/)
