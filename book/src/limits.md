# What specbreak Does Not Prove

`specbreak` measures how cheaply a rival model from a different family can ship a wrong Rust implementation that still passes your formal specification. It is an adversarial audit tool, not an adequacy proof.

## 1. Unbroken Is Not Adequacy

`unbroken to $50` means only that the breaker seat failed to produce an accepted break within the stated dollar budget, token limits, attempt cap, and search space. A smarter breaker, a different prompt, or a slightly higher budget can still break the spec tomorrow.

## 2. Break Cost Is Only Comparable Inside One Profile

Dollar prices depend on:
- The breaker model family and exact model id.
- The price table and date stamp in force.
- Input and output token caps, attempt caps, and round timeout.
- Search mode and PRNG seed.

Never rank, compare, or average break costs across receipts that carry different normalization profile ids (`profile.profile_id`).

## 3. The Pinned Alpha Subset Is Tiny

`google/anneal` `anneal-v0.2.0-alpha.17` Profile v1 covers loop-free pointer-free scalar Rust functions. Complex data structures, references, slices, loops, and concurrency are rejected fail-closed by `anneal` (exit code `3`). As `anneal` expands Profile v2/v3, `specbreak` keeps its differential and domain layers type-generic, but `v0.1.x` targets scalar Profile v1 functions only.

## 4. Sampled Search Is Weaker Than Exhaustive Search

Exhaustive differential testing is guaranteed for `u8`, `i8`, `u16`, `i16`, and `bool` domains up to 2^24 points. Larger domains (`u32`, `u64`, `i32`, `i64`) use boundary combinations plus seeded SplitMix64 sampling. A sampled `unbroken` receipt carries `"sampled, not exhaustive"` in its search statement and appends ` (sampled)` to the badge text so it never claims exhaustive coverage.

## 5. Witnesses Depend on the Declared Domain and Reference

- **Declared domain predicate**: Differential testing checks only inputs that satisfy `domain_predicate`. If `domain_predicate` is narrower than the spec's actual precondition, breaks outside it are missed; if wider, spurious disagreements could occur unless checked against the spec's precondition.
- **Reference implementation as intent oracle**: The reference implementation stands in for human intent. If `reference.rs` itself contains a bug, a spec that matches the buggy reference appears adequate while an actually intended implementation would trigger a witness.
