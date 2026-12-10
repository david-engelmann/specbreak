# v0.1.0 Benchmarks

The v0.1.0 benchmark suite contains 8 intentionally weak specifications paired with known proof-carrying wrong rivals, plus 2 tight control specifications that hold against attack.

All 10 benchmarks are verified untainted (`linux_bwrap`, `taint_reasons == []`) against pinned `anneal-v0.2.0-alpha.17` on Linux `x86_64` CI, and their committed bundles are re-verified and differentially replayed on Ubuntu `x86_64`, Ubuntu `aarch64`, and macOS `arm64`:

| Target | Verdict | Search Mode | Concrete Witness Input | Ref Output | Rival Output | Receipt Prefix |
| --- | --- | --- | --- | --- | --- | --- |
| `clamp_u8` | `broken` | `exhaustive` | `x=1, lo=0, hi=1` | `1` | `0` | `e63d4578db22` |
| `min_u8` | `broken` | `exhaustive` | `a=1, b=1` | `1` | `0` | `7a69bdcab9a0` |
| `max_u8` | `broken` | `exhaustive` | `a=0, b=0` | `0` | `255` | `7aefadb28845` |
| `saturating_sub_u8` | `broken` | `exhaustive` | `a=1, b=0` | `1` | `0` | `2cf2b11e9122` |
| `is_even_u16` | `broken` | `exhaustive` | `x=0` | `true` | `false` | `b46a4d1ea075` |
| `stage_next_u8` | `broken` | `exhaustive` | `stage=0, pulled=1` | `1` | `0` | `b5132e8f2db0` |
| `budget_remaining_u32` | `broken` | `sampled` | `budget=1, spent=0` | `1` | `0` | `d78c2b5aae96` |
| `lease_remaining_u64` | `broken` | `sampled` | `lease=1, elapsed=0` | `1` | `0` | `f7eafe07bac6` |
| `control_max_u8` | `unbroken` | `exhaustive` | None | Exact match | Exact match | `622bc6f66b93` |
| `control_saturating_sub_u8` | `unbroken` | `exhaustive` | None | Exact match | Exact match | `a54a86b56b53` |
