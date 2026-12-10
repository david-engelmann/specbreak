# specbreak Benchmark (v0.1.0 Subset: 8 Weak + 2 Control)

All 10 targets in `v0.1.0` are loop-free scalar Rust functions targeting `google/anneal` `anneal-v0.2.0-alpha.17` Profile v1 (`#![no_std]`). Each target has a verified `reference.rs`, a deliberately weak or full `Spec.lean`, a `Proof.lean` for the reference, a `rival.rs`, and a `rival_proof.lean` for the rival.

## Weak Specs (8)

1. `clamp_u8`: `clamp(x: u8, lo: u8, hi: u8) -> u8` (exhaustive, domain `lo <= hi`). Weak spec requires only `lo <= r && r <= hi`. Rival returns `lo`.
2. `max_u8`: `max(a: u8, b: u8) -> u8` (exhaustive). Weak spec requires only `r >= a && r >= b`. Rival returns `255`.
3. `min_u8`: `min(a: u8, b: u8) -> u8` (exhaustive). Weak spec requires only `r <= a && r <= b`. Rival returns `0`.
4. `saturating_sub_u8`: `saturating_sub(a: u8, b: u8) -> u8` (exhaustive). Weak spec requires only `r <= a`. Rival returns `0`.
5. `is_even_u16`: `is_even(x: u16) -> bool` (exhaustive). Weak spec requires only `r = true -> x % 2 = 0`. Rival returns `false`.
6. `stage_next_u8`: `stage_next(stage: u8, pulled: u8) -> u8` (exhaustive, domain `stage <= 10 && pulled <= 1`). Weak spec requires only `r >= stage`. Rival returns `stage`.
7. `budget_remaining_u32`: `budget_remaining(budget: u32, spent: u32) -> u32` (sampled). Weak spec requires only `r <= budget`. Rival returns `0`.
8. `lease_remaining_u64`: `lease_remaining(deadline: u64, now: u64) -> u64` (sampled). Weak spec requires only `r <= deadline`. Rival returns `0`.

## Controls (2)

9. `control_max_u8`: `max(a: u8, b: u8) -> u8` (exhaustive). Full spec requires `r >= a && r >= b && (r = a || r = b)`. Rival is an equivalent implementation (`if b > a { b } else { a }`). Expected: `unbroken`.
10. `control_saturating_sub_u8`: `saturating_sub(a: u8, b: u8) -> u8` (exhaustive). Full spec requires `(a >= b -> r = a - b) && (a < b -> r = 0)`. Rival is an equivalent implementation (`if a > b { a.wrapping_sub(b) } else { 0 }`). Expected: `unbroken`.
