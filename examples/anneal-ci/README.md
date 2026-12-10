# anneal + specbreak Two-Step CI Flow

1. **Step 1 (`cargo anneal verify`)**: Proves that your reference Rust implementation satisfies your Lean specification under pinned `google/anneal` (`anneal-v0.2.0-alpha.17`) and writes `anneal-receipt.json`.
2. **Step 2 (`specbreak`)**: Attacks the same specification and crate with a rival Rust implementation carrying its own kernel-checked proof from a different model family.

If `anneal` passes and `specbreak` reports `broken`, the proof was valid, the spec was too weak, and the receipt gives you the concrete witness input and dollar break cost.

See [workflow.yml](workflow.yml) for a copy-ready GitHub Actions workflow.
