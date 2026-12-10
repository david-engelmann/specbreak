# Theory: Existential Unforgeability Against Specifications

In signature schemes, existential unforgeability asks whether an adversary given the verification key can forge a signature on a message the signer never endorsed.

In `specbreak`:
- The specification is the verification key.
- The kernel-checked Lean proof is the signature.
- A break is a wrong Rust program that carries a valid proof and disagrees with the reference on a concrete witness input.
- The break cost is the dollar price to forge a break under a fixed normalization profile (`sb-2026-12-a`).
