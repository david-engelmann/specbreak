# Theory: Existential Unforgeability Against Specifications

In signature schemes, existential unforgeability under chosen-message attack (EUF-CMA) asks whether an adversary given the verification key can forge a valid signature on a message the signer never intended to endorse.

`specbreak` plays the same game against formal specifications:

- **Verification key**: The formal specification (`Spec.lean`) plus the Rust function signature.
- **Signature**: A kernel-checked proof (`Proof.lean`) accepted by the pinned verifier (`google/anneal` `anneal-v0.2.0-alpha.17`).
- **Forgeable break**: A wrong Rust program (`rival.rs`) paired with a valid proof (`rival_proof.lean`) that the verification key accepts, witnessed by a concrete input `x` in the declared domain where `rival(x) != reference(x)` (or where one panics and the other returns).
- **Price of forgery**: The dollar spend of the breaker seat up to and including the first accepted break under a fixed normalization profile (`specbreak-receipt/1`), or the budget ceiling (`unbroken to $B`) when no break is found.

When a specification uniquely determines the intended behavior on every in-domain input, no wrong program can carry a valid proof of it, making forgery impossible within the verifier's trusted computing base. When a specification leaves gaps (for example `max(a, b) >= a && max(a, b) >= b`, which admits `const 255`), the cost of forging a break measures how exposed the specification is to adversarial or shortcut-taking code synthesis.
