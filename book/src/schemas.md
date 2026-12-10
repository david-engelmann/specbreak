# Schemas and Receipts

`specbreak` publishes four canonical JSON schemas (inspectable offline via `specbreak schema <name>`):

- `specbreak-receipt/1` (`schemas/specbreak-receipt-v1.schema.json`): Self-contained round receipt including normalization profile, seat families, `anneal` Receipt Schema v3 evidence, search statement, badge payload, witness, and SHA-256 `receipt_id`.
- `specbreak-witness/1` (`schemas/specbreak-witness-v1.schema.json`): Concrete witness input vector plus `reference_output` and `rival_output`.
- `specbreak-judge/1` (`schemas/specbreak-judge-v1.schema.json`): Stdin/stdout JSON protocol spoken by the `command` and `docker` judge backends.
- `specbreak-profile/1` (`schemas/specbreak-profile-v1.schema.json`): Fixed normalization profile schema (`sb-2026-12-a` default).

An independent minimal Python emitter (`tests/independent_emitter.py`) round-trips all 9 canonical test vectors byte-for-byte.
