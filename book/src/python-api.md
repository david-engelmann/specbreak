# Python API

Install `specbreak` on Linux (`manylinux_2_28` `x86_64` and `aarch64`), macOS (`universal2`), or from source (`abi3-py39`, Python >= 3.9). The package ships `py.typed` and `.pyi` stubs and is `mypy --strict` clean.

## Typed Results and Structural Matching

```python
import specbreak as sb

result = rnd.submit_rival(rival_rs=code, proof_lean=proof, cost_usd=3.12)
match result:
    case sb.Broken(witness=witness, break_cost=cost):
        print(f"broken at ${cost.usd:.2f}: {witness.input_vector}")
    case sb.Unbroken(budget=budget, search=search):
        print(f"unbroken to ${budget.usd:.0f} ({search.mode})")
    case sb.BreakerRejected(diagnostics=diag):
        print("rejected:", diag)
```

- Frozen dataclass-style result types: `SpecAccepted`, `SpecRejected`, `Broken`, `Unbroken`, `BreakerRejected`, `VerifyResult`, `BadgeArtifacts`.
- Exception hierarchy rooted at `SpecbreakError` (`UsageError`, `MissingInputError`, `MalformedInputError`, `PolicyRejectedError`, `SameFamilyError`, `JudgeUnavailableError`, `SubsetRejectedError`, `BrokenError`, `VerificationFailedError`).
- Built-in `specbreak.testing.ScriptedJudge` for deterministic unit tests without Docker or `anneal`.
