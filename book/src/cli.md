# CLI and Exit Codes

Every command supports `--format json` (or `--json`) for machine consumption.

## Subcommands

- `specbreak run MANIFEST [--judge docker|command|replay|local] [--out DIR]`
- `specbreak verify PATH`
- `specbreak replay BUNDLE`
- `specbreak badge RECEIPT [--svg FILE] [--endpoint-json FILE]`
- `specbreak doctor`
- `specbreak schema receipt|witness|judge|profile`
- `specbreak bench list`

## Exit Codes

| Exit Code | Meaning |
| --- | --- |
| `0` | `unbroken` within the stated budget and search, or non-`run` subcommand succeeded |
| `1` | `broken`, `spec_rejected`, `breaker_rejected`, or failed `verify` / `replay` |
| `2` | Malformed input, policy/sandbox violation, or same-family round without `--allow-same-family` |
| `3` | Judge unavailable (for example `local` on macOS or `aarch64`), differential runner or sandbox failure (`mayflybox`), or `anneal` rejected the subset |
| `64` | CLI usage error |
| `66` | Missing input file or directory |
