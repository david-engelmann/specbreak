# Integrations and Judge Backends

## Judge Backends

| Backend | Where anneal runs | Works on macOS and aarch64 | Notes |
| --- | --- | --- | --- |
| `local` | Local `cargo-anneal verify` | No (exits `3` with named reason) | Linux `x86_64` glibc only |
| `docker` | Pinned `linux/amd64` container | Linux `x86_64` hosts and CI | Image `ghcr.io/david-engelmann/specbreak-judge:anneal-v0.2.0-alpha.17` |
| `command` | Any stdin/stdout command | Yes | Speaks `specbreak-judge/1` JSON |
| `replay` | Offline differential + digest check | Yes | Re-verifies committed bundles |

Apple Silicon (`arm64`) note: `qemu-x86_64` on macOS Docker Desktop returns `EINVAL` for `CLONE_NEWUSER` (`bwrap`) and `-1` for Landlock (`ABI -1 < 3`), so untainted `anneal-v0.2.0-alpha.17` verification runs on native Linux `x86_64` (including GitHub Actions `ubuntu-latest` and `ubuntu-24.04`), while macOS `arm64` runs `verify`, `replay`, `badge`, `schema`, `doctor`, `bench list`, and native differential search offline, or delegates via `--judge command`.

## Composite GitHub Action

Use `david-engelmann/specbreak@v0.1.1` (`action.yml`) in CI to run a round, upload the receipt bundle, and emit SVG + shields.io endpoint badges:

```yaml
- uses: david-engelmann/specbreak@v0.1.1
  with:
    manifest: specbreak.toml
    judge: docker
    profile: sb-2026-12-a
    out-dir: specbreak-out
```

See [examples/anneal-ci/workflow.yml](https://github.com/david-engelmann/specbreak/blob/main/examples/anneal-ci/workflow.yml) for a full two-step `anneal verify` followed by `specbreak` workflow.
