# AD-0023: Stage-0 Baseline, Toolchain Installation, and Native CLI Services

- ID: `AD-0023`
- Status: accepted
- Related: [AD-0001](AD-0001-implementation-environment.md),
  [AD-0018](AD-0018-standalone-llvm-builds.md),
  [AD-0021](AD-0021-revision-bound-compiler-services.md),
  [AD-0022](AD-0022-on-demand-property-testing.md),
  [TASK-0086](../tasks/TASK-0086-standard-library-boundaries-and-packaging.md),
  [TASK-0089](../tasks/TASK-0089-design-package-and-library-tooling.md),
  [TASK-0096](../tasks/TASK-0096-stage-1-environment-and-cli-services.md)

## Decision

Freeze the Rust Stage-0 compiler and differential oracle at semantic version `0.1.0`
(tagged `stage-0-v0.1.0`) for Stage-1 development. Subsequent Stage-0 changes are
restricted to bug fixes and increment the patch version (`0.1.x`).

### 1. Pinned release toolchain prefix

Install the release-built Stage-0 toolchain into a dedicated prefix
(`~/.local/share/ash/stage0/` by default):

```text
~/.local/share/ash/stage0/
  bin/ash
  bin/ash-diff
  lib/ash/std/
  toolchain.json
```

Expose `ash` and `ash-diff` on `PATH` by symlinking `~/.local/bin/ash` and
`~/.local/bin/ash-diff` to the prefix `bin/` entries, replacing any shadowed
launcher. Point MCP plugin configurations (`plugins/antigravity/ash-mcp`,
`plugins/codex/ash-mcp`, and the installed user config) to the pinned release
binary instead of `target/debug/ash`.

`cargo xtask install-stage0` builds release `ash` and `ash-diff` with `--locked`,
stages the binaries and `libraries/std/` atomically into the prefix, writes
`toolchain.json` with version, git commit, and `ASH_RUNTIME_FINGERPRINT`, updates
symlinks, and runs `<prefix>/bin/ash doctor` to verify the installation.

### 2. Versioning and differential oracle identity

- `Cargo.toml`, `xtask/Cargo.toml`, and MCP plugin manifests share version `0.1.0`.
- `build.rs` exports `ASH_VERSION`, `ASH_GIT_COMMIT`, and `ASH_TARGET` alongside
  `ASH_RUNTIME_FINGERPRINT`.
- `ash` and `ash-diff` support `--version`, `-V`, and `version [--verbose]`,
  reporting version, git commit, profile, target, and `ASH_RUNTIME_FINGERPRINT`.
- `ash-diff` resolves `ash` from `--ash-bin` or the sibling `ash` next to
  `current_exe` and fails explicitly if neither exists rather than falling back to
  an unverified `PATH` lookup. `ash-diff compare` prints the oracle version,
  commit, and fingerprint in its summary output.

### 3. Host tool verification (`ash doctor`)

`ash doctor [--json]` checks the active `ash` binary identity, `PATH` shadowing,
sibling `ash-diff` version agreement, installed `@std` root availability, and the
required host tools (`rustc`, `cargo`, `clang-21`, `opt-21`, `llvm-ar-21`,
`llvm-nm-21`, `llvm-objcopy-21`, `readelf`, `ar`). It exits `0` only when all
required checks pass.

### 4. Cargo-like native CLI services and minimal `Ash.toml`

Extend `ash` with Cargo-style commands while keeping all existing invocations
backward compatible:

- `ash version [--verbose]` / `ash --version` / `ash -V`
- `ash doctor [--json]`
- `ash check [options] [<entry>]` — typechecks and compiles without executing.
- `ash run [options] [<entry>]` — explicit alias for program execution.
- `ash build [options] [<entry>]` — compiles and links executables (and supports
  `--emit-object` on the standalone backend to emit a localized relocatable ELF
  object ready for `ash link`).
- `ash link --output FILE [options] <input>...` — links compiled `.o`, `.a`, and
  `.so` inputs through the pinned `clang-21` toolchain.
- `ash test [options] [<entry-or-dir>...]` — preserves `--spec-input FILE <entry>`
  and adds suite discovery and execution over `.ash` entries and spec manifests.

Support a minimal, zero-dependency `Ash.toml` manifest (`[package]`, `[roots]`,
`[build]`, `[native]`, `[test]`) discovered from `--manifest PATH` or the nearest
ancestor directory. Relative paths resolve from the manifest directory. Explicit
CLI flags override or extend manifest values. Lockfiles, workspace UUIDs, and
third-party registries remain deferred to [TASK-0086](../tasks/TASK-0086-standard-library-boundaries-and-packaging.md)
and [TASK-0089](../tasks/TASK-0089-design-package-and-library-tooling.md).

## Context

Stage-1 compiler development needs a fixed, reproducible Stage-0 build and
differential testing environment. Previously, `which ash` resolved to an older
unrelated wrapper, `target/release/ash` was stale, MCP configs pointed at
`target/debug/ash`, `Cargo.toml` carried `0.0.0`, neither `ash` nor `ash-diff`
reported version or fingerprint identity, and there was no unified `check`,
`link`, `doctor`, or project-manifest workflow.

## Consequences

- CLI, MCP, and `ash-diff` run against the same release-built Stage-0 binary.
- Differential test runs record the exact oracle version, commit, and runtime
  fingerprint, and cannot silently invoke a shadowed `ash`.
- Stage-1 projects can use `Ash.toml` with `ash check`, `ash run`, `ash build`,
  `ash link`, and `ash test` without adding third-party Rust dependencies.
- Stage-0 stays frozen except for bug fixes; updating the pinned toolchain is one
  repeatable `cargo xtask install-stage0` command.
