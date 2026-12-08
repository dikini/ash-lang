# TASK-0096: Stage-1 environment preparation and Stage-0 CLI services

- ID: `TASK-0096`
- Status: completed
- Related: [AD-0023](../decisions/AD-0023-stage-0-baseline-and-cli-services.md),
  [AD-0018](../decisions/AD-0018-standalone-llvm-builds.md),
  [TASK-0086](TASK-0086-standard-library-boundaries-and-packaging.md),
  [TASK-0089](TASK-0089-design-package-and-library-tooling.md)

> This task organizes work. It does not define Ash semantics.

## Work

Prepare a fixed, reproducible Stage-0 `0.1.0` build and differential testing
environment for Stage-1 development:

1. Bump workspace crate versions to `0.1.0`, export build identity
   (`ASH_VERSION`, `ASH_GIT_COMMIT`, `ASH_TARGET`, `ASH_RUNTIME_FINGERPRINT`)
   from `build.rs`, and add `--version` / `-V` / `version` to `ash` and
   `ash-diff`.
2. Record oracle identity in `ash-diff compare` summaries and remove silent
   `PATH` fallback when resolving the sibling `ash` binary.
3. Add a zero-dependency `Ash.toml` manifest loader (`[package]`, `[roots]`,
   `[build]`, `[native]`, `[test]`).
4. Add Cargo-like CLI commands: `ash doctor`, `ash check`, `ash run`,
   `ash build --emit-object`, `ash link`, and `ash test` suite discovery while
   preserving all existing CLI contracts.
5. Add `cargo xtask install-stage0` to build and atomically install release
   `ash`, `ash-diff`, `libraries/std/`, and `toolchain.json` into
   `~/.local/share/ash/stage0/`, update `~/.local/bin/{ash,ash-diff}` symlinks,
   and run `ash doctor`.
6. Update MCP plugin configurations to point to the pinned release binary.
7. Run the workspace verification gate, `stage1_diff` self-diff tests, and
   `ash doctor` on the installed toolchain.

## Progress

- Recorded [AD-0023](../decisions/AD-0023-stage-0-baseline-and-cli-services.md).
- Bumped `Cargo.toml` and `xtask/Cargo.toml` to `0.1.0`; exported `ASH_VERSION`,
  `ASH_GIT_COMMIT`, and `ASH_TARGET` from `build.rs`; added `src/version.rs`
  and `--version` / `-V` / `version [--verbose]` to `ash` and `ash-diff`.
- Updated `ash-diff` to require `--ash-bin` or a sibling `ash` binary and to
  emit `oracle_version`, `oracle_commit`, and `oracle_fingerprint` in `compare`
  summaries.
- Added zero-dependency `Ash.toml` support (`src/manifest.rs`), host toolchain
  diagnostics (`src/doctor.rs`), `ash check`, `ash run`,
  `ash build --emit-object`, `ash link`, and Cargo-style `ash test` suite
  discovery.
- Added `cargo xtask install-stage0` (`xtask/src/stage0_install.rs`) and
  installed release `ash`, `ash-diff`, `libraries/std/`, and `toolchain.json`
  into `~/.local/share/ash/stage0/`, symlinking `~/.local/bin/{ash,ash-diff}`.
- Updated Antigravity, Codex, and user `~/.gemini/config/plugins/ash-mcp` MCP
  configs to launch `/home/dikini/.local/share/ash/stage0/bin/ash`.

## Verification

- `cargo fmt --all --check`: passed.
- `cargo clippy --workspace --all-targets --all-features --locked -- -D warnings`: passed.
- `RUSTDOCFLAGS="-D warnings" cargo doc --workspace --no-deps --locked`: passed.
- `cargo test --package xtask --locked`: 17 passed, 0 failed.
- `cargo test --test module_cli --test stage1_cli_services --locked`: 105 passed, 0 failed.
- `cargo test --test stage1_diff` and installed `ash-diff compare run`: all stages passed (`23/23` run cases).
- Installed `ash doctor`: `status: ready` across all 12 checks (`path:ash`, `ash-diff`, `stdlib`, `rustc`, `cargo`, `clang-21`, `opt-21`, `llvm-ar-21`, `llvm-nm-21`, `llvm-objcopy-21`, `readelf`, `ar`).
