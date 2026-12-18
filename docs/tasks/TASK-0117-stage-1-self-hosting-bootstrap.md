# TASK-0117: Stage-1 self-hosting bootstrap

- ID: `TASK-0117`
- Status: active
- Related: [AD-0018](../decisions/AD-0018-standalone-llvm-builds.md),
  [AD-0023](../decisions/AD-0023-stage-0-baseline-and-cli-services.md),
  [AD-0024](../decisions/AD-0024-stage-1-workspace-layout-and-scaffolding.md),
  [TASK-0116](TASK-0116-stage-1-standalone-native-codegen-backend.md)

> This task organizes work. It does not define Ash semantics.

## Dependencies

Depends on [TASK-0114](TASK-0114-stage-1-manifests-check-and-foreign-foundations.md),
[TASK-0115](TASK-0115-stage-1-propositions-laws-contracts-and-trust-audit.md),
and [TASK-0116](TASK-0116-stage-1-standalone-native-codegen-backend.md).

## Work

1. Build Stage-1 with Stage-1 (`ash1 build --manifest stage1/Ash.toml --deny-assumed`)
   to produce a self-hosted Stage-2 compiler binary (`ash2`), fixing any
   checking, lowering, runtime, or memory/stack-depth gaps uncovered on
   Stage-1's own sources.
2. Build Stage-3 (`ash3`) from `stage1/Ash.toml` using `ash2`, and verify
   bootstrap convergence (identical emitted IR/objects or reproducible binary
   comparison between `ash2` and `ash3`).
3. Add a repeatable bootstrap verification script under `stage1/scripts/`
   (recording build times and peak RSS via `resource_accounting.py`) and
   document the self-hosting workflow in `docs/project/stage-1-guide.md`.
4. Retire the `ASH1_ARGC` launcher workaround for self-hosted `ash2`/`ash3`
   binaries while keeping Stage-0 compatibility for building `ash1`.

## Progress

- Planned as the fourth and final step of the Stage-1 bootstrap chain
  (`TASK-0114`–`TASK-0117`).

## Verification

- `ash1` builds `ash2` from `stage1/Ash.toml` under `--deny-assumed`.
- `ash2` builds `ash3` from `stage1/Ash.toml` under `--deny-assumed` with
  verified Stage-2/Stage-3 convergence.
- `ash2` passes the full differential and regression suites against Stage-0:
  `767/767` `lex`, `parse`, and `parse --tree`; `23/23` curated `run`;
  `157/157` `syntax.json`; `81/81` `test_run_parity.py`; `26/26` `test_effects.py`.
- Full workspace gate (`cargo xtask verify`) and independent review pass.

## Discoveries

- None yet.

## Deviations

- None.
