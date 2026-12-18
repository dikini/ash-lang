# TASK-0116: Stage-1 standalone native codegen backend (`stage1/src/emit/`)

- ID: `TASK-0116`
- Status: active
- Related: [AD-0007](../decisions/AD-0007-typed-core-dialects.md),
  [AD-0018](../decisions/AD-0018-standalone-llvm-builds.md),
  [AD-0024](../decisions/AD-0024-stage-1-workspace-layout-and-scaffolding.md),
  [TASK-0115](TASK-0115-stage-1-propositions-laws-contracts-and-trust-audit.md)

> This task organizes work. It does not define Ash semantics.

## Dependencies

Depends on [TASK-0114](TASK-0114-stage-1-manifests-check-and-foreign-foundations.md)
and [TASK-0115](TASK-0115-stage-1-propositions-laws-contracts-and-trust-audit.md).
Follow [AD-0018](../decisions/AD-0018-standalone-llvm-builds.md) and
[AD-0024](../decisions/AD-0024-stage-1-workspace-layout-and-scaffolding.md)
(keep `stage1/src/emit/` pure; invoke `clang`/`opt`/`ar` only through
`@std.sys.process`).

## Work

1. Create `stage1/src/emit/` with a pure Core-to-LLVM-IR (or C/LLVM) lowering
   pipeline and minimal standalone runtime support covering:
   - Ordinary managed values, constructors, tuples, recursive closures,
     `Int`, `Bool`, `Unit`, `Bytes`, `String`, and machine scalars (`I32`,
     `U32`, `USize`, `ISize`, `Address`).
   - Polymorphic and scoped lexical interface evidence, and interface-backed
     effect handlers lowered to Core.
   - `foreign library` symbol calls (C-scalar, `Address`, readonly `Bytes`,
     and `Bytes` slice results) with external static/shared native library
     linkage (`--native-lib`).
2. Add the `build` subcommand to `stage1/src/cli.ash`
   (`ash1 build [--manifest PATH] [--backend standalone] [--deny-assumed] [--native-lib ...] [-o OUT] [FILE]`)
   invoking the host LLVM/C toolchain via `@std.sys.process`.
3. Provide native `argv` and process exit-code handling in Stage-1's standalone
   runtime so executables built by Stage-1 do not require the Stage-0
   `ASH1_ARGC` wrapper or `stage1_host.c` exit shim.

## Progress

- Planned as the third step of the Stage-1 bootstrap chain (`TASK-0114`–`TASK-0117`).

## Verification

- Pure unit and property tests in `stage1/tests/` verifying IR emission
  determinism and Core lowering invariants.
- Native executables produced by `ash1 build` match Stage-0 outputs and exit
  codes across the 23-case curated run corpus (`tests/stage1-diff/manifest.json`),
  the 26-case effects suite (`stage1/scripts/test_effects.py`), and `@cabi.posix_sys`
  foreign-call probes.
- Resource accounting recorded via `stage1/scripts/resource_accounting.py`.

## Discoveries

- None yet.

## Deviations

- None.
