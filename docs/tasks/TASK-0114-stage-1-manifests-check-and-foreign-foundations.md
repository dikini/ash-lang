# TASK-0114: Stage-1 manifests, `check` subcommand, and foreign/scalar foundations

- ID: `TASK-0114`
- Status: active
- Related: [AD-0006](../decisions/AD-0006-front-end-semantic-boundaries.md),
  [AD-0023](../decisions/AD-0023-stage-0-baseline-and-cli-services.md),
  [AD-0024](../decisions/AD-0024-stage-1-workspace-layout-and-scaffolding.md),
  [TASK-0113](TASK-0113-stage-1-transformer-failure-and-quotation-parity.md)

> This task organizes work. It does not define Ash semantics.

## Dependencies

Start from `0f540f4d` (157/157 syntax parity, Stage-0 `0.1.5`). Follow the
normative [source foreign declaration rules](../../spec/static-semantics.md#source-foreign-declarations),
[machine scalar rules](../../spec/static-semantics.md#machine-scalars), and
[AD-0023](../decisions/AD-0023-stage-0-baseline-and-cli-services.md) manifest
contract.

`stage1/Ash.toml` binds `@stage1`, `@std` (`@toolchain`), and `@cabi`
(`../libraries/cabi/linux-x64`). `libraries/cabi/linux-x64/posix_sys.ash` and
`stage1/src/main.ash` require `foreign library` declarations,
`@builtin.foreign.Address`, and `@builtin.machine.USize` alongside `I32`.

## Work

1. Implement minimal `Ash.toml` manifest parsing in `stage1/src/module/`
   (`package`, `[roots]` with `@toolchain` `@std` resolution, `[build]`, and
   `[test].entries`) matching Stage-0's manifest contract.
2. Add the `check` subcommand to `stage1/src/cli.ash`
   (`ash1 check [--manifest PATH] [--root NAME=PATH] [--deny-assumed] [FILE]`)
   with JSON and human diagnostic output matching Stage-0 exit classes.
3. Add `@builtin.foreign` (`Address`) and `foreign library` declaration
   resolution, typechecking, and Core representation (passive pointer/void,
   C-scalar, and synchronous readonly `Bytes` / `Bytes` slice result slots) in
   `stage1/src/{resolve,types,core}/`.
4. Add `@builtin.machine.USize` (and `ISize` plus the remaining canonical
   integer scalar type definitions and conversions used by `@cabi`) to
   `stage1/src/{resolve,types,eval}/`.

## Progress

- Planned as the first step of the Stage-1 bootstrap chain (`TASK-0114`–`TASK-0117`).

## Verification

- Pure tests in `stage1/tests/` covering `Ash.toml` parsing, `foreign library`
  positive and negative slot checks, and `USize`/`Address` checking.
- Differential checks comparing `ash1 check` against `ash check` on manifest
  and foreign-declaration fixtures, including parsing and resolving
  `libraries/cabi/linux-x64/posix_sys.ash` and `stage1/src/main.ash`.
- `ash check --manifest stage1/Ash.toml --deny-assumed`, `stage1/scripts/test.py`,
  `stage1/scripts/build.sh`, and existing `ash-diff` parity suites remain green.

## Discoveries

- None yet.

## Deviations

- None.
