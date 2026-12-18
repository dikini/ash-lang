# TASK-0119: Stage-1 algebraic indices and complete machine numerics

- ID: `TASK-0119`
- Status: active
- Related: [AD-0006](../decisions/AD-0006-front-end-semantic-boundaries.md),
  [AD-0007](../decisions/AD-0007-typed-core-dialects.md),
  [AD-0008](../decisions/AD-0008-explicit-evaluator-machine.md),
  [TASK-0114](TASK-0114-stage-1-manifests-check-and-foreign-foundations.md)

> This task organizes work. It does not define Ash semantics.

## Dependencies

Depends on [TASK-0114](TASK-0114-stage-1-manifests-check-and-foreign-foundations.md).
Follow the normative [algebraic indices rules](../../spec/static-semantics.md#algebraic-indices)
and [machine scalar rules](../../spec/static-semantics.md#machine-scalars).

## Work

1. Implement full algebraic index checking in `stage1/src/types/`: ordered
   traces and dimensions, canonical index normalization, and bounded inference
   and equation solving.
2. Complete the canonical machine scalar suite across `stage1/src/{resolve,types,eval,emit}/`:
   full signed and unsigned widths (`I8`, `I16`, `I32`, `I64`, `ISize`, `U8`,
   `U16`, `U32`, `U64`, `USize`), `F32` and `F64`, contextual floating-point
   literals, checked overflow/division effects, and Linux x86-64 per-operation
   floating-point status.
3. Add pure `law`/`prove` checks for canonical index normalization and
   differential parity tests against Stage-0.

## Progress

- Planned as part of the post-bootstrap Stage-0 parity chain (`TASK-0118`–`TASK-0121`).

## Verification

- Differential parity against Stage-0 on algebraic-index, machine-scalar,
  contextual float literal, and float-status fixtures (evaluator and native
  builds).
- Existing Stage-1 pure suite, differential corpora, and bootstrap check remain
  green.

## Discoveries

- None yet.

## Deviations

- None.
