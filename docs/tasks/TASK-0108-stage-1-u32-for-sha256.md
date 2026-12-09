# TASK-0108: Stage-1 U32 support for SHA-256

- ID: `TASK-0108`
- Status: completed
- Related: [AD-0006](../decisions/AD-0006-front-end-semantic-boundaries.md),
  [AD-0007](../decisions/AD-0007-typed-core-dialects.md),
  [AD-0008](../decisions/AD-0008-explicit-evaluator-machine.md),
  [TASK-0102](TASK-0102-stage-1-machine-scalars-indices-and-methods.md),
  [Stage-1 run coverage](../trajectory.md#stage-1-run-coverage)

> This task organizes work. It does not define Ash semantics.

## Dependencies

Start from `b25357f4`. Use the Stage-0 `0.1.3` oracle and the
[machine scalar rules](../../spec/static-semantics.md#machine-scalars).
The [SHA-256 library](../../libraries/std/crypto/sha256.ash) exercises checked
`Int` conversion, widening, unsigned division, and remainder on ordinary
Ash code.

## Work

1. Publish `U32Conversion` and `U32Arithmetic`, their complete constructor
   families, and the four function signatures through resolution, typing, and
   independent Core validation. Preserve the existing `U32` identity.
2. Carry `U32` as a distinct evaluator scalar. Reuse the host's checked
   conversion and unsigned operations. Preserve out-of-range and zero-divisor
   outcomes and render scalar and constructor results canonically.
3. Replay [`std-tier3/entry`](../../tests/fixtures/std-tier3/entry.ash) through
   the native Stage-1 launcher with the same standard-library root as the
   oracle. If the existing run budget bounds the fixture, measure the work
   needed and qualify a finite budget for the launcher. Keep explicit
   evaluator budgets effective. Share the evaluator's recursive binding index
   across calls so the SHA-256 workload fits the native host's memory.

The slice covers the four operations used by SHA-256. Stage-0, the SHA-256
source, procedural syntax, and the rest of the machine scalar surface are
outside this task.

## Verification

- Check conversion at zero, `4294967295`, and the adjacent out-of-range values.
  Exercise both zero-divisor results, a high-bit unsigned observation, and
  seeded division and remainder identities for positive divisors.
- Require the complete Stage-1 `std-tier3/entry` run observation to match
  Stage-0, including the empty and `abc` SHA-256 vectors. Repeat the curated
  run comparison and retain the frontend comparison counts.
- Run strict Ash checking, the Stage-1 manifest and fixture suites, the
  native build, the focused parity and effect runners, and the Ash indentation
  check. Update the task index, trajectory, and Stage-1 workspace guide.

## Progress

- 2026-12-09. Stage-0 ran the existing Tier-3 fixture. Stage-1 resolved the
  `U32` type, but the operation and result constructor exports were missing.
- The Stage-1 resolver, checker, validator, and evaluator now share the U32
  identities. Source coverage uses the exported constructor families. A
  larger-budget native probe put the host under heavy swap pressure while
  rebuilding recursive closure bindings. The evaluator now indexes the
  group once and recreates only the closure requested by a lookup. It also
  avoids repeated ordering checks on the positive step countdown and avoids
  rebuilding decimal buffers for single-digit literals.
- An instrumented native run matched the complete Stage-0 observation for
  the Tier-3 fixture in 19,198,543 evaluator steps. The launcher now allows
  20,000,000 steps. The evaluator APIs still honor the budget supplied by
  their callers.
- The final native launcher matched the oracle's complete Tier-3 JSON.
  The fixture returned both expected SHA-256 digests with no diagnostics.
  Strict checking, the native build, 58 manifest tests, 58 fixture runs,
  41 focused regressions, and 26 effect checks passed.
- Lex, parse, and concrete-tree comparisons each matched 767 of 767
  cases. Run matched 18 of 23. The five remaining cases require procedural
  syntax execution. The final Tier-3 replay took 214 seconds on the local
  verification host.
