# TASK-0113: Stage-1 transformer failure and quotation parity

- ID: `TASK-0113`
- Status: pending
- Related: [AD-0006](../decisions/AD-0006-front-end-semantic-boundaries.md),
  [AD-0007](../decisions/AD-0007-typed-core-dialects.md),
  [AD-0023](../decisions/AD-0023-stage-0-baseline-and-cli-services.md),
  [TASK-0109](TASK-0109-stage-1-procedural-syntax.md),
  [TASK-0112](TASK-0112-stage-1-syntax-diagnostic-provenance.md)

> This task organizes work. It does not define Ash semantics.

## Dependencies

Start from the retained TASK-0112 delivery. Follow the
[quotation rules](../../spec/syntax-expansion.md#quotation-and-template-escapes),
[names and hygiene](../../spec/syntax-expansion.md#names-and-hygiene) and
[transformer execution rules](../../spec/syntax-expansion.md#transformer-execution).
Stage-0 corrections follow the accepted patch-release policy in AD-0023.

## Work

1. Diagnose generated recursive binder and transfer-budget failure ownership
   in `entry_recursive_bad_binder`, `entry_transfer_failure` and
   `s3-transfer/entry_overflow`. Preserve the distinction between rejected
   generated syntax and compiler execution/resource failure.
2. Repair helper-owned quotation metadata and checked dependency closure
   admission for the transitive public-helper/private-definition probe recorded
   in TASK-0109. Preserve definition-context access without exposing private
   declarations in the caller's namespace.
3. Correct either compiler where its behavior diverges from the specification.
   If Stage-0 changes, bump its patch version, reinstall and pin the corrected
   oracle. Update expected exit classes only with demonstrated specification
   evidence.
4. Close remaining differences in the same fixed 157 entries, and record
   completed verification on the retained candidate.

## Verification

- Match all 157 entries in the [syntax replay](../../tests/stage1-diff/syntax.json)
  exactly under the strict normalized comparator. Keep the helper-owned
  quotation probe and invalid access counterpart as focused regressions.
- Run all 767 lexer, parser and tree comparisons and all 23 curated run cases.
  Require strict Ash checking, the native build, the complete capped fixture
  suite, the focused run and effect checks, and Ash indentation and documentation
  checks. Collect resource logs through the existing Stage-1 tooling.
- Require a fresh complete `cargo xtask verify` gate and independent review of
  the frozen candidate before final retention. Preserve preceding checkpoint
  evidence and update the task index and trajectory.

## Progress

- TASK-0109 recorded three divergent failure classifications and a separate
  helper-owned quotation probe in which both compilers reject with different
  internal or source reasons. Derive the obligations from the specification
  before choosing corrections.
