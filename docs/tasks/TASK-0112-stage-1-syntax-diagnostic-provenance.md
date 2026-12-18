# TASK-0112: Stage-1 syntax diagnostic provenance

- ID: `TASK-0112`
- Status: pending
- Related: [AD-0005](../decisions/AD-0005-parser-architecture.md),
  [AD-0006](../decisions/AD-0006-front-end-semantic-boundaries.md),
  [TASK-0109](TASK-0109-stage-1-procedural-syntax.md),
  [TASK-0111](TASK-0111-stage-1-generated-type-parameter-contexts.md)

> This task organizes work. It does not define Ash semantics.

## Dependencies

Start from the retained TASK-0111 delivery. Follow the specification's
[names and hygiene](../../spec/syntax-expansion.md#names-and-hygiene)
and [output and diagnostics](../../spec/syntax-expansion.md#output-and-diagnostics)
rules, and the [differential comparison contract](../tools/differential-testing.md#normalization-rules).

## Work

1. Carry diagnostic source identity independently of lexical lookup context
   through expansion, projected names, resolution and checking. Preserve
   invocation and definition frames, combined origins and authored rejection
   messages where applicable.
2. Align the remaining structured reason, responsibility, primary span and
   diagnostic count differences in the syntax corpus with the responsible
   compiler boundary. Include capture, declaration parse, pattern binder,
   trailing-output and template annotation failures.
3. Verify the cross-module constructed-caller probe recorded in TASK-0109,
   where a caller name has a definition origin. Retain the origin and lookup
   contexts independently in ordinary error reporting.

## Verification

- Match the diagnostic-only cases still outstanding after TASK-0110 and
  TASK-0111. Cover source-written, captured, generated and cross-module
  diagnostic origins, and inspect human diagnostic frames.
- Run strict checking, native build, affected tests and the
  [157-case replay](../../tests/stage1-diff/syntax.json). Preserve previous
  matches and obtain independent review. The final checkpoint is TASK-0113.

## Progress

- The TASK-0109 replay reported twelve diagnostic-only differences. Three
  are at the preceding lexical-evidence and type-parameter boundaries.
  The remaining reason and span differences require diagnosis at their
  original producer and consumer boundaries.
