# TASK-0111: Stage-1 generated type-parameter contexts

- ID: `TASK-0111`
- Status: pending
- Related: [AD-0005](../decisions/AD-0005-parser-architecture.md),
  [AD-0006](../decisions/AD-0006-front-end-semantic-boundaries.md),
  [TASK-0109](TASK-0109-stage-1-procedural-syntax.md),
  [TASK-0110](TASK-0110-stage-1-scoped-lexical-evidence.md)

> This task organizes work. It does not define Ash semantics.

## Dependencies

Start from the retained TASK-0110 delivery. Follow the [syntax expansion rules](../../spec/syntax-expansion.md#imported-declaration-syntax)
and [name hygiene rules](../../spec/syntax-expansion.md#names-and-hygiene).

## Work

1. Admit the declaration matcher metanames and template leading line ends
   specified for generated declarations. Retain ordinary identifier and
   expression-quotation grammar.
2. Preserve introduced and captured type-parameter identities, written order,
   kinds and scope through token expansion, projection, resolution, checking
   and Core. Include operational answers and effect-row tails.
3. Verify that same-spelled, unrelated contexts remain distinct and that
   generated declarations receive ordinary type checking.

## Verification

- Match the six successful `type-parameter-contexts` cases and the noncapture
  rejection. Exercise repeated/generated type parameters, higher kinds,
  implementation and interface parameters, data/newtypes, and operational
  signatures using the existing fixtures.
- Run strict checking, native build, affected pure and focused tests, and
  the [157-case replay](../../tests/stage1-diff/syntax.json). Retain previous
  matches and require independent review. The final checkpoint is TASK-0113.

## Progress

- TASK-0109 recorded six valid Stage-0 programs rejected during Stage-1
  declaration-template admission or output parsing, and one noncapture
  diagnostic mismatch. Follow the generated declaration through resolution
  after repairing the parser boundary.
