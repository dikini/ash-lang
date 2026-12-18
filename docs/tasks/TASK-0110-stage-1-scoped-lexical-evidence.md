# TASK-0110: Stage-1 scoped lexical evidence

- ID: `TASK-0110`
- Status: active
- Related: [AD-0006](../decisions/AD-0006-front-end-semantic-boundaries.md),
  [AD-0007](../decisions/AD-0007-typed-core-dialects.md),
  [TASK-0109](TASK-0109-stage-1-procedural-syntax.md)

> This task organizes work. It does not define Ash semantics.

## Dependencies

Start from `3aad5ff8`, using Stage-0 `0.1.4`. Follow the normative
[scoped exact evidence rules](../../spec/static-semantics.md#scoped-exact-evidence)
and [constraint selection rules](../../spec/static-semantics.md#constraint-satisfaction-and-checked-evidence).

The [157-case syntax manifest](../../tests/stage1-diff/syntax.json) retains the
TASK-0109 replay entries and observed Stage-0 exit classes. Its baseline is
125 exact matches, 12 diagnostic differences, 17 successful Stage-0 cases
rejected by Stage-1, and three differing failure classifications. The four
syntax tasks advance this one corpus in order. The final task owns the complete
Stage-1 and Rust verification checkpoint.

## Work

1. Replace the placeholder lexical implementation in ordinary and effectful
   block elaboration. Check exact local keys, method coverage and method bodies
   in the preceding scope. Admit a distinct lexical evidence source only after
   its methods check.
2. Preserve each pending occurrence's lexical evidence scope through inference
   and selection. Implement the specified precedence, duplicate and determined
   key rules, including closure capture and nominal-boundary escape checks.
3. Lower selected lexical methods to ordinary local functions, with typed
   captures and binder identities preserved through linking, independent Core
   validation and evaluation. Use the existing concrete evidence machinery
   where its invariants permit.
4. Verify definition-context method selection in imported template and
   procedural output. Use the ordinary `with` implementation for generated
   and written code.

## Verification

- Match the eleven successful `template-method` and
  `template-private-evidence` cases and the two invalid lexical method cases.
- Cover source-written local keys, multiple scopes, method completeness,
  determination, preceding captures, no self or sibling selection, escape,
  and ordinary and effectful execution with positive and negative checks.
- Demonstrate selected evidence in independently validated executable Core.
- Run strict checking, the native build, affected pure and focused regressions,
  and the full 157-case comparison. Record remaining differences and preserve
  existing matches. Keep final milestone-wide verification pending until
  TASK-0113 and obtain independent review of this delivery.

## Progress

- TASK-0109's replay isolated eleven valid-program failures and two method
  rejection differences at this boundary. Stage-1 resolves the lexical
  declaration but elaboration installs an empty implementation with a dummy
  identity in both block paths. The implementation and consumer must be
  delivered together.
