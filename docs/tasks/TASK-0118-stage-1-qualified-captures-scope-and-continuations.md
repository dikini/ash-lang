# TASK-0118: Stage-1 qualified captures, lexical Scope, usage, and continuation protocols

- ID: `TASK-0118`
- Status: active
- Related: [AD-0006](../decisions/AD-0006-front-end-semantic-boundaries.md),
  [AD-0007](../decisions/AD-0007-typed-core-dialects.md),
  [AD-0008](../decisions/AD-0008-explicit-evaluator-machine.md),
  [TASK-0117](TASK-0117-stage-1-self-hosting-bootstrap.md)

> This task organizes work. It does not define Ash semantics.

## Dependencies

Follows [TASK-0117](TASK-0117-stage-1-self-hosting-bootstrap.md) (may be
developed in parallel with post-bootstrap parity tasks). Governed by the
normative [specification](../../spec/README.md) rules for qualified captures,
fresh lexical `Scope`, linear/usage discipline, live authority, and explicit
continuation protocols.

## Work

1. Complete Stage-1 resolution, typechecking, and Core validation for qualified
   captures, fresh lexical `Scope` parameters and escape rules, linear/usage
   checking, and live authority constraints.
2. Implement explicit continuation-protocol checking, Core representation,
   evaluator execution (`stage1/src/eval/`), and standalone native lowering
   (`stage1/src/emit/`).
3. Add positive and negative parity cases covering scoped resource lifetimes,
   snapshot-after-close rejection, generic capture views, and retained
   one-shot continuation protocols.

## Progress

- Planned as part of the post-bootstrap Stage-0 parity chain (`TASK-0118`–`TASK-0121`).

## Verification

- Differential parity against Stage-0 on qualified-capture, `Scope`, usage,
  and continuation-control fixtures (both evaluator `run` and standalone
  `build` paths).
- Existing Stage-1 pure suite, differential corpora, and bootstrap check remain
  green.

## Discoveries

- None yet.

## Deviations

- None.
