# TASK-0115: Stage-1 propositions, laws, contracts, and strict assumption audit

- ID: `TASK-0115`
- Status: active
- Related: [AD-0006](../decisions/AD-0006-front-end-semantic-boundaries.md),
  [AD-0007](../decisions/AD-0007-typed-core-dialects.md),
  [TASK-0114](TASK-0114-stage-1-manifests-check-and-foreign-foundations.md)

> This task organizes work. It does not define Ash semantics.

## Dependencies

Depends on [TASK-0114](TASK-0114-stage-1-manifests-check-and-foreign-foundations.md).
Follow the normative [propositions and laws rules](../../spec/static-semantics.md#propositions-and-laws)
and [callable contract rules](../../spec/static-semantics.md#callable-contracts).

Stage-1's own modules (including `stage1/src/eval/frame.ash` and
`stage1/src/eval/value.ash`) declare `law` and `prove` obligations and are
checked under `--deny-assumed`. Stage-1 must check and discharge these
obligations itself before it can self-check `stage1/Ash.toml`.

## Work

1. Implement resolution and typechecking for first-order propositions (`forall`,
   equality, logical connectives), `law` declarations (including laws bound to
   selected interface evidence), and `prove` declarations in
   `stage1/src/{resolve,types}/`.
2. Implement Stage-1's bounded finite static prover to discharge `prove`
   obligations over finite total `match`-defined functions, rejecting
   unprovable obligations with Stage-0-matching diagnostic reasons.
3. Implement callable contract (`requires` / `ensures`) checking for caller and
   normal-return obligations.
4. Implement transitive `unsafe assume` tracking and strict admission under
   `--deny-assumed` across module boundaries, rejecting local or private
   transitive assumptions when strict admission is enabled.

## Progress

- Planned as the second step of the Stage-1 bootstrap chain (`TASK-0114`–`TASK-0117`).

## Verification

- `ash1 check --manifest stage1/Ash.toml --deny-assumed` passes on the entire
  Stage-1 codebase itself, matching `ash check --manifest stage1/Ash.toml --deny-assumed`.
- Positive and negative pure tests and Stage-0 parity tests for `law`, `prove`
  (discharged vs refuted/unprovable), `requires`/`ensures`, and local/transitive
  `unsafe assume` under `--deny-assumed`.
- Existing Stage-1 pure suite (`stage1/scripts/test.py`) and differential
  corpora (`767/767` lex/parse/tree, `23/23` run, `157/157` syntax) remain green.

## Discoveries

- None yet.

## Deviations

- None.
