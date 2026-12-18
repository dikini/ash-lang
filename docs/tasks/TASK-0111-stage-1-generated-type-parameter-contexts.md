# TASK-0111: Stage-1 generated type-parameter contexts

- ID: `TASK-0111`
- Status: done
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

- Completed TASK-0111: added canonical `T.metaname_spelling` in `token.ash`
  covering identifier, uppercase-identifier, and reserved-word declaration
  matcher metanames; updated `project_syntax_capture` in `project.ash` to
  extract metaname and capture category positionally; updated `template.ash`
  and `expand.ash` to strip leading `LineEnd` tokens in generated declaration
  bodies, resolve metanames via `T.metaname_spelling` in `substitute_dollar`
  and `mentions_capture`, and preserve identifier casing via `identifier_kind`.
- Independent review approved all changes with zero blocking findings.
- Final verification on the retained candidate:
  - `ash check --manifest stage1/Ash.toml --deny-assumed`: pass (exit 0).
  - Native build via `python3 stage1/scripts/resource_accounting.py
    stage1/scripts/build.sh`: pass (`command-bzzfpuyf.jsonl`).
  - Affected pure fixtures (`parser_syntax.ash`, `surface_projection.ash`,
    `module_expand.ash`, `resolve_scopes.ash`): 4/4 pass.
  - Focused syntax parity (`stage1/scripts/test_run_parity.py --group syntax`):
    all pass (`run-parity-b_2icisj.jsonl`).
  - Full 157-case syntax replay (`ash-diff compare run`): **145/157 exact
    matches** (`command-8n0u0zd3.jsonl`), closing all 6 positive
    `type-parameter-contexts` cases and the `noncapture` rejection; 12
    mismatches remain for TASK-0112–0113.
  - Final milestone-wide verification remains pending until TASK-0113.
