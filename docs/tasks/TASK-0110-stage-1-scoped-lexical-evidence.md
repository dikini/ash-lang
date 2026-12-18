# TASK-0110: Stage-1 scoped lexical evidence

- ID: `TASK-0110`
- Status: done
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
- Baseline on planning commit `37a5b0b4` (product inputs from `3aad5ff8`),
  Stage-0 0.1.4, remains 125/157 exact matches. The strict comparison log
  is `/tmp/ash-syntax-parity/baseline.log`.
- The first connected source slice replaces dummy lexical implementations with
  `LexicalSource` and distinct resolved lexical method groups. Wanted
  references retain a fresh synthetic binder token, their ordered requirements,
  and the occurrence's lexical sources. Determination improvement and recursive
  evidence selection use the saved scope. Selected local method variables and
  constrained-call arguments lower through the ordinary evaluator; the local
  method let preserves its identity and validates the checked body in the
  preceding Core environment. The ordinary and CPS block paths share checking.
- First slice strict command `ash check --manifest stage1/Ash.toml --deny-assumed`
  passed. The native build via `python3 stage1/scripts/resource_accounting.py
  stage1/scripts/build.sh` passed (resource log
  `stage1/build/verification-resources/command-9l4h7cwa.jsonl`). Direct runs
  of the 13 assigned template cases returned `42 : Int` for all 11 positive
  cases and `evidence.extra-method` for both negatives, with an additional
  unsatisfied-constraint diagnostic on each negative. Direct temporary probes
  `/tmp/ash0110-cases` observed `42 : Int` for captured ordinary values,
  disjoint evidence blocks, constrained references, and a closure retaining
  a nominal argument. The negative outward escape was erroneously admitted,
  and polymorphic evidence forwarding failed Core validation.
- Follow-up source changes record outward nominal-boundary types and preceding
  bindings for audit after selection, suppress secondary selection when typing
  has already failed, and compare ordered renamed polymorphic evidence binders
  at the Core forwarding boundary. The fresh strict check passed with exit 0,
  log `/tmp/ash0110-check2.log`. The earlier native build predates these fixes;
  its results establish only the first slice. Focused source tests in
  `stage1/tests/types_constraints.ash` now cover captured/disjoint selected
  methods, constrained references, poly forwarding, and identity-free closure;
  they await execution. The changed Ash indentation and `git diff --check`
  passed.
- Completed TASK-0110: added lexical interface application arity
  (`interface.argument-count`) and positional kind (`kind.argument`) checks in
  `resolve_type.ash`, exhaustive structural local-key coverage (`TyTrace`),
  delta-based diagnostic gating in `elaborate_lexical_evidence`, pure ambient
  effect-row reset for lexical method bodies, and current-implementation
  exclusion in `solve.ash`.
- Independent review approved after fixing `t10` in `types_constraints.ash` and
  resetting the ambient effect row in `check_lexical_bodies`.
- Final verification on the retained candidate:
  - `ash check --manifest stage1/Ash.toml --deny-assumed`: pass (exit 0).
  - `ash run --manifest stage1/Ash.toml stage1/tests/types_constraints.ash`:
    `true : Bool` (14 positive/negative checks including independent Core
    validation and evaluation); affected 8 pure fixtures passed.
  - Native build via `python3 stage1/scripts/resource_accounting.py
    stage1/scripts/build.sh`: pass (`command-log33xsh.jsonl`).
  - Focused native parity (`stage1/scripts/test_run_parity.py --group evidence`):
    14/14 pass (`run-parity-my4o5kxp.jsonl`), covering ordinary/effectful blocks,
    captures, disjoint scopes, determination, closure retention, escape, arity,
    kind, duplicate, and missing-method checks.
  - Effects suite (`stage1/scripts/test_effects.py`): 26/26 pass
    (`effects-qt5tu983.jsonl`).
  - Full 157-case syntax replay (`ash-diff compare run`): **138/157 exact
    matches** (`command-q30zp76w.jsonl`), closing all 11 positive
    `template-method` / `template-private-evidence` cases and both invalid
    lexical-method cases; 19 mismatches remain for TASK-0111–0113.
  - Milestone-wide verification remains pending until TASK-0113.
