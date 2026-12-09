# TASK-0104: Stage-1 interface-backed effects, handlers, and fixed effectful callables

- ID: `TASK-0104`
- Status: completed
- Related: [AD-0004](../decisions/AD-0004-small-step-semantic-method.md),
  [AD-0006](../decisions/AD-0006-front-end-semantic-boundaries.md),
  [AD-0007](../decisions/AD-0007-typed-core-dialects.md),
  [AD-0008](../decisions/AD-0008-explicit-evaluator-machine.md),
  [AD-0023](../decisions/AD-0023-stage-0-baseline-and-cli-services.md),
  [AD-0024](../decisions/AD-0024-stage-1-workspace-layout-and-scaffolding.md),
  [TASK-0103](TASK-0103-stage-1-polymorphic-evidence-and-higher-kinded-types.md),
  [Stage-1 guide](../project/stage-1-guide.md),
  [Differential testing](../tools/differential-testing.md),
  [Static semantics](../../spec/static-semantics.md#local-interface-backed-requests-and-handlers),
  [Elaboration](../../spec/elaboration.md#interface-backed-requests-and-fixed-callables)

> This task organizes work. It does not define Ash semantics.

## Dependencies

- Pinned Stage-0 `0.1.3` toolchain installed and healthy (`ash doctor` reports
  `status: ready`).
- Completed `TASK-0103` (`e2597d84`), delivering `54/54` strict pure tests and
  `15/23` `ash-diff compare run`.

## Work

1. **Checkpoint A — Surface projection and name resolution for interface-backed effects, handlers, and fixed effectful contracts**:
   - Retain the `answering` type on `Contract` in `stage1/src/surface/ast.ash`
     and `project_contract` in `stage1/src/surface/project_expr.ash`.
   - Fix `ExprEffectHandler` and `project_effect_handler` to project exact
     `EffectInstance` selectors, `matching` predicates, the `continuation`
     flag, the parenthesized `runner` expression, and the handler `Block` body.
   - Preserve `ExprEffectRequest` and `ExprEffectHandler` through
     `stage1/src/expand/expand.ash`.
   - Resolve `DeclEffect` handler specs (`handler<H, A> uses I<...>`),
     `DeclGlobal` fixed effect contracts (`using (...) answering ...`),
     `ExprEffectRequest` (`perform E.op arg`), and `ExprEffectHandler`
     (`handle (...) using [continuation] (runner) { body }`) in
     `stage1/src/resolve/`.

2. **Checkpoint B — Typechecking and CPS/ordinary-Core lowering (`stage1/src/types/`)**:
   - Record and export `EffectInfo` (backing interface `I<...>`, `H`, `A`
     parameters) and `FixedCallableInfo` (ordered slot keys, handler types,
     answer type) in `stage1/src/types/env.ash` and `CheckedModuleExport`.
   - Implement CPS elaboration for interface-backed `perform`, fixed effectful
     callables (including recursive calls and local aliases such as
     `let find_route = R.search`), and `handle (...) using [continuation] (runner) { body }`
     in strict left-to-right order (`AD-0004`), lowering directly to ordinary
     Core lambdas, tuples, applications, and interface method calls per
     [Elaboration](../../spec/elaboration.md#interface-backed-requests-and-fixed-callables)
     (no runtime handler frames in `stage1/src/eval/`).
   - Support both resumable (`(H, Payload, Reply -> A) -> A`) and abortive
     (`(H, Payload) -> A`) backing methods.

3. **Checkpoint C — Laws, compile-time proofs, and tests**:
   - Add finite algebraic `law` + compile-time `pub prove` obligations (under
     `--deny-assumed`) for effect operation classification / handler dispatch
     helpers.
   - Add pure regression and property tests in `stage1/tests/` covering
     resumable/abortive `perform`, `handle (...) using (...)`, fixed effectful
     callables, local aliases, and left-to-right CPS sequencing.

4. **Checkpoint D — Verification and documentation**:
   - Run all verification gates (`ash doctor`, `ash_indent.py --check`,
     `ash check --manifest stage1/Ash.toml --deny-assumed`,
     `ash test --manifest stage1/Ash.toml --deny-assumed`,
     `python3 stage1/scripts/test.py`, `./stage1/scripts/build.sh`,
     `ash-diff compare lex`, `parse`, `parse --tree`, and `run`).
   - Verify `std-search/entry` and `std-tier4/entry` match Stage-0 (`17/23` on
     `ash-diff compare run`).
   - Update `docs/tasks/TASK-0104-stage-1-interface-backed-effects-and-handlers.md`,
     `docs/trajectory.md`, and `stage1/README.md`.

## Verification

- `ash doctor` reports `status: ready`.
- `python3 tools/ash_indent.py --check stage1/src/*.ash stage1/src/*/*.ash stage1/tests/*.ash` reports `0` files needing changes.
- `ash check --manifest stage1/Ash.toml --deny-assumed` exits `0`.
- `ash test --manifest stage1/Ash.toml --deny-assumed` and `python3 stage1/scripts/test.py` pass all entries.
- `./stage1/scripts/build.sh` builds `stage1/build/ash1` under `--deny-assumed`.
- `ash-diff compare lex`, `parse`, and `parse --tree` remain `767/767` with `0` divergences.
- `ash-diff compare run --manifest tests/stage1-diff/manifest.json --candidate stage1/scripts/ash1` improves from `15/23` to `17/23` (`std-search/entry` and `std-tier4/entry` match).

## Progress

- 2026-12-09: Task scoped and created.
- 2026-12-09: Preserved effect declarations, requests, predicate selectors and
  fixed clauses through surface projection and resolution. Module checking
  validates backing methods and exports the effect metadata used by importers.
- 2026-12-09: Lowered exact, shared and predicate-selected slots to ordinary
  Core. Fixed calls instantiate the source scheme, pass slots in clause order,
  and preserve direct effect requirements on the lowered entry. A
  continuation-taking runner forwards residual requests to enclosing slots.
- 2026-12-09: Added finite dispatch laws and regressions for resumable sequencing,
  abortive control flow, and calls through a local alias. The source-to-Core
  fixture gate exposed three pure fixtures close to its work limit. Their inputs
  were shortened while retaining the typing, provenance, and evaluator checks.
- 2026-12-09: Independent review found gaps in generic call-key discovery,
  nested predicate forwarding, and effect-instance arity checks. Call-key
  discovery now checks the ordinary argument and uses the available result
  type. Nested predicates use the runner's handler and answer types to
  determine what reaches an enclosing selection. The finite proofs cover
  the cardinality check used by predicate selection.
- 2026-12-09: A follow-up review reproduced missing positional kind checks,
  silent erasure of usage qualifiers, and fixed-call key discovery without
  ordinary binding types. Effect arguments now use the defining parameter
  kinds. Stage-1 rejects explicit restricted usage in fixed handler slot and
  answer types. Predicate discovery carries let and match binding types,
  including result types inferred by the CPS checker for expressions that
  contain requests. Exact selection checks the keys supplied through the
  installed binders during body checking.
- 2026-12-09: Independent re-review found no remaining issues in those repairs
  on the rebuilt candidate. The reviewer reproduced the original cases and
  verified that an invalid request payload still fails during body checking.

## Verification results

- Stage-0 `0.1.3` reported `status: ready`. Strict checking and the
  standalone build passed. The indentation check found zero files to change.
- `ash test --manifest stage1/Ash.toml --deny-assumed` passed all 56 entries.
  `python3 stage1/scripts/test.py` confirmed that all 56 returned `true`.
- `python3 stage1/scripts/test_effects.py` passed all 13 native regression
  cases for effect argument kinds, lexical call keys, exact selector use,
  and restricted fixed handler admission.
- Lex, parse and concrete-tree comparisons each matched 767 of 767 cases with
  zero divergences.
- The run comparison matched 17 of 23 cases, including `std-search/entry` and
  `std-tier4/entry`. Five divergences exercise procedural syntax expansion
  and one exercises the `U32` operations used by `std-tier3/entry`.
- Independent re-review confirmed that `fixed_handler_evidence.ash` and
  `generic_fixed_handler.ash` produce `42 : Int` in both stages. Replacing the
  outer selector in `handler_payload_remainder.ash` with
  `matching (IFailure.fail)` produces `(true, true)` in both stages. Both
  stages reject a zero-parameter effect applied to `Bool`. Stage-1 reports
  `kind.arity` and Stage-0 reports `effect.interface-contract`.
