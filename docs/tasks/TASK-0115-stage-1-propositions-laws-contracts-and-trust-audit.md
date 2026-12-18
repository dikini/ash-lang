# TASK-0115: Stage-1 propositions, laws, contracts, and strict assumption audit

- ID: `TASK-0115`
- Status: done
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

- Completed surface projection, resolution, static well-formedness/typechecking,
  bounded finite prover, callable contract verification, and strict
  `--deny-assumed` transitive trust auditing in Stage-1:
  - Surface AST & projection (`stage1/src/surface/{ast,project,project_expr}.ash`):
    added `PropCmpOp` (`CmpEq | CmpLt | CmpLe`) and `PropCompare`, `is_assumed` on
    `DeclLawProof`, and `ensures_assumed` on `Contract`.
  - Resolution (`stage1/src/resolve/{ids,env,resolve_type,resolved,resolve}.ash`):
    resolved `DeclLaw`, `DeclLawProof`, callable `Contract` (`requires` with `arg`,
    `ensures` with `arg`/`result`), `BlockAssume`, `impl` `assumes`
    (`List<ResolvedLawInstance>`), and `Proposition` forms (`PropCompare`,
    `PropForall`, `PropMatch`, `PropLaw`, connectives), plus `LawExport` imports.
  - Static prover & contract checking (`stage1/src/types/{contract,elaborate,module_check}.ash`):
    implemented `PropTruth` (with three compile-time `law`/`prove` obligations),
    uniform-recursion logical sort admission, finite domain enumeration, bounded
    pure Core/`ResolvedExpr` evaluation, proposition/law-instance well-formedness
    checking (`check_prop_wf`, `check_law_instance_wf`, `check_block_assume`),
    `law`/`prove` discharging, `requires`/`ensures` checking, exhaustive call-site
    precondition checking across all `CoreExpr` forms, and `main ()` precondition
    checking.
  - Transitive strict trust audit (`stage1/src/core/validate.ash`,
    `stage1/src/module/{loader,entry}.ash`): enforced `--deny-assumed` across
    linked Core fragments, emitting `"contract.assumed"` (`source`, exit 1) for
    local and private transitive `unsafe assume` declarations, `ensures ... by
    unsafe assume`, `impl` assumptions, and block assumptions.
  - Independent review returned `APPROVED` after addressing all 5 review findings
    (sound `PropTruth` equality on unbound binders/non-values, uniform-recursion
    sort admission without a depth-4 shortcut, static proposition/law/block-assume
    well-formedness checking, exhaustive `CoreExpr` call-site + `main ()`
    checking, and `impl`-site `unsafe assume` resolution and tracking).

## Verification

- `ash check --manifest stage1/Ash.toml --deny-assumed`: PASS.
- `stage1/scripts/build.sh` (`command-fkfveerm.jsonl`): PASS (`stage1/build/ash1`).
- `python3 stage1/scripts/test_check.py` (`check-k7y048rp.jsonl`): 42/42 PASS,
  including `stage1-manifest --deny-assumed` (`ash1 check --manifest stage1/Ash.toml
  --deny-assumed`), `law-proved`, `law-open`, `law-assumed-allowed`,
  `law-assumed-denied`, `contract-ok`, `contract-postcondition`,
  `contract-precondition`, `contract-ensures-assumed-denied`,
  `contract-unbound-not-eq`, `contract-hetero-eq`, `contract-deep-box-string`,
  `contract-main-precondition`, `contract-letrec-precondition`,
  `impl-assumed-denied`, `block-assume-ill-typed`, and
  `transitive-private-assume-denied`.
- Pure fixtures: 62/62 existing fixtures PASS (`fixtures-knh6y6gt.jsonl`) +
  `ash test --manifest stage1/Ash.toml stage1/tests/types_contracts.ash stage1/tests/types_contracts_soundness.ash`
  (2/2 PASS; 64/64 total pure fixtures green).
- `python3 stage1/scripts/test_run_parity.py` (`run-parity-zd5rgax2.jsonl`): 81/81 PASS.
- `python3 stage1/scripts/test_effects.py` (`effects-26pc9utw.jsonl`): 26/26 PASS.
- `ash-diff` corpora: 767/767 lex, 767/767 parse, 767/767 parse `--tree`,
  23/23 run, 157/157 syntax run.
- `python3 tools/ash_indent.py --check` and `git diff --check`: PASS.

## Discoveries

- Stage-0's surface projection in `stage1/src/surface/project_expr.ash` previously
  dropped the RHS of proposition comparisons (`=`, `<`, `<=`); adding `PropCompare`
  restored full comparison fidelity for self-checking Stage-1's own `law`/`prove`
  obligations.
- Splitting the 15 pure contract/soundness cases across `types_contracts.ash` (8
  cases) and `types_contracts_soundness.ash` (7 cases) keeps each fixture well
  within `ash test`'s default runtime work budget.

## Deviations

- Cross-module `ContractSig` / `LawDef` export in `CheckedModuleExport`,
  polymorphic `prove` type-argument substitution in `eval_law_instance`, and
  `using` premise resolution remain follow-up work beyond Stage-1 self-check.
