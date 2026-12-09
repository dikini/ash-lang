# TASK-0107: Repair Stage-1 implementation visibility and trace diagnostics

- ID: `TASK-0107`
- Status: completed
- Related: [AD-0006](../decisions/AD-0006-front-end-semantic-boundaries.md),
  [AD-0024](../decisions/AD-0024-stage-1-workspace-layout-and-scaffolding.md),
  [TASK-0106](TASK-0106-stage-1-run-parity-repairs.md),
  [Differential testing](../tools/differential-testing.md)

> This task organizes work. It does not define Ash semantics.

## Dependencies

Use the Stage-1 tree with the TASK-0106 repairs and the pinned Stage-0 oracle
from that task. The [import rules](../../spec/name-resolution.md#imports-and-namespaces)
and [effective implementation environment](../../spec/static-semantics.md#implementations)
govern visibility. Stage-0 remains the reference for acceptance and rejection.
The Stage-1 human diagnostic intentionally differs for the trace case.

## Work

### 1. Admit only implementations selected by the current module

Reproduce the two-module case recorded in TASK-0106. The provider publishes
`Convert<Int, Bool>`. The consumer declares `main : Unit -> Bool` and calls
`convert (1)`. An import of `convert` alone currently returns `true : Bool`
in Stage-1. Add the positive control with `import conversion (convert, impl Convert)`.

The resolver already records the effective implementation facts for each
module in `ResolvedModule`. Use that inventory when
[`check_resolved_module`](../../stage1/src/types/module_check.ash) assembles
the type environment. Currently [`install_exports`](../../stage1/src/types/env.ash)
installs every checked public implementation from the supplied exports, and
the [loader](../../stage1/src/module/loader.ash) supplies previously checked
modules in graph order.

1. For each selected imported `ImplId`, install its checked defining
   `ImplInfo` with the current module's effective route metadata. Resolve
   re-exports to the same defining identity, deduplicate alternate routes,
   and preserve the head, prerequisite order and method binders. Install local
   implementations through the existing declaration path. Preserve the
   resolver's implicit prelude selection and its `no prelude` behavior.
2. Keep the checked metadata needed to interpret imported types, methods,
   determinants and callable schemes. This metadata and the linked dependency
   Core remain available even when a dependency's implementation is unavailable
   to the importing module's solver. Check that evidence solving and
   determinant improvement consume the same effective inventory.
3. Use the existing native regression runners for targeted name-only and
   qualified imports, explicit selection, private implementations, and a
   facade and diamond that re-export the same implementation. Include a
   dependency global that uses its own implementation internally and an
   unrelated earlier graph node whose implementation is unavailable to the
   caller. Rerun the determined-handler, prelude and polymorphic-evidence
   controls. Compare source rejection or exact successful observations with
   Stage-0. Record checker diagnostic differences observed in the focused
   cases without changing Stage-0.

### 2. Show the distinct trace types in Stage-1's human diagnostic

Reuse [`different-trace-identity`](../../stage1/scripts/test_run_parity.py).
`convert` expects `P<[Codes.R]>` and the local `source` has type `P<[R]>`.
Stage-0 reports `type.argument` and renders both types as `P<[R]>`.
Stage-1 reports `type.mismatch` on the exact `source` reference. Its checker
already records both types, but the loader drops those fields when converting
to the normalized diagnostic.

1. Carry the expected and found types and their source naming context through
   the loader's failure path to human rendering. Use the resolved event
   identities to distinguish colliding names. Prefer the visible source
   qualification where available and use a stable defining-module name
   otherwise. Keep the canonical value formatter's existing spellings for
   successful observations.
2. Expose human output through `ash1 run --message-format human FILE`.
   Keep the default `ash1 run FILE` JSON contract. Retain the current
   `type.mismatch` reason and exact `source` span. The human diagnostic
   should say that `source` has type `P<[R]>` and `convert` expects
   `P<[Codes.R]>`, and identify the two defining modules. Use the
   existing source span to locate the argument and retain its application
   context where needed to name the callee.
3. Check human output separately from differential wire comparison. Assert
   the argument span, the two distinct spellings and the explanation with
   the existing fixture. Add a renamed or re-exported route to the same event
   as an identity control, and check that ordinary type mismatches display
   their types without a trace-specific explanation. Keep the focused
   exception for the established reason and primary-span difference in the
   trace case. Update the tool guide when the human option ships.

## Verification

- Rebuild the native launcher with `./stage1/scripts/build.sh`. Run
  `ash check --manifest stage1/Ash.toml --deny-assumed`, the strict manifest
  tests, `python3 stage1/scripts/test.py`,
  `python3 stage1/scripts/test_effects.py`, and the focused
  `stage1/scripts/test_run_parity.py` runner against the pinned oracle.
- Replay the visibility and human-message cases through the built launcher.
  Run the existing lex, parse, concrete-tree and run comparisons without
  changing the Stage-0 oracle or weakening the shared comparator. Check
  Stage-1 indentation and changed documentation links. Verification is
  scoped to Ash and the native Stage-1 launcher.

## Progress

- 2026-12-09. Replayed the Stage-0 human diagnostic and Stage-1 JSON for the
  same-spelled, distinct trace events. Recorded the implementation visibility
  reproducer and the intended diagnostic difference. Both repairs are planned.
- 2026-12-09. Implemented the repairs in the Stage-1 working tree. The
  checker uses resolved implementation selections for evidence solving and
  determination. Checked dependency metadata and linked Core remain available
  independently of that selection. Method-only, qualified, and unselected
  graph routes now reject with `type.unsatisfied-constraint` in Stage-1 and
  `constraint.unsatisfied` in Stage-0. Explicit selection, facades, diamonds,
  and dependency-local evidence pass.
- The new human mode reports the local `source` reference at line 9,
  column 13, with `P<[R]>` found and `P<[Codes.R]>` expected. It names
  both defining modules. Tests also cover a visible re-exported spelling and
  a hidden event rendered using its defining module. The default wire schema
  and comparator are unchanged.
- Verification used Stage-0 oracle `0.1.3` from `3ad6f09cbedf` and the
  rebuilt Stage-1 launcher. Strict checking, the native build, 57 manifest
  tests, 57 fixture runs, 39 focused regressions, and 26 effect checks passed.
  Lex, parse and concrete-tree comparisons each matched 767 of 767. Run
  matched 17 of 23, with the same five procedural-syntax divergences and
  missing `U32` exports in `std-tier3/entry` recorded in TASK-0106.
- Retained on local `main` in `a71dc96c` alongside TASK-0106.
  [TASK-0108](TASK-0108-stage-1-u32-for-sha256.md) follows up on the Tier-3
  run divergence recorded here.
