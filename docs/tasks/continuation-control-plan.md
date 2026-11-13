# Sequential continuation-control implementation plan

This temporary plan belongs to
[TASK-0065](TASK-0065-effects-through-ordinary-interface-composition.md).
The user authorized the six-step completion route on 2026-11-13. Its authority
is [CP-0032](../proposals/CP-0032-row-indexed-handler-contexts.md#authorized-sequential-continuation-control-slice)
and the [selected contract](../design/effects-logic/ordinary-continuation-control.md).
The plan does not define semantics or authorize publication/integration.

## Owners and retaining state

Continue in `codex/explicit-linear-tokens`, checked-in HEAD and main
`23cd784809422f1551ddeb91e1b4f564dc6b7dbc`. Preserve the existing 146 WIP
status entries and all unrelated changes. The preceding
[seven-stage receipt](../../target/codex-qualified-capture/verification/run-1794539746714877987-3.json)
accepted the earlier frozen inputs only: 122 targets, 4,082 passing tests.
New inputs require new evidence.

- Root owns proposal/design/task/spec integration, the input freeze and final acceptance.
- `verification_writer` owns all product sources, fixtures/tests, native integration and Cargo commands.
- `continuation_proofs` owns the disjoint new Lean proof and its ignored evidence.
- `verification_reviewer` owns independent contract, implementation, proof and final-receipt review.
- Settings inherit this session; numeric effective settings are unavailable.

No commits, publication, merges or worktree cleanup are authorized. Serialize
product builds and hold every `src/` file unchanged during Cargo. Stage any
parallel source suggestions outside the tree. Root freezes all repository
inputs before the final gate. Keep the compatible
`target/codex-qualified-capture` cache; new evidence belongs to
`target/codex-continuation-control/verification`.

## Connected delivery and acceptance

The one production chain is ordinary source contract/implementation to public
module summary, import instantiation/evidence, complete Core validation,
execution, supported transform and private-image/native execution. The native
consumer must execute the selected owned control example after its Ash sources
are removed. Component tests and pure search examples support that path.

| Producer to consumer | Contract and required check |
| --- | --- |
| Actual capture to stored K | General q/support/Names/chi formation; L/A/U and hidden-evidence controls. |
| Method body to opaque contract | Fixed-permission entry/close/replay contract, distinct reply/answer and checked suffix. No inferred abstract-K permission. |
| Executing search to suspended state | Observable prefix precedes ordinary return of the actual owner and unfinished action. No implicit stack capture. |
| Replay to successor and answer | Move exclusive authority once, restore successor invariant and keep every result's support valid. |
| Pruning to close | Execute actual mandatory work in valid service context and preserve outside completion before release. |
| Imports/transforms to Core/image/native | Validate actual bodies/contracts and retain authenticated q/support/chi/native facts; check refusal mutations. |
| Lean kernel to implementation claim | Named rule map and explicit representation/native assumptions; no claim of missing full compiler simulation. |

## Ordered work

1. Record concrete contracts and a gap table before adding compiler rules.
   Classify each discriminator as already supported, ordinary library encoding,
   missing general rule, semantic decision or primitive assumption.
2. Automate existing Amb and minimax baselines. Add DFS retry, same-K BFS,
   L/A/U capture cases, distinct reply/answer and observable method suffix.
3. Tailor minimax to prune before invoking delayed work, retaining its expected
   scores as an independent oracle. Check actual visited/skipped work.
4. Connect native prefix, suspended mandatory state, alternative consuming
   entry/settlement and owned successor replay through an opaque interface.
   Preserve the original native probe; add disjoint exact instrumentation only
   when required by a distinct schedule.
5. Resolve discriminated gaps using ordinary representations first. A missing
   general rule returns to CP-0032/design review before implementation. Check
   its Source/Core and import/transform consumers together. Add negative actual
   ownership/support/phase and malformed-contract controls.
6. Reuse and extend proof results for structural substitution, live frames,
   arbitrary finite replay, result partition and settlement. Compile with
   warnings denied and audit axioms. Record any remaining full-calculus or
   compiler/native correspondence obligations.
7. Update demonstrated specification and concept references, check docs/links/
   notation/fixture layout, resolve independent review, freeze inputs and run
   all seven stages fresh. Root and reviewer independently audit the receipt,
   current pins and observed test totals, excluding nested child summaries.

The first checkpoint is the concrete fixture/gap table, with developer/reviewer
agreement on the fixed-permission contracts. The final full gate follows the
connected native path and review. Estimates are recorded in the parent task
after the developer sizes this complete chain; unresolved type-formation work
must remain visible rather than counted as done.

## Verification and outcome boundary

The sole Cargo operator uses the existing cache and new receipt directory:

```sh
CARGO_INCREMENTAL=0 CARGO_PROFILE_DEV_DEBUG=0 CARGO_PROFILE_TEST_DEBUG=0 CARGO_BUILD_JOBS=1 CARGO_TARGET_DIR="$PWD/target/codex-qualified-capture" cargo xtask verify --receipt-dir "$PWD/target/codex-continuation-control/verification"
```

Require seven fresh successful stages, `complete_gate: true`, `success: true`
and identical frozen inputs. Verify positive observations, negative typing
reasons before publication, transform/native behavior and proof assumptions.

Local delivery means the selected ordinary contracts compose under the shared
rules, their ownership counterexamples reject, and required connected evidence
passes. The [local acceptance record](../../target/codex-continuation-control/verification/acceptance/final-acceptance.md)
owns the final frozen receipt, review verdict and bounded outcome; pending
evidence there remains pending. It does not close all TASK-0065 criteria. Full Ash inference/simulation
proofs, abnormal cleanup, rollback/concurrent replay, legacy builtin removal
and main integration retain their separate obligations.
