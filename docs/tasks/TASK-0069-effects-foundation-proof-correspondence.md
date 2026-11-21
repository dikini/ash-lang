# TASK-0069: Effects and Resources Foundation Proofs

- ID: `TASK-0069`
- Status: planned, scope and launch pending
- Related: [TASK-0065](TASK-0065-effects-through-ordinary-interface-composition.md),
  [CP-0032](../proposals/CP-0032-row-indexed-handler-contexts.md),
  [DN-0063](../design/DN-0063-resources-through-typed-capabilities-and-handlers.md),
  [AD-0012](../decisions/AD-0012-proof-development-feedback-and-build-reuse.md).

This task tracks the wider proof obligations deferred at
[TASK-0065 closure](TASK-0065-effects-through-ordinary-interface-composition.md#bounded-scope-acceptance-2026-11-21).
The task owner selects and authorizes each proof slice. Current Ash is defined
in the [specification](../../spec/README.md).

## Dependencies

Start from the [reviewed application proof](../design/effects-logic/OrdinaryApplicationFrame.lean)
and its [premises and evidence](effects-resources-requirements-gap-audit.md#formal-bridges).
It connects fixed unrestricted capture substitution to normal-return execution
and one concrete Scope-changing body. It takes typed operand returns and
kernel steps as premises. Preserve those premises when reusing the result.

## Work

| Open obligation | Evidence to establish |
| --- | --- |
| General call and frame composition | Extend the argument beyond the modeled fixed-U and concrete close cases. Prove value and Scope substitution for the selected admitted fragment, including supported generic actuals, capture support and latent Names, phase coherence, and apartness from held values and outside obligations. |
| Progress and preservation | State the final states, environmental assumptions and outcomes for the selected calculus. Prove progress and preservation across its admitted rules, then track any additional rules needed for whole-language coverage. |
| Inference soundness | Show that Source inference produces derivations of the specified judgments, including discharged obligations for usage, support, Names, and phases. |
| Elaboration and execution correspondence | Show that the accepted Source derivations survive lowering and checking in Core and justify the corresponding execution steps. Name the exact linked, transformed, image, and native paths covered by each result. |

Native freshness, isolation, and physical release remain primitive assumptions.
Discharging them requires a verified native implementation and a correspondence
argument. Permission and phase polymorphism, abnormal cleanup, and concurrent
replay are separate language design work.

## Verification

For each authorized slice, record its exact theorem statements, covered rules,
premises, axioms, verification receipt, and independent review. Witnesses and
compiler tests supply executable evidence for specific paths. A correspondence
claim requires a proof that relates those implementations to the model. Track
the remaining obligations by scope after each retained result.
