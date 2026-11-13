# Explicit linear tokens: initial connected implementation

This execution plan belongs to [TASK-0065](TASK-0065-effects-through-ordinary-interface-composition.md).
Its semantic authority is the [initial CP-0032 slice](../proposals/CP-0032-row-indexed-handler-contexts.md#authorized-initial-nominal-usage-slice),
authorized by the user on 2026-11-12. It does not define the broader replacement.

Goal: check ordinary nominal-state programs with linear/affine usage through
source, opaque calls, independent Core validation and execution. No token or
resource name receives compiler privileges. The existing ordinary Core nodes
and runtime representations remain sufficient for this subset.

## Owners and boundary

- Root owns orchestration, semantic/doc integration and acceptance records.
- `worktree_experiments` is the sole product writer and Cargo operator.
- `design_proof_catalogue` owns the new Lean protocol experiment only.
- `current_effects_resources` independently reviews the plan and implementation.
- All dispatched model/effort settings inherit the session configuration;
  numeric runtime model/effort settings are not exposed.

The product checkout is `codex/explicit-linear-tokens`, based on main
`23cd784809422f1551ddeb91e1b4f564dc6b7dbc`. Preserve all existing design changes
and the frozen effects worktree. Do not publish, merge or retire a worktree as
part of this local implementation instruction.

## Producer/consumer agreements

| Producer → consumer | Contract and owner |
| --- | --- |
| Source modifier → resolved declaration | Contextual linear/affine nominal usage; omission is unrestricted. Product writer preserves ordinary nominal identity and visibility. |
| Fields → nominal/value permissions | Declared permissions must be supported by every constructor payload/representation. Products meet field permissions; function signatures do not determine code-value permissions. |
| Typed ordinary Core → source publication | Bounded pathwise usage checks actual binders, branches, destructuring and captures before an opaque summary is issued. |
| Published facts → imports/evidence | Authenticated nominal permissions survive hidden closure and method instantiation; bare unrestricted generic parameters reject restricted actuals. |
| Core construction/transforms → validation | Recompute general usage from actual nodes, independently of source success flags. Repeated DAG edges represent repeated evaluation. |
| Restricted programs → allocation/control | Authenticate the generated default host route. Source-owned linked-program typing checks the complete graph, including opaque indirection, then Core repeats the check. Reject legacy implicit capture and custom providers; no row-label-only exemption or dependency-body reconstruction during consumer-module checking. |
| Registry → image/native consumer | Preserve permission metadata and reject an incompatible/omitted layout. Source-removed images validate and execute with the same restrictions. |
| Lean model → product claims | Prove the concrete sequential protocol and identify acquisition/representation premises. Do not claim native ownership, general capture inference or compiler simulation from a token-state model. |

## Ordered implementation and evidence

1. Write the two-module public-driver test and negative use cases first. Record
   the expected missing-feature failure. The positive fixture uses opaque
   linear ordinary state, a concrete interface method, explicit successors,
   Bool replies and Int answers, suffix work and final settlement yielding 21.
2. Add `ValueUsage` permissions and contextual module declaration syntax in
   `src/types.rs`, `src/surface.rs` and `src/parser/{grammar,project}.rs`.
   Preserve permissions through `src/resolve.rs` and `src/resolved.rs`.
3. Implement bounded permission formation and ordinary usage derivation in
   `src/core/usage.rs`. Connect declaration/body checks before publication in
   `src/elaborate.rs`; give source-owned diagnostics. Reject unsupported
   restricted generics, captures and local declarations. Check the complete
   graph's implicit-control boundary during source-owned program composition.
4. Connect independent Core checks and declaration correspondence in
   `src/core/validate.rs` and `src/core/validate/source_declarations.rs`.
   Exercise forged duplicate, omitted use, edited permissions and captures.
5. Preserve metadata in `src/build/image.rs`. Test a supported transform,
   source-removed image validation/execution and matching native execution as
   applicable to the admitted representation. Existing newtype image limits
   remain explicit rather than silently bypassed.
6. Evaluate explicit tokens in the new Lean model. Close must require ready
   authority and derive absence of stranded completion, rather than call a
   global close-safety oracle. Include lend/recover, stale read rejection,
   capture permissions and finite sequential replay/settlement cases.
7. Update affected specification and examples to the actual implemented subset.
   Run focused source/Core/module/image checks, resolve independent review,
   then freeze the local candidate and run the fresh full workspace checkpoint.
   Do not mark broader TASK-0065 criteria complete from this slice.

The first full-gate checkpoint is the connected source/import/Core/image slice,
after focused tests and independent review. The product writer runs Cargo with
one job and the existing compatible cache. Lean file gates are separate.

## Limits and estimate

This slice provides value-use restrictions and explicit nominal-state flow.
It does not prove physical resource ownership from a source wrapper, implement
restricted closure types, general lifetime/support inference, effectful failed
or suspended completion, or retire all legacy resource/effect mechanisms.

The remaining chain is protocol evaluation, syntax/metadata, source and Core
typing, authenticated allocation/control admission, artifact consumers, focused
verification, review/repair and the full checkpoint. No comparable measurement
for this new cross-stage change is available. A reliable elapsed estimate is
not yet available; update it from the first implementation and build evidence.
Time to a local parser repair is not an estimate for the whole replacement.

## Completion record

Record actual commands, source pins, results, review findings and unsupported
cases in TASK-0065. This plan leaves the tree when its owning work finishes;
durable semantic/proof conclusions belong in the proposal/design/specification.
