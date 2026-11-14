# TASK-0066: Effects and Resources Syntax Sugar and DX

- ID: `TASK-0066`
- Status: planned; blocked by foundation contracts and separate source proposal
- Related: [TASK-0065](TASK-0065-effects-through-ordinary-interface-composition.md),
  [DN-0063](../design/DN-0063-resources-through-typed-capabilities-and-handlers.md),
  [syntax and DX design](../design/effects-resources/effect-interface-elaboration-proposal.md),
  [CP-0032](../proposals/CP-0032-row-indexed-handler-contexts.md),
  [DN-0062](../design/DN-0062-hygienic-surface-macros.md).

> The user authorized separating this follow-up from the joint base. This task
> is a planning record, not semantic authority or an implementation launch.

## Dependencies

Consume the common effects/resource foundation from DN-0063 and CP-0032,
implemented under TASK-0065. It must expose demonstrated ordinary callable,
interface, lexical service, dependency and completion contracts. Source sugar
cannot establish missing foundation guarantees or introduce compiler-only
authority to make an otherwise invalid ordinary expression pass.

Before implementation, accept a separate source change proposal covering exact
syntax, expansions, semantic delta, compatibility/migration and DX evidence.
No new proposal ID is allocated merely as a placeholder. This task may prepare
that design while the base is developed, but production sugar must target its
accepted, verified operations. Base acceptance does not wait for this task.

Future macros are a comparison, not an assumed dependency. Accepted,
unimplemented [CP-0033](../proposals/CP-0033-hygienic-expression-syntax.md) covers
expression syntax, not declaration or whole-function CPS expansion. Any
additional category or compiler interface needs its own agreed contract.

## Work

1. Specify effect and selected resource conveniences as syntax-directed forms
   over the same explicit base. Give complete ordinary target signatures and
   bodies, lexical service selection and continuation/completion boundaries.
2. State expansion input/output categories, regions, calls, nested functions
   and opaque callback treatment. Eligibility uses syntax and lexical syntax
   bindings, not inferred types, type failures, callee bodies or future callers.
   Exact marker syntax remains open; no opt-in or opt-out is selected.
3. Preserve one form and one contract per function. State deliberate source
   restrictions, handler-context changes and effect-declaration formation;
   compare useful lost programs rather than preserving them through workers.
4. Establish structural idempotency and unchanged manual CPS through the same
   syntax rules. A marker is permissible, but expanded output must be a fixed
   point; once-only scheduling or rejecting a second input is insufficient.
5. Preserve causal source contracts and roles through generated code, imports,
   transforms and diagnostics. Distinguish malformed sugar, ordinary target
   errors and invalid compiler output; no second effects/resource checker or
   opaque-body replay is introduced solely for DX.
6. Record the delivery map, owners, estimate and checkpoint before launch;
   retain implementation, source specification updates and verified evidence
   together under the accepted source proposal.

## Progress

Created on 2026-11-05 at the user's request to split syntax sugar and DX from
the base implementation. TASK-0066 was the next unused task ID in the working
tree and all local Git history at allocation. No source proposal, syntax choice,
implementation branch, agent or product verification is launched by this record.
Next owner: the planning chat after the shared base contracts are concrete.

### Acceptance to establish on the follow-up path

- [ ] A separate source proposal and reviewed plan are accepted over the
  demonstrated base, with explicit compatibility and semantic changes.
- [ ] Paired sugar/manual programs use the same ordinary base contracts and
  establish required behavior, construction, scope and completion correspondence.
- [ ] Syntax-directed regions and nesting/call rules preserve one function
  form; mismatches reject without type-directed conversion fallback.
- [ ] One-versus-two expansion and unchanged manual CPS preserve structure,
  contracts, binder identities and source origins, including imports.
- [ ] Source-oriented errors identify the actual operand, clause, call or
  resource operation and its contract without exposing unexplained generated
  obligations; ordinary manual code retains ordinary diagnostics.
- [ ] Required current-source migrations, Core validation, regression checks,
  specification updates, independent review and agreed gates pass.

## Verification

During planning, check authority, IDs, links and independence from base
acceptance. During delivery, test complete positive/negative pairs, structure
and diagnostics rather than evaluation equivalence alone. Cover open rows,
nested arrows, lexical services, returned/stored functions, admitted resource
scope/completion and imported expanded code. Check structured reasons and spans
separately from rendering. Use the agreed focused/checkpoint gate cadence.

## Discoveries

The original effect-sugar design mixed foundation questions with conversion
selection and source diagnostics. Splitting them permits the base to be
specified and exercised directly while those presentation choices remain open.
Manual CPS is already a target form; syntax expansion must not reinterpret it
merely because it contains effectful arrows or resembles generated code.

## Deviations

This work no longer belongs to TASK-0065's base acceptance. It inherits neither
the frozen worker implementation nor its calling convention or acceptance.
Semantic gaps return to the shared design/base proposal or the separate source
proposal according to their actual owner.
