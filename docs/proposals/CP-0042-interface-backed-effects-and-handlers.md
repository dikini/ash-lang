# CP-0042: Interface-backed effects and handlers

- ID: `CP-0042`
- Status: accepted
- Related: [DN-0070](../design/DN-0070-interface-backed-effects-and-handlers.md),
  [CP-0032](CP-0032-row-indexed-handler-contexts.md),
  [TASK-0066](../tasks/TASK-0066-effects-resources-syntax-and-dx.md)

This transition becomes current Ash when its implementation and
specification integrate into `main`. DN-0070 records the accepted syntax
examples and ordinary lowerings for this slice.

## Current behavior

Rows carry exact instances established by the checked effect registry.
Current source introduces foreign requirements and can refer to the
existing compiler-owned requirements. Ordinary methods and continuations
can implement handlers explicitly. Current source has no declaration
linking an abstract row effect to an interface, or lowering an installed
handler to those ordinary calls.

## Proposed behavior

### Effect declarations and requests

```ash
pub effect Exception<E> handler<H, A> uses IException<H, E, A>
```

Publish a fresh effect identity in the existing shared name namespace.
Store its row parameters, `uses` interface identity and argument mapping,
and checked operation shapes. Check visibility and kinds as for
ordinary interface applications. The row supplies `E` in the example.
The installation supplies handler type `H` and answer type `A`.
Both handler binders have kind `Type`.

Resolve `perform Exception<ArithmeticError>.raise (problem)` to the exact
effect instance and backing method. Combine the operand row with that
instance. For `(H, P) -> A`, the request is abortive, accepts payload
`P`, and checks against the expected source result type. For
`(H, P, Q -> A) -> A`, the request has source result `Q` and receives
the continuation to the selected boundary. The bounded method contracts
follow DN-0070 and ordinary checked usage. Ordinary method calls keep
their existing typing.

### Installation

`handle` is the compiler form. Check the body row, resolve the selected
exact instances, and remove those instances from the body's row.
An exact list supplies selection and ordering. A `matching` predicate
uses the backing method identity and, when present, the payload type to
select from known entries. One predicate can cover an explicitly listed
group with one compatible handler slot. Multiple predicates select
distinct entries, in predicate order. An unsolved row tail remains in
the result and supplies no candidate.

After setup, the ordinary runner has type
`((H, T -> A) -> A) -> B`. A tuple can carry one slot per selected
instance or a shared slot for the group. The compiler checks ordinary
implementation evidence for each complete interface application.

`using continuation` selects the runner type
`(B -> A) -> ((H, T -> A) -> A) -> A`. Its first argument is the
surrounding continuation. This contract supports forwarding known
custom effects to enclosing handler slots. Setup and catch work run
in the surrounding handler scope. Compute their outward requirements
with the existing call, combination, and row weakening rules.

### Call signatures and lowering

A checked source arrow with custom row requirements publishes a single
lowered callable with one slot per known exact instance, the original
argument, and the ordinary continuation. Publish the source scheme,
lowered callable scheme with evidence, and ordered keys. A source arrow
may fix the handler and answer types at its declaration:

```ash
pub search : Route -> Route ! {Choice<Route>}
    using (Choice<Route> : SearchHandler) answering SearchStep<Route, Route>
```

For a signature with this clause, check each listed key against a known
custom requirement of the outer arrow and require exactly one entry
for each such key. Check the handler and answer types in the declaration
scope, form the complete ordinary interface obligations, and publish
the resulting fixed entry. The answer is common to the handler slots.
The clause fixes types and the caller supplies the handler values.
A recursive reference uses that same entry and fixed types.

The importer instantiates the published scheme and supplies the handler
arguments by exact key with the callee body opaque. Substitution that
coalesces keys keeps both slots and uses the same installed handler
with the ordinary type and multiplicity checks. Keep ordinary row
polymorphism. Refuse a call whose row tail would require a new slot
across an opaque boundary. Each formed first-class function value has
fixed handler and answer types.

Lower to ordinary definitions, functions, evidence, matches and calls
before final Core admission. Evaluate strict children left to right.
Check the actual generated captures, support, evidence, multiplicity,
and phases using the existing rules. Apply exact lookup lexically.
Retain source provenance for generated diagnostics.

### Library syntax and runners

Ship ordinary sources under configurable `--root std=path`. Select
syntax explicitly. `std.Effects` supplies block `with` and operand-first
`with`, which emit `handle`. `std.Exception` supplies prefix
`try` with catch clauses and short `catch` with an optional mapper.
The short forms group at the fixed low-precedence suffix tier.
Expansion preserves the body's captured syntax and forwards selectors.
The compiler resolves rows and supplies continuations.

`std.Exception` uses one `IException` callback impl and the ordinary
`run_exception_to` runner. Catch mappings run in the surrounding
continuation. A group of catch clauses returns one `Outcome` and may
dispatch different error payloads into one result error type.

`std.Choice` supplies `Choice<C>`, `IChoice`, and the finite alternatives
collection. `std.Search` supplies DFS, BFS, and `a_star` for the same `find`
operation. Its ordinary impl saves the candidate collection and
continuation. DFS and BFS differ in frontier insertion, and A* orders
the candidates by the supplied comparison of `g + h`. Empty collections
are dead ends.

## Semantic delta

Source can declare a row effect over an ordinary interface, request one
of its operations, and install a handler through a checked compiler form.
Module summaries retain the source and lowered callable contracts for
such calls. Successful lowering runs ordinary Ash methods and
continuations under the existing Core and evaluator rules.

## Affected specification areas

- [Syntax](../../spec/syntax.md#grammar) and
  [syntax expansion](../../spec/syntax-expansion.md#matching-and-expansion)
  cover the declarations, forms, and macro matching boundaries.
- [Name resolution](../../spec/name-resolution.md#imports-and-namespaces)
  covers effect and operation identities, backing interfaces, visibility,
  and imports.
- [Static semantics](../../spec/static-semantics.md#computation-types-and-effect-rows)
  covers source request and handler typing, exact removal, and ordinary
  usage and evidence checks.
- [Elaboration](../../spec/elaboration.md) covers publication, imported
  call layout, and lowering to independently validated ordinary Core.

## Resulting specification truth

A source row annotation can name an interface-backed effect. A qualified
request contributes its exact instance, and a checked handler removes
only its selected instances. The accepted handler contract determines
the callable entry across module boundaries and ordinary calls execute
its behavior.

## Interactions and limits

Reuse the current namespace, row algebra, evidence, lexical support and
multiplicity rules, and existing compiled interfaces. Preserve sealed
foreign and compiler requirements. Leave general dynamic handler search,
unknown-tail calling conventions, polymorphic first-class handler
selection, method-local effect operation parameters, and arbitrary
capture extensions outside this slice. The ordinary runner contract
requires its body's custom effects to be handled in its installation.
The continuation-taking contract supports the accepted forwarding case.

## Required evidence

- Run one separately compiled recursive `search` from its proposed
  source signature under DFS, BFS, and A*. Verify costs 5, 20, and 2,
  one published entry, exact handler selection, and ordinary Core
  validation. Check the abstract-capture rejection control.
- Execute explicit and sugared pairs for abortive and resumable
  operations. Check Memory state threading, strict order, multi-shot
  search and no-solution, nested forwarding, and outward catch effects.
- Check exact keys and payload selection, group order and shared slots,
  imports and first-class fixed call contracts, coalesced handler uses,
  open-tail refusal and preservation, and missing evidence.
- Check that sealed operations, existing evidence, already explicit CPS,
  and unrelated macro syntax preserve their established behavior.
- Check source provenance and expansion hygiene for imported libraries.
  Run focused production-path checks, independent review, and a fresh
  full verification gate before integration.
