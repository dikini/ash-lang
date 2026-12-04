# CP-0044: Algebraic index checking

- ID: `CP-0044`
- Status: proposed
- Related: [DN-0074][design], [AD-0019][verified-modules]

## Current behavior

Ash's source kinds are `Type`, `Scope`, `EffectRow`, and function kinds.
Ordinary type applications compare their constructors and arguments
structurally. Type parameters are rigid under their declared schemes, and
instantiation creates inference variables of the corresponding fixed kinds.
The type-argument grammar admits ordinary types and effect rows.
[Static semantics][kinds]

The source-hole delivery in CP-0043 supplies the lowering and review
boundary this proposal uses. That delivery must land first.
[Named source holes][holes]

## Proposed behavior

Add `Trace` and `Dimension` as fixed index kinds. Use indices as arguments
to ordinary nominal types. This first delivery admits generator declarations
at module scope, index parameters on ordinary algebraic data types and global
function signatures, and uses of indexed value types in ordinary annotations
and inferred types. A parameter of either kind can appear in the
corresponding index expression. Value positions still require kind `Type`.

### Trace

`index event Read` declares an event identity. `[Read, Close]` writes a
sequence of resolved event names and `[]` writes its identity. A trace
variable is a trace expression. `++` concatenates traces and associates to the
left. Parentheses group trace expressions.

The canonical form is an ordered sequence of event identities and rigid
trace variables. Normalize concatenation by flattening its operands and
removing empty sequences. The order and multiplicity of atoms are
significant. For example, `[Read] ++ ([] ++ [Close])` and `[Read, Close]`
normalize to the same sequence.

The producer below exposes an opaque type and two operations. The
implementation can construct the private representation. The importer can
use the public signatures and event identities.

```text
pub index event Read
pub index event Close

pub opaque type Plan<T : Trace> = Plan(Int)

pub example : Unit -> Plan<[Read, Close]>
example () = Plan(17)

pub stripRead<T : Trace> : Plan<[Read] ++ T> -> Plan<T>
stripRead (Plan(number)) = Plan(number)

pub split<S : Trace, T : Trace> : Plan<S ++ T> -> (Plan<S>, Plan<T>)
split (Plan(number)) = (Plan(number), Plan(number))

pub value<T : Trace> : Plan<T> -> Int
value (Plan(number)) = number
```

```text
import plan as PlanApi

remainder : Unit -> PlanApi.Plan<[PlanApi.Close]>
remainder () = {
    let full = PlanApi.example(())
    let rest = PlanApi.stripRead(full)
    rest
}

main : Unit -> Int
main () = PlanApi.value(remainder(()))
```

The `rest` initializer synthesizes its type. Matching the argument with
`stripRead`'s domain produces `[Read] ++ T = [Read, Close]` for a fresh
inference variable `T`. Cancelling the common prefix gives `T = [Close]`.
The importer can then check the inferred result against its annotation.
`Plan<T>` in this example is a static protocol label. The code creates and
unwraps a value.

### Dimension

`index unit Metre` declares a unit identity. A unit name or dimension
variable is an atom, and `1` writes the dimensionless identity. In a
dimension expression, `*` multiplies dimensions and `/` multiplies by
the inverse of its right operand. Both operators have the same precedence
and associate to the left. Parentheses group dimension expressions.

The canonical form maps unit identities and rigid dimension variables to
nonzero integer exponents. Multiplication adds exponents, division subtracts
them, and normalization drops zero terms. The ordering of atoms in a
rendering has no semantic significance. For example, the following function
checks by index equality.

```text
pub index unit Metre
pub index unit Second

type Quantity<D : Dimension> = Quantity(Int)

cancelSeconds : Quantity<(Metre / Second) * Second> -> Quantity<Metre>
cancelSeconds quantity = quantity
```

### Scope, syntax, and inference

`index`, `event`, and `unit` are contextual in the new declaration.
`Trace` and `Dimension` are contextual kind names. Index expressions
extend type-argument syntax. A bare name in a type argument uses ordinary
type-level name resolution. The index operators belong to their
type-argument syntax. Event names appear as elements of trace literals.

Generators use the module type-level namespace and the ordinary rules for
visibility and conflicts in that namespace. `pub index` permits qualified
and targeted imports and public re-export. Those routes retain the
defining identity. Another module's declaration of the same generator
name has a different identity. Event and unit references are kind-checked
where they occur.

Normalize both operands after applying known substitutions. Equal forms
satisfy the equation, including identical occurrences of an inference
variable. Unequal forms give a type error at a required conversion once
both sides contain only resolved atoms. When an equation still contains
index inference variables, apply these bounded rules:

- For `Trace`, cancel a common prefix and suffix of identical resolved
  atoms. Solve when the remainder is a single occurrence of one inference
  variable on one side and a well-scoped sequence with no inference
  variables on the other. The empty sequence is a valid solution.
- For `Dimension`, subtract the two exponent maps. Solve when there is
  exactly one distinct unresolved inference variable and its coefficient is
  `1` or `-1`. The remaining atoms determine its exponents.
- A substitution must satisfy the variable's kind and scope and pass the
  occurs check. Reconsider affected equations after a substitution and
  check each solved equation by canonical equality.

Other equations remain residual within the ordinary inference scope.
For example, `PlanApi.split(full)` with no context to fix its result
indices produces `S ++ T = [Read, Close]`. The equation has several splits
and remains residual when both variables are unknown. Closure requires every residual
affecting the checked term to be discharged. Report an unresolved equation
at its origin, with its normalized sides. A work limit reports exhaustion and leaves the
answer unknown. Exported schemes carry their declared parameters and
interface requirements.

At an admitted `?body` with a closed expected computation type, review
shows canonical indices in the expected and visible value types and
reports any live residual index equations in that checking context. A
failed candidate reports its own remaining equations in review. If an
open index prevents a closed request, report the responsible equations
with the hole diagnostic. Candidate admission requires ordinary checking
of the completed definition, including inference closure.

### Producer and consumer checks

Checked module summaries carry normalized index arguments, their kinds,
and the defining identities needed to use exported types. Retain the
index facts needed for Core checking. A consumer validates formation,
scope, identities, and conversion independently of the producer's
inference. Published Core and summaries carry only fully checked index
arguments. Execution uses the ordinary representation and operations of
the indexed data type.

## Semantic delta

- Ordinary nominal types can take arguments of the two new index kinds.
- Type conversion compares normalized index arguments by their respective
  theories inside the existing structural comparison of ordinary types.
- Bounded index inference may produce substitutions or source obligations.
  Closed source-hole requests and review expose the data needed to
  diagnose a failed indexed candidate.

## Affected specification areas

- Declaration and type-argument syntax and contextual spellings.
  [Syntax][syntax]
- Generator identities, visibility, opaque declarations and import routes.
  [Name resolution][resolution]
- Index kinds, equality, inference, and named-hole obligations.
  [Static semantics][kinds], [named source holes][holes]
- Checked summaries, type preservation, and independent validation.
  [Core validation][validation]

## Resulting specification truth

An admitted index expression has one of the two declared index kinds and
compares by canonical equality for that kind. Ordinary type constructors
still compare by defining identity. Source checking and independent Core
validation agree on the conversion of closed indexed types, including
types with explicitly quantified rigid index parameters. The module
publishes only after all inference obligations have been discharged.

## Interactions

A checked type carries these indices through the existing module and
verified Core boundaries. A cache or artifact consumer authenticates the
same generator identities and types used by the source checker.
[AD-0019][verified-modules]

Interface and effect-instance keys retain their current equality and
matching contracts. Reject applications whose arguments contain indexed
types or terms after substitution, including indices nested in nominal
arguments and cases reached through ordinary generic instantiation.
Relaxing this restriction needs evidence for coherence and determination.
For example, `U / U` normalizes away `U`, so a key containing it supplies
no information about `U` to a dependent argument.

Explicit annotations remain available when bounded inference leaves a
residual. Requiring annotations for every use would preserve canonical
equality but would also require callers to write the suffix in the trace
example. The two restricted inference rules cover the motivating examples
without requiring a general solver for word equations or integer exponents.

## Non-goals

- Source-defined index theories, arbitrary word-equation solving, ordered
  resource budgets, or export of unsolved equations as scheme premises.
- Runtime interpretation of protocol labels, exact traces of arbitrary
  effects, unit conversion, or changes to effect-row or authority checking.
- Indexed interface or effect-instance keys, expanded hole placement, and
  named program laws or law-based candidate selection. DN-0074 and
  DN-0059 describe the later law evidence boundary. [DN-0074][design],
  [DN-0059][laws]

## Required evidence

1. Build the opaque trace producer and its importing entry. Establish
   inference of `[Close]` in the unannotated initializer and execute the
   entry. Reject a reversed trace. Check same-generator aliases and
   re-exports, and reject a same-spelled generator from another module.
2. Check unit cancellation and single-variable dimension inference.
   Reject incompatible dimensions, cross-kind uses, and indexed interface
   and effect-instance arguments reached through generic instantiation.
3. Require a residual for the ambiguous trace split. Exercise the
   distinction between an unequal canonical pair, an unresolved equation,
   and work exhaustion. Reject publication when an obligation remains.
4. Type a source hole as `PlanApi.Plan<[PlanApi.Close]>`. Review and replay
   `PlanApi.stripRead(full)` as the checked choice. Reject `full` with its
   trace mismatch and a candidate containing an ambiguous split with its
   residual. Confirm that the importer executes the selected Core.
5. Exercise the independent Core consumer and the summary or artifact
   boundary. Verify the same index equality without the producer body or
   solver state, and reject unauthenticated generator identities and
   unresolved compiler variables.

[design]: ../design/DN-0074-algebraic-indices-laws-and-program-calculation.md#delivery-and-verification
[laws]: ../design/DN-0059-compositional-contracts-and-evidence.md#propositions-laws-and-their-justification
[verified-modules]: ../decisions/AD-0019-verified-core-modules-and-incremental-cache.md
[syntax]: ../../spec/syntax.md#grammar
[resolution]: ../../spec/name-resolution.md#public-private-and-opaque-declarations
[kinds]: ../../spec/static-semantics.md#kinds-monotypes-and-schemes
[holes]: ../../spec/static-semantics.md#named-source-holes
[validation]: ../../spec/elaboration.md#validation-boundary
