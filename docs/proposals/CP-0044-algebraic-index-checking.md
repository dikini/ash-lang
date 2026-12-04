# CP-0044: Algebraic index checking

- ID: `CP-0044`
- Status: accepted
- Related: [DN-0074][design], [AD-0019][verified-modules]

## Current behavior

Ash's source kinds are `Type`, `Scope`, `EffectRow`, and function kinds.
Ordinary type applications compare their constructors and arguments
structurally. Type parameters are rigid under their declared schemes, and
instantiation creates inference variables of the corresponding fixed kinds.
The type-argument grammar admits ordinary types and effect rows.
[Static semantics][kinds]

The source-hole delivery in CP-0043 supplies the lowering and review
boundary this proposal uses. [Named source holes][holes]

## Proposed behavior

Add `Trace` and `Dimension` as fixed index kinds. Use indices as arguments
to ordinary nominal types. This first delivery admits generator declarations
at module scope, explicit index parameters on ordinary algebraic data types
and global function signatures, and uses of indexed value types in ordinary
annotations and inferred types. A parameter of either kind can appear in the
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

A private generator may occur in a public scheme. For example, an importer
can pass the inferred result of an exported `make : Unit -> Plan<[Secret]>`
to an exported `consume : Plan<[Secret]> -> Int` when both schemes refer to
the same private event `Secret`. The verified summary retains its identity
and kind as a hidden declaration fact. Targeted imports, qualified lookup,
and re-exports require a public generator spelling. This follows the
private nominal rule. [Name resolution][resolution]

Check a global signature's declared index binders against the written type
under the ordinary source rules. Then normalize the signature and reject
any declared index binder with zero occurrences in the normalized scheme.
For example, `forget<D : Dimension> : Quantity<D / D> -> Int` fails at the
signature because its domain normalizes to `Quantity<1>`. A binder that
also appears in the normalized result still participates in inference.
For a nominal declaration, its constructor scheme includes the owner
application. A phantom `D` therefore occurs in the result `Quantity<D>`.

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

### Residuals and inference closure

Each residual remains in the source inference state at its original equation.
Monomorphic bindings can carry its variables into the rest of the block.
Every subsequent substitution rechecks the affected residuals. Before
generalizing a local binding, discharge each residual that mentions a variable
the binding would quantify. Residuals over shared monomorphic variables stay
in the enclosing inference state. Module inference closure requires discharge
of every remaining equation, including those from discarded expressions and
unused initializers. Report an unresolved equation at its origin with its
normalized sides. An otherwise unsolved index variable is `type.ambiguous`
under ordinary inference closure. [Current inference closure][closure]

At an admitted `?body` with a closed expected computation type, review
shows canonical indices in the expected and visible value types and
reports live residuals involving the expected type, visible bindings, or
enclosing checking obligations. Review uses the same variable names in the
visible types and their residuals. Each candidate is checked in that context,
and its substitutions can discharge residuals from the authored prefix.
A failed candidate reports the remaining equations from its own trial. If
the expected type still contains an open index, report the responsible
equations with the hole diagnostic before requesting any candidates.

For the importing module in the Trace example, consider this variant.

```text
pick : Unit -> PlanApi.Plan<[PlanApi.Close]>
pick () = {
    let full = PlanApi.example(())
    let (prefix, suffix) = PlanApi.split(full)
    ?body
}
```

The request exposes `S ++ T = [Read, Close]` from the binding. The candidate
`suffix` fixes `T = [Close]`, so suffix cancellation fixes `S = [Read]`.
The candidate `PlanApi.stripRead(full)` has the expected result type but
leaves the split unresolved at module closure. The compiler rejects that
trial and reports the equation at the split call.

### Normalization work

Normalization and solving share the cumulative structural work budget of
the checking attempt. Charge visits, substitutions, repeated normalization,
and the work and storage for materialized canonical forms. Trace expansion
charges the atoms it materializes. Dimension arithmetic charges work and
storage proportional to the sizes of the exponents it processes. Charge
before allocating or retaining these forms in both the source checker and
the independent Core validator, each using its own ledger. Imported index
data also charges its decoding or admission ledger before allocation.
Exhaustion is a resource diagnostic and leaves the conversion undecided.
Publication requires a completed check. [Current work accounting][work]

Pure execution uses the existing type erasure. Effect execution substitutes
and normalizes indices in retained lexical type instantiation metadata. The
existing runtime type-work ledger pays for traversal, substitution, copying,
and canonical expansion before the evaluator allocates storage or publishes a
new instantiation context. Exhaustion follows the existing runtime
type-instantiation resource failure. Indexed values keep the ordinary runtime
representation of their data type. [Current instantiation][runtime-instantiation]

### Interface applications and effect instances

Every argument of a complete interface application or effect instance must be
index-free after substitution. For a determined interface, this applies to
both determinant and dependent positions. It also applies to applications
and instances used only by an effect or evidence selection inside a body.
An index-free argument contains neither an algebraic index term nor a
subterm whose kind contains `Trace` or `Dimension`. Check this over the
normalized type structure, including nested applications and computation rows.
A nominal declaration's representation stays opaque to this check.

Checking a polymorphic definition records the ordered parameter positions
whose actual arguments must be index-free. These are the parameters used in
interface applications, effect instances, or restricted positions of another
scheme. At an instantiation, check each restricted actual argument after
substitution. A rigid parameter inside such an argument carries the same
restriction back to its owning scheme. An unsolved argument carries the
obligation until inference determines its type. Close these obligations
before publication. Apply the rule to local
generalized schemes and exported schemes. Propagate restrictions through
ordinary calls and type applications and compute their least fixed point for
mutually dependent definitions. Charge dependency edges, repeated propagation,
and retained restriction facts to the owning type-work ledger in source
checking and independent Core validation. Ordinary polymorphic instantiation
can take indexed arguments at unrestricted positions.

All method-local type arguments must be index-free. The canonical interface
method scheme supplies this uniform restriction for both abstract and selected
evidence. Implementations and adapters check the same contract. This covers
selection of a method with a private effect key even when the method's
interface key and outward type omit that effect.

### Producer and consumer checks

Checked module summaries carry normalized index arguments, their kinds,
and the defining identities needed to use exported types. The producer
authenticates each generator fact against its defining declaration, including
its kind and visibility. An independent Core consumer checks index formation,
scope, and conversion using those authenticated facts. Published Core and
summaries carry only fully checked index arguments.

The producer retains enough typed information from before lowering to verify
the restrictions even when a key erases to ordinary calls or evidence.
Independent producer validation checks the complete key uses and relevant
instantiations against the resolved expanded source and the actual filled
candidates. It checks each use's owning definition, resolved identity, and
arguments after inference, including inferred arguments. It then recomputes
the least restriction set from those authenticated uses and verified imported
schemes and requires the recorded set to match. Retention and authentication
of these facts charge the respective existing work ledgers.

Bind the verified restriction set to the producer's checked Core and summary.
Exported restrictions are semantic facts in the summary and contribute to
its semantic hash. In source-backed builds, an importer checks each
instantiation against the verified summary. Linking checks the same contract.
Public re-export preserves the restriction on the original scheme. A warm
build can perform those checks with the producer body opaque to the caller.
[AD-0019][verified-modules]

## Semantic delta

- Ordinary nominal types can take arguments of the two new index kinds.
- Type conversion compares normalized index arguments by their respective
  theories inside the existing structural comparison of ordinary types.
- Bounded index inference may produce substitutions or source obligations.
  Closed source-hole requests and review expose the data needed to
  diagnose a failed indexed candidate.
- Scheme restrictions preserve index-free interface applications and effect
  instances after generic instantiation.

## Affected specification areas

- Declaration and type-argument syntax and contextual spellings.
  [Syntax][syntax]
- Generator identities, visibility, opaque declarations and import routes.
  [Name resolution][resolution]
- Index kinds, equality, inference, and named-hole obligations.
  [Static semantics][kinds], [named source holes][holes]
- Checked summaries, type preservation, and independent validation.
  [Core validation][validation]
- Retained Effect instantiation and runtime work accounting.
  [Dynamic semantics][runtime-instantiation]

## Resulting specification truth

An admitted index expression has one of the two declared index kinds and
compares by canonical equality for that kind. Ordinary type constructors
still compare by defining identity. Source checking and independent Core
validation agree on the conversion of closed indexed types, including
types with explicitly quantified rigid index parameters. The module
publishes only after all inference obligations have been discharged.
Generic instantiation preserves index-free arguments in complete interface
applications and effect instances, including those used only inside a definition.

## Interactions

A checked type carries these indices through the existing module and
verified Core boundaries. A cache or artifact consumer authenticates the
same generator identities and types used by the source checker.
[AD-0019][verified-modules]

Requiring index-free arguments in interface applications and effect instances
preserves current equality and matching. Admitting indices there needs
separate evidence for coherence and determination.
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
- Indexed arguments to interface applications or effect instances, expanded
  hole placement, and named program laws or law-based candidate selection.
  DN-0074 and DN-0059 describe the later law evidence boundary. [DN-0074][design],
  [DN-0059][laws]
- Extending the current source-free artifact profile to generic or
  interface-evidence Core. [Explicit Core artifacts][artifact-profile]

## Required evidence

1. Build the opaque trace producer and its importing entry. Establish
   inference of `[Close]` in the unannotated initializer and execute the
   entry. Reject a reversed trace. Check same-generator aliases and
   re-exports, and reject a same-spelled generator from another module.
   Pass an inferred value carrying a private event between two exports,
   and reject attempts to name that event by qualified or targeted import.
2. Check unit cancellation and single-variable dimension inference.
   Reject incompatible dimensions, cross-kind uses, and indexed interface
   and effect-instance arguments reached through generic instantiation.
   Reject an indexed argument solely in the dependent position of a
   determined interface application with an index-free determinant.
   Reject a signature whose sole use of a declared index binder cancels.
   Exercise ambiguity when an allocated index variable has no solution and
   no residual equation to report.
3. Keep the ambiguous split residual through a monomorphic binding. Reject
   generalization when a residual would be quantified and reject publication
   when a residual remains, including for an unused binding. Distinguish an
   unequal canonical pair, an unresolved equation, and work exhaustion.
   Exercise a substitution chain that doubles a trace repeatedly. Require
   both source and independent Core normalization to report exhaustion
   before allocating the canonical expansion under a short work budget.
4. Type a source hole as `PlanApi.Plan<[PlanApi.Close]>`. Review and replay
   `PlanApi.stripRead(full)` as the checked choice. Reject `full` with its
   trace mismatch and a candidate containing an ambiguous split with its
   residual. In the `pick` variant, review and replay `suffix`, and reject
   `PlanApi.stripRead(full)` with the residual from the authored split.
   Confirm that the importer executes the selected Core.
5. Exercise the independent Core consumer and the verified summary boundary
   in the ordinary source build. Verify the same index equality without the
   producer body or solver state during caller checking. Reject unauthenticated
   generator identities and unresolved compiler variables.
6. Import a generic function with an effect-free public signature that
   handles a private effect keyed by its type parameter. Accept an ordinary
   argument and reject an indexed argument through a wrapper that forwards
   the parameter. Repeat through a warm source-backed build that checks the
   caller with the verified producer summary. Verify propagation through a
   generalized local and through a recursive group.
   Include nested restrictions through higher-kinded or row arguments.
   Check that adding a body-only restriction changes the semantic hash and
   that independent producer validation rejects a missing restriction.
   Exercise abstract interface evidence with an independent method-local
   parameter and a plain interface key. Reject the indexed method argument
   at instantiation. An unrestricted ordinary identity function accepts that
   same indexed value.
7. Check `Pass<E>` and `Pass<Unit>` in two otherwise equivalent generic
   producers whose backing interface omits the effect parameter. Both
   lower to ordinary calls. Only the producer using `Pass<E>` restricts
   `E`. Require the independent producer check to reject omitted or
   altered pre-erasure facts, including a key introduced by a filled hole.
8. Admit symbolic Effect Core for a chain of generic calls that forwards
   a trace concatenated with itself at each step. Verify the ordinary result
   within the runtime budget and exhaustion before a canonical expansion
   exceeds a short runtime type-work budget.

[design]: ../design/DN-0074-algebraic-indices-laws-and-program-calculation.md#delivery-and-verification
[laws]: ../design/DN-0059-compositional-contracts-and-evidence.md#propositions-laws-and-their-justification
[verified-modules]: ../decisions/AD-0019-verified-core-modules-and-incremental-cache.md
[syntax]: ../../spec/syntax.md#grammar
[resolution]: ../../spec/name-resolution.md#public-private-and-opaque-declarations
[kinds]: ../../spec/static-semantics.md#kinds-monotypes-and-schemes
[closure]: ../../spec/static-semantics.md#inference-and-rank-1-restrictions
[holes]: ../../spec/static-semantics.md#named-source-holes
[work]: ../../spec/static-semantics.md#failure-ownership-and-constraint-resources
[validation]: ../../spec/elaboration.md#validation-boundary
[runtime-instantiation]: ../../spec/dynamic-semantics.md#type-instantiation-and-erasure
[artifact-profile]: ../tools/ash.md#explicit-core-artifacts
