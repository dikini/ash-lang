# Static Semantics

Ash has `Int`, `Bool`, `Unit`, `String`, `Bytes`, rigid type variables, structural tuples,
parameterized nominal algebraic data types, unary functions, and effect rows. A
tuple contains at least two element types. A function has a value domain and a
computation codomain `A ! epsilon` with an optional phase contract, where `A`
is a value type and `epsilon` is an effect row. Qualified value types additionally
retain use permissions and lexical support. Source kinds contain `Type`,
`Scope`, `EffectRow`, `Trace`, `Dimension`, and right-associative function kinds, subject to the binder
restrictions below.

Type equality is one shared rule. `Int`, `Bool`, `Unit`, `String` and `Bytes` equal themselves;
tuples, term functions and their computation codomains, and unary type
applications compare structurally; type
variables compare by binder identity; nominal constructors compare by stable
declaration identity. Equal spelling or constructor shape does not make two
nominal declarations equal. Qualified types compare their underlying shape,
permissions and canonical retained-support bound exactly. Computation codomains
compare their value type, operation row and canonical phase contract, including
apartness. An empty operation row does not erase a nonempty phase contract.
The outer value-restriction relation described below is distinct from equality;
it introduces no structural subtyping of domains, results, rows or contracts.
Interface requirements are constraints rather than monotypes. They do not
participate in monotype equality or ordinary unification. Effect rows are computation requirements rather than interface
requirements and never select implementation evidence.

The typing environment `GAMMA` maps resolved `BinderId` identities to rank-1
constrained schemes. Interface methods do not have binder identities. The
immutable method registry `MU` instead maps each resolved `MethodId` to its
owning `InterfaceId`, ordered interface parameters, optional determinant
positions, ordered method-local parameters, declared method value type,
declaration order, and provenance. A constrained scheme has these fields.

```text
ConstrainedScheme =
    ordered outer (TypeVariableId, Kind) parameters
    ordered parameter positions requiring index-free arguments
    ordered interface requirements
    source value type
```

The outer parameters quantify only the value type and the types within the
requirements. Looking up a scheme replaces every quantified parameter with a
fresh inference variable of the same fixed kind, instantiates the value type,
and creates one evidence obligation for each requirement in source order. A
scheme with no requirements has the ordinary `forall parameters. type`
behavior. Rigid variables from annotations never unify with a different type.

One registry method has a distinct method scheme under its owning interface
parameter vector:

```text
MethodScheme = forall method_parameters. method_value_type
```

The interface parameters remain free relative to this scheme and are owned by
the enclosing interface. A method scheme never enters `GAMMA`, and no source
occurrence can name it without instantiating every method parameter.

The immutable effect registry `PHI` maps every accessible `EffectId` to its
ordered fixed-kinded parameters, ordered operations, visibility, and
provenance. Each operation record contains its stable `OperationId`, spelling,
and one value-function type. Ordinary operation signatures are pure; the bounded
sealed-native signatures may retain checked phase contracts with empty original
operation rows. `PHI` authenticates operation typing; it is
not a provider environment or handler registry.

The judgment `GAMMA |- expression ⇒ A ! epsilon` synthesizes a value type and
effect row, while `GAMMA |- expression ⇐ A ! epsilon` checks an expression
against an expected computation type.
These judgments also consult the fixed method registry `MU` and record pending
requirements on the exact constrained-term occurrences that create them. The
ordinary rules omit `MU`, `PHI`, and that structural output. The interface
section defines the distinct method-occurrence rule, and the selection section
defines how a definition closes the pending requirements.

## Kinds, monotypes, and schemes

Four environments determine value-type kinds, and `PHI` determines effect
instance formation:

- `DELTA` maps every in-scope resolved `TypeVariableId` to exactly one declared
  kind;
- `OMEGA` maps every live `InferenceVariableId` to exactly one fixed kind;
- `XI` maps every accessible `NominalTypeId` to its constructor kind; and
- `IOTA` maps every accessible `InterfaceId` to its nonempty ordered canonical
  parameter records and optional ordered determinant positions.

An ordinary value nominal declared with ordered parameter kinds `kind_1`
through `kind_n` has the constructor kind obtained by the right fold
`kind_1 -> ... -> kind_n -> Type`. A constructorless lexical Scope nominal
instead has kind `Scope`. The declaration's ordered parameter records
are authoritative; any retained nominal-kind cache must equal this derivation.
Imported nominal and interface kinds come from authenticated body-free summary
facts and retain their defining identities.

A `newtype` representation is one monotype template under its declaration's
ordered parameter environment. The fully applied template must synthesize
`Type`; this check adds no kind inference or higher-rank representation. A
representation may contain primitives, parameters, structural tuples,
functions with computation codomains, ordinary nominals, and other `newtype`
nominals under the ordinary scope and kind rules. Kinding a computation
codomain checks every nested effect instance, including effect arguments that
contain a `newtype` identity.

After every module-level ordinary constructor payload and `newtype` representation
is kind-correct, static nominal admission constructs the directed
graph whose vertices are the module-level `newtype` declarations and whose edges
are `newtype` identities occurring anywhere in another representation. The directed graph containing only `newtype` representation edges must be acyclic.
Traversal follows declaration and structural type order; the first closing edge
owns `newtype.recursive-representation`. Its primary label identifies the
rejected representation occurrence, and its related labels identify the
declarations that complete the cycle. An ordinary data declaration ends this
graph traversal even if its payload refers back to the originating `newtype`.

A local `newtype` uses the same representation-kind check under its own
parameters and enclosing lexical type parameters. Its nominal kind depends
only on its declared parameter vector. Sequential scope rules out self and
forward representation references, so local declarations add no cycle pass.

The total synthesis judgment
`DELTA; OMEGA; XI |- monotype => kind` assigns a kind to every well-formed
monotype. `PHI` is an ambient input used when synthesis reaches a computation
codomain; the ordinary judgment omits it. `all_type` means that each listed
monotype synthesizes `Type` under the supplied environments. The last two rules
are owning checks: ordinary value positions require `Type`, while an interface
constraint requires one complete argument per declared interface parameter and
the corresponding kind at every position. Arity is checked before any
positional kind.

```sequent
family kind-synthesis:
  K-Primitive :=
    primitive in {Int, Bool, Unit, String, Bytes}
    ===>
    DELTA; OMEGA; XI |- primitive => Type

  K-Variable :=
    DELTA(variable) = kind
    ===>
    DELTA; OMEGA; XI |- variable => kind

  K-Inference :=
    OMEGA(inference) = kind
    ===>
    DELTA; OMEGA; XI |- inference => kind

  K-Nominal :=
    XI(nominal) = kind
    ===>
    DELTA; OMEGA; XI |- nominal => kind

  K-Application :=
    DELTA; OMEGA; XI |- function_type => argument_kind -> result_kind
    DELTA; OMEGA; XI |- argument_type => argument_kind
    ===>
    DELTA; OMEGA; XI |- Apply(function_type, argument_type) => result_kind

  K-Tuple :=
    all_type(DELTA, OMEGA, XI, elements)
    ===>
    DELTA; OMEGA; XI |- Tuple(elements) => Type

  K-Function :=
    DELTA; OMEGA; XI |- domain => Type
    DELTA; OMEGA; XI; PHI |- codomain computation ok
    ===>
    DELTA; OMEGA; XI |- Function(domain, codomain) => Type

  K-Qualified :=
    DELTA; OMEGA; XI |- shape => Type
    usage in {Unrestricted, Affine, Linear}
    support formed under the in-scope parameter, nominal and evidence facts
    ===>
    DELTA; OMEGA; XI |- Qualified(shape, usage, support) => Type

  K-Value-Type :=
    DELTA; OMEGA; XI |- monotype => Type
    ===>
    DELTA; OMEGA; XI |- value monotype ok

  K-Interface-Argument :=
    IOTA(interface) = (parameters, determination)
    length(arguments) = length(parameters)
    for each corresponding (argument_i, parameter_i),
      DELTA; OMEGA; XI |- argument_i => kind(parameter_i)
    ===>
    DELTA; OMEGA; XI; IOTA |- constraint Interface(arguments) ok
```

In `K-Qualified`, a Scope atom must synthesize `Scope`. A type-support
projection refers to an in-scope ordinary type parameter, and an evidence-support
projection refers to its exact checked requirement. Unknown support facts do not
establish an empty bound. This is type formation; introduction and use additionally
establish the permission, support and phase obligations below.

An unsaturated nominal constructor synthesizes its derived function kind. A
partial application synthesizes its residual kind. Either form is valid when
the owning rule accepts that kind. Resolution represents an ordinary named
application as repeated unary `Apply(function_type, argument_type)` nodes,
folded from left to right. Equality, substitution, unification, occurs checks,
implementation matching, summary authentication, and validation use this
structural and injective form. Both the function and argument are immediate
strict subterms of an application.

Constructor payloads, global and method value types, pattern and term-binder
types, source expression types, entry results, and ordinary Core value
annotations use `K-Value-Type`. Requirements, method obligations,
implementation heads and prerequisites, and evidence goals use
`K-Interface-Argument`. An interface constraint has no monotype kind of its
own. An interface parameter without an annotation has kind `Type`, which
recovers the predecessor behavior at that argument position.

A scheme is distinct from a monotype and has no ordinary kind. It has the form
`forall (A_1 : kind_1) ... (A_n : kind_n). body`, with distinct binders and a
body accepted by `K-Value-Type` under the extended `DELTA`. A scheme cannot
occur as a type-application argument, tuple element, term-function domain or
codomain, term-binder type, or any other source monotype. A method scheme
remains separate in `MU`; the elaboration specification defines its sole
authenticated compiler-generated Core evidence position.

`EffectRow` is valid as a complete global or eligible generalized-local kind.
Resource-family metadata preserves its ordered Type/Row argument kinds.
`EffectRow` cannot occur within a written function-kind annotation. Ordinary
nominal, interface, implementation, effect and method parameter lists admit
Scope indices alongside their ordinary kinds; this does not add general
EffectRow arguments to these declarations. A row tail must resolve to an in-scope
`EffectRow` binder. A row variable cannot occur in an ordinary value position,
ordinary nominal, interface or effect argument, or pattern.

`Scope` is an index kind, not a value type or a resource kind. A Scope variable
or lexical Scope nominal may occur as a positional Scope argument and in support
or phase metadata; it cannot occupy an ordinary value position. Flexible Scope
indices created by inference must resolve consistently before publication.
Neither a Scope kind nor a lexical name establishes live authority.

Every omitted declaration kind annotation and every binder introduced by an
omitted implementation binder list is fixed to `Type`. An omitted global list
discovers ordinary free type variables and effect-row-tail variables in their
shared first-occurrence order. A name occurring only in ordinary type positions
has kind `Type`; one occurring only as an effect-row tail has kind `EffectRow`;
using the same name in both roles is invalid. Ash does not infer a function
kind from use. This is the current phase-dependent language constraint, not a
commitment against a later bounded declaration-local inference rule.

### Algebraic indices

`Trace` and `Dimension` are fixed kinds. A module-level `index event`
declares a trace atom. A module-level `index unit` declares a dimension atom.
An index argument can refer to an explicitly declared binder of its kind.
Ordinary type constructors take these arguments according to their declared
parameter kinds. Value positions continue to require `Type`.

A trace is an ordered sequence of event identities and trace variables.
A trace literal contains event names, and `[]` is the empty sequence.
Concatenation with `++` appends the right sequence to the left sequence.
Canonical equality preserves order and multiplicity.

A dimension maps unit identities and dimension variables to nonzero integer
exponents. `1` has an empty map. Multiplication adds exponents and division
subtracts the right exponents from the left. Normalization removes zero
terms. Equality compares the resulting maps.

Normalize type arguments after substitution, and compare the normalized
forms. An explicit global index binder must occur in the normalized
signature. The result of an ordinary constructor preserves every declared
owner parameter, including a parameter absent from its payload.

Inference first applies known substitutions. When normalized forms differ,
trace solving cancels a common prefix and suffix of identical resolved
atoms. It can solve a remaining single inference-variable occurrence
against a sequence containing no inference variables. Dimension solving
subtracts exponent maps and can solve a remaining single inference variable
with coefficient `1` or `-1`. Solutions satisfy the variable's kind, scope
and occurs check.

Keep unresolved equations at their source origins during inference.
Monomorphic bindings can retain their variables. Generalization discharges
every equation involving a variable it would quantify, and publication
requires every remaining equation to be discharged. A resolved unequal pair
fails conversion. A remaining open equation reports both normalized sides.
An otherwise unsolved index variable follows ordinary ambiguity checking.
Substitution, normalization and solving charge the cumulative structural work
budget, including the storage required to materialize canonical forms.

### Index-free scheme arguments

Every positional argument of a complete interface application or effect
instance, and every method-local actual argument, must be index-free after
substitution. This includes dependent arguments, nested types and effect rows,
and keys used inside a body. An index-free argument contains neither an
algebraic index term nor a subterm whose kind contains `Trace` or
`Dimension`. Checking a nominal argument examines its applied type and kind
without entering the nominal representation.

An ordinary polymorphic scheme restricts a parameter when its body or
signature uses that parameter in an index-free position. Instantiating a
restricted position propagates the restriction to any rigid parameters in
the substituted argument. An inference variable carries this obligation
until its type is determined. Close the obligations before publication and
compute the least set of restrictions across local and mutually dependent
schemes. An unrestricted position accepts any well-kinded actual argument.

### Value usage permissions

Every module nominal declaration has fixed value usage: unrestricted by default,
affine with `affine`, or linear with `linear`. This metadata changes neither
the nominal identity nor its kind. It survives opaque and hidden imports.
The permissions are:

| Usage | Omission | Repeated use |
| --- | --- | --- |
| Unrestricted | Permitted | Permitted |
| Affine | Permitted | Forbidden |
| Linear | Forbidden | Forbidden |

Primitive values and closed ordinary function code are unrestricted. A tuple
supports a permission exactly when all fields support it. A fully applied
nominal uses its declaration's permissions; these are not inferred from its
payload. Every constructor payload and newtype representation must support all
permissions promised by its declaration. Thus an unrestricted wrapper cannot
contain a linear or affine field; a linear wrapper may contain unrestricted
fields. Matching consumes the wrapper and checks its fields under their own
types. A linear wrapper with unrestricted fields can therefore be explicitly
destructured and those fields omitted.

Current type parameters have unrestricted permission contracts. An application
cannot supply a restricted nominal or restricted structural product as a type
argument. This also applies to inferred instantiation and higher-kinded
arguments. A concrete method signature may mention restricted nominals while
quantifying unrestricted service parameters. Function argument and result
permissions do not restrict the function code value itself.

Use checking accounts for resolved binder identities on every normal syntactic
path. Passing, returning, storing or matching a variable counts as its use.
Sequence adds demands; alternatives take their minimum and maximum. Counts
saturate at two, representing more than one use. An absent binder has demand
`[0,0]`; a variable occurrence has demand `[1,1]`. Repeated child edges count
separately even when they share one Core node. Function parameters, sequential
bindings and pattern binders discharge their own obligations. A linear binding
requires minimum and maximum both one; an affine binding requires maximum at
most one. A wildcard cannot discard a linear value.

The following rules define the demand operations and the check at a binding.
Here `d(e,x) = [l,h]` summarizes occurrences of binder `x`, and `sat(n)` is
`min(n,2)`. An ordinary typing derivation remains required in every case.

```sequent
family value-use:
  U-Sequence :=
    d(e_1,x) = [l_1,h_1]
    d(e_2,x) = [l_2,h_2]
    ===>
    d(sequence(e_1,e_2),x) = [sat(l_1+l_2),sat(h_1+h_2)]

  U-Alternative :=
    d(e_1,x) = [l_1,h_1]
    d(e_2,x) = [l_2,h_2]
    ===>
    d(alternative(e_1,e_2),x) = [min(l_1,l_2),max(h_1,h_2)]

  U-Binding :=
    d(body,x) = [l,h]
    usage(A) permits omission or l = 1
    usage(A) permits repeated use or h <= 1
    ===>
    x : A satisfies its use obligation in body
```

Function bodies check latent use separately from transferring actual captures
at closure creation, as described below. Polymorphic abstractions and recursive
closures do not admit unsupported restricted captures. The permissions of a
`forall` value follow its body value type. Restricted global values and
restricted recursive values are not admitted; functions may accept and return
restricted values explicitly. Local nominal declarations remain unrestricted,
and generated restricted nominal declarations are not admitted.

A checking graph containing restricted nominal or actual qualified/Scope facts
uses the bounded ordinary-control subset. Managed construction preserves actual
fields and captures checked by that judgment.

Local declaration, binder, capture and instantiation checks complete before
module-summary publication. The complete graph's control admission is checked
at source-owned linked-program typing, after composing checked modules and
before independent Core validation. Core independently repeats both judgments.
An opaque importer does not reconstruct dependency source bodies to perform
its local checks. These are value-use rules: transferring a value
does not establish eventual callback invocation, physical release, allocation
freshness or native ownership. The qualified judgment below additionally checks
lexical support and authority.

### Qualified values and lexical authority

A qualified value type records an ordinary shape, use permission and retained
lexical support. `linear (A -> B) @ {S}` qualifies the callable value;
`(linear A) -> B` instead restricts its argument. A bare function arrow
specifies unrestricted code. A support-only qualification preserves its
underlying permission. An unannotated closure derives its permission from its
actual captured values, evidence and backing. Introducing the closure transfers
each restricted captured field once. Checking the latent body is a separate judgment:
it checks argument and local use on every normal invocation. A closed reusable
function may therefore accept and consume a fresh linear argument on each call.

An annotation may remove inferred permissions or widen retained support. It
cannot permit duplication or omission that the actual value forbids, erase
support, change the underlying shape, or change a callable's operation row or
phase contract. This restriction applies only to the qualified value boundary;
qualifications nested inside its shape remain invariant. Unresolved Scope-index
comparisons are checked after ordinary shape inference resolves their indices;
unresolved or invalid comparisons reject before publication. Generic type parameters do not acquire a restricted-value
permission contract by instantiation.

Retained support is distinct from the Scope names appearing anywhere in a type,
operation row, computation contract, evidence or executable code metadata. Even
an unrestricted value may retain support. Conversely, closed code may name a
Scope in a latent parameter, result or phase contract without retaining a supported field. All such names
must be in lexical scope. Nominal support templates and selected evidence retain
their actual dependency information across opaque imports; missing information
cannot establish an empty support bound. Free code names include erased type
actuals and local declaration representations, even when the runtime value has
empty retained support. Locally bound names are checked in their own scope.
The bounded callable judgment requires free Scope, type and row dependencies
from actual captured value types, selected evidence and latent code metadata
to be represented in the full stored callable type, including its requirements
and phase contract. Names bound inside the code are excluded from this free
dependency check. Unresolved dependency coverage refuses admission. This check
does not add retained support merely because a name occurs in code or a type.
For a captured unrestricted generic value of type `A`, inferred callable support
retains `support(A)`. A written empty support bound still refuses that capture.
A support projection is not a full occurrence of `A`: substituting an actual
type can expose latent Scope names absent from its retained support. The stored
callable must retain each free captured type parameter as a full type occurrence,
such as an ordinary domain, result or nominal actual; a locally bound occurrence
does not cover an outer free parameter. The existing unrestricted Type formal
does not admit a linear or affine actual through this rule. Unsupported symbolic
evidence and unsupported recursive or type-abstraction capture cases remain
refused.
Explicit qualifications in an implementation candidate's head or declared
prerequisite arguments are not admitted by this bounded checker. Ordinary
nominal and generic candidate heads remain available. Qualified method types
and instantiated ordinary requirements retain their own checking rules; this
restriction does not erase their metadata or admit additional head overlap.
The bounded checker refuses lexical nominal dependencies whose free Scope names
cannot be recovered from authenticated actuals or support.

The phase context maps Scope identities to `Unissued`, `Live` or `Closed`.
`state {S: Live -> Closed}` records a callable precondition and its normal-return
postcondition. `Live -> Live` remains a live-authority precondition, including
when the operation row is empty. Transitions are monotone in the order
`Unissued < Live < Closed`; a closed activation cannot become live or unissued
again. Unmentioned scopes are unchanged. Bodies compose phase changes in
execution order; alternatives must agree on outgoing phases.
Writing endpoints does not prove that a body implements them. The body judgment
also records required apartness between Scope actuals. Substitution rechecks
phase collisions and apartness; different formal names supply no apartness
proof. In this bounded formation rule, a changing Scope must be apart from
every other Scope named in the full callable contract: domain, result, rows,
requirements, selected evidence, retained support and free code metadata.
Equal or proven-equal Scope atoms remain one atom. Unknown type/evidence
projections cannot prove this apartness and reject where it is required;
identity use may propagate the support-validity premise of an ordinary input.
A successful ordinary call establishes validity of its authenticated declared
result after checking its argument, lexical dependencies, phase contract and
held frame. Type-parameter support remains symbolic; concrete result scopes
must already be live in the poststate. Neither a widened annotation nor a type
parameter alone establishes this validity premise or empty support. The premise
grants no additional use permission or apartness. A successful changing transition
invalidates earlier symbolic validity facts; alternatives retain only facts
established on every arm.
Unresolved Scope and evidence projections remain unavailable to this bounded
judgment.
The operation row describes required operations, not their execution order or
their implementation's authority.

Every safe read, move, projection, capture, argument transfer, invocation or
return of a supported value requires its support to be live. Early close changes
the phase while leaving the lexical name visible. An unused unrestricted value
may become inert after close and be omitted. A value already evaluated for a
pending application or aggregate remains protected until that operation consumes
it. In particular, argument evaluation preserves the evaluated callee's support.
The latent body receives validity premises for its actual captured fields and
ordinary argument. Every invocation must recheck the stored support in its
current phase context; creation-time validity does not revive retired support.
An identity phase contract may still require concrete retained or argument
support to be live. Such entry premises must remain live at normal return
unless the declared contract explicitly changes their phase. They do not change
the stored phase contract, copy arbitrary ambient validity facts, or authorize
an undeclared close.
A consuming call transfers captured fields into its body; active storage backing
and required outside linear completion remain valid through the call and any
retirement it performs.

`scope<S> { body }` introduces a constructorless lexical identity of kind
`Scope`, initially `Unissued`. It creates no owner value or live authority.
Acquisition through an admitted contract changes it to `Live`; release changes
it to `Closed`. Exit permits only `Unissued` or `Closed`. Neither the result nor
its complete type, requirements, evidence or retained roots may export this
lexical identity. Exiting an inner scope preserves actual changes to outer
phases. An ordinary local newtype introduces no authority.

Generated payload constructors retain the live preconditions of their actual
payload support. A closed constructor callable remains unrestricted even when
its domain is linear. Packing and unpacking transfer actual fields; neither
issues authority. An ordinary linear nominal over unrestricted Address fields
therefore proves use of the wrapper, not native ownership or release.
An ordinary pending wrapper may contain both authority and an actual linear
callable that needs a supported view and takes/returns that authority. Settlement
unpacks and invokes the callable before reconstructing a ready-to-close value.
A phantom state label or omission of that invocation does not establish this
completion protocol. No wrapper name receives special typing or execution rules.

This bounded judgment admits ordinary sequential functions, managed construction
and exact authenticated native boundaries whose Scope arguments and contracts
remain in the ordinary types. Unsupported restricted captures in type abstractions, recursive closures
or evidence remain refused. These rules establish normal-path use and validity;
they do not establish exception, cancellation, abort or suspension cleanup,
concurrent replay, owning stack cloning or rollback.

### Computation types and effect rows

An effect instance is one stable `EffectId` plus a complete ordered vector of
type arguments. Its arguments must match the declaration's arity and positional
kinds. Two instances are equal only when their identities and all zonked
arguments are structurally equal. An effect row is an unordered idempotent set
of exact instances with at most one open tail. Source order does not affect row
equality or operation order. Rendering orders known members canonically by exact
identity and structural arguments; that presentation order has no semantic
effect.

An interface-backed effect declares a complete application in its `uses`
clause. Check its argument kinds in the scope of the row parameters and the
two distinct installation parameters `H` and `A`, both of kind `Type`. The
backing methods have no method-local type parameters. After substituting the
application arguments, each method has shape `(H, P) -> A` or
`(H, P, Q -> A) -> A`. The method shape records whether the operation is
abortive or resumable, respectively.

The following rules form effect instances, rows, and computation types.
`distinct_exact` compares the resolved identity and all zonked arguments.
`lacks(R)` is the set of instances known absent from the row variable `R`.

```sequent
family effect-row-formation:
  WF-Effect-Instance :=
    PHI(effect) = parameters, operations, visibility, provenance
    length(arguments) = length(parameters)
    for each corresponding (argument_i, parameter_i),
      DELTA; OMEGA; XI |- argument_i => kind(parameter_i)
    ===>
    DELTA; OMEGA; XI; PHI |- effect<arguments> instance ok

  WF-Closed-Effect-Row :=
    for each member_i,
      DELTA; OMEGA; XI; PHI |- member_i instance ok
    distinct_exact(members)
    ===>
    DELTA; OMEGA; XI; PHI |- { members } row ok

  WF-Open-Effect-Row :=
    DELTA(row_variable) = EffectRow
    for each member_i,
      DELTA; OMEGA; XI; PHI |- member_i instance ok
    distinct_exact(members)
    members subset-of lacks(row_variable)
    ===>
    DELTA; OMEGA; XI; PHI |- { members | row_variable } row ok

  WF-Computation :=
    DELTA; OMEGA; XI |- value_type => Type
    DELTA; OMEGA; XI; PHI |- effects row ok
    ===>
    DELTA; OMEGA; XI; PHI |- value_type ! effects computation ok
```

`WF-Effect-Instance` checks arity before positional kinds. The row rules reject
a repeated written member as `effect.duplicate`, even though inferred row
operations coalesce equal members. `WF-Open-Effect-Row` records that every
written known member is absent from its tail. `WF-Computation` keeps rows out of
ordinary value positions.

Row equality ignores known-member order and multiplicity after inference. Open
rows are equal only when their known sets, tail identity, and accumulated lacks
facts are equal after substitution. Type substitution descends through every
effect argument. Row substitution replaces a tail only with a row of kind
`EffectRow`, unions the replacement's known members with the enclosing known
members, and preserves all accumulated lacks facts. It rejects an occurs check
or any replacement containing an instance forbidden by those facts.

Row unification is kind-preserving first-order unification: it succeeds exactly
when a substitution makes both rows equal without violating an occurs check or
lacks fact. It aligns known members by exact instance identity and structurally
unifies their arguments. It never equates distinct effect identities or invents
a lacks fact.

Write `epsilon_1 union epsilon_2` for partial inferred union. It coalesces equal
known members. It succeeds for closed rows, and may retain one open tail only
when substitution has made the tails identical or closed the other tail and
every added known member is already absent from the retained tail. Two distinct
unsolved tails, or a member not known absent from a retained tail, produce
`effect.row-union-ambiguous`. An expected row may supply an existing lacks fact;
union never strengthens a tail merely to make the operation succeed. Schemes
retain no qualified row-union or membership constraints.

Effect weakening permits a computation inferred as `A ! epsilon_1` to check as
`A ! epsilon_2` when every requirement of `epsilon_1` is present in
`epsilon_2` under the same tail constraints. Synthesis retains the least row
established by the expression rules; weakening applies only while checking
against an expected computation. Exact removal
`epsilon remove E` removes only an explicitly established exact instance. Thus
`{E | R} remove E = {| R}`; removing a different instance from a closed row is
missing, and searching an unconstrained open tail is ambiguous. No rule removes
an effect by spelling or API shape. Rows have no semantic order or
multiplicity, effect subtyping or masking, or implicit removal. Weakening is a
checking relation; it does not change a synthesized least row.

Source value-function arrows introduce no implicit allocation requirement.
Each computation codomain retains its written or inferred row, including nested
arrows. A written row attaches only to its own codomain. Ordinary construction
adds no requirement. Primitive operations retain their actual complete
rows; Core has no implicit defaults.

The executable tests
`closed_rows_are_unordered_idempotent_exact_instance_sets`,
`substitution_reaches_exact_arguments_and_preserves_row_lacks`,
`open_row_union_requires_an_existing_lacks_fact`, and
`exact_removal_does_not_remove_another_instance_or_search_an_unknown_tail`
check the row algebra. `row_inference_unifies_exact_members_and_rejects_occurs`
checks row unification and its occurs check.

The executable test
`static_semantics_kind_synthesis_and_interface_argument_are_executable` checks
a higher-kinded interface argument, higher-kinded globals, and ordinary
execution:

```ash
type Option<A> =
    None
    | Some(A)

interface Transform<F : Type -> Type> {
    transform : (Int -> Int, F<Int>) -> F<Int>
}

impl Transform<Option> {
    transform (function, None) = None
    transform (function, Some(value)) = Some(function(value))
}

increment : Int -> Int
increment value = value + 1

apply_transform<F : Type -> Type> : (Int -> Int, F<Int>) -> F<Int> where Transform<F>
apply_transform pair = transform pair

fn relay<F : Type -> Type, A>(value : F<A>) -> F<A> {
    value
}

main : Unit -> (Option<Int>, Bool, Unit)
main () = (relay(apply_transform((increment, Some(41)))), true, ())
```

Kind failures retain structured expected and found kinds and the causal source
site. The following three executable examples distinguish the owning rules.
The unsaturated constructor in a value type is `kind.expected-type`:

```ash
type Option<A> =
    None
    | Some(A)

bad : Unit -> Option
bad () = None

main : Unit -> Unit
main () = ()
```

The implicit `F` binder is fixed to `Type`, so applying it is
`kind.not-applicable` rather than an invitation to infer a function kind:

```ash
legacy : F<Int> -> Unit
legacy value = ()

main : Unit -> Unit
main () = ()
```

The final example passes `Int` to an interface parameter declared with kind
`Type -> Type`, so it is `kind.argument`:

```ash
interface Higher<F : Type -> Type> {
    higher : F<Int> -> Unit
}

bad : Unit -> Unit where Higher<Int>
bad value = value

main : Unit -> Unit
main () = ()
```

### Local interface-backed requests and handlers

A request contributes its exact effect instance. The resolved backing method
checks the payload. A resumable operation gives the request its reply type
and receives the continuation. An abortive operation checks the source result
in context and skips the continuation at runtime.

An exact handler selector chooses known requirements by resolved identity and
arguments. A predicate selects from exact body requirements by backing method
and any specified payload type. These include checked call keys and the keys
forwarded by nested installations. For a payload that depends on the
installation, check it at the handler and answer types supplied by the runner.
Each predicate selects one matching known instance or covers an explicit group
through a shared slot. Reject missing, ambiguous, or duplicate selections.
The runner domain determines whether an exact list shares one slot or supplies
each instance a separate slot.

The handler discharges the selected requirements from the body. A plain runner
has type `((H, T -> A) -> A) -> B` for one slot. The continuation-taking form
adds a first parameter `B -> A` and returns `A`. It forwards a known residual
custom requirement to the nearest enclosing installation that selects it.
A nested installation contributes only its forwarded requirements to enclosing
predicates. The runner expression is in the surrounding handler scope.
Ordinary checks govern generated calls, captures, and implementation evidence.

### Fixed effectful callable signatures

A fixed clause on an equational signature gives one handler type per known
interface-backed requirement of the outer arrow and one common answer type.
The source scheme retains its row. The ordinary entry takes the handler slots
in clause order, the source argument, and the success continuation. Its type
retains the direct-style requirements of the outer arrow.

Publication retains the source scheme, the checked ordinary entry scheme, and
the ordered exact keys. When the installed candidates require disambiguation,
apply the call's ordinary instantiation to the published keys, including row
variables inside type arguments, before looking up their handlers. A reachable
predicate can select an instance different from an enclosing exact key.
The source argument and result types can establish the call's key in that
case. The owning closure's existing interface determination can establish
a key for either an exact selector or a predicate. Equal keys after
instantiation retain separate slots. The ordinary usage rules check each
use of the shared value. A fixed callable
can also be formed as an ordinary value with its lowered callable type.

### Row lifting for existing expression rules

The expression rules below use one row-lifting convention where they retain a
predecessor judgment without an explicit row. Variable lookup, code-only
constructor and intrinsic values, literals and ordinary storage construction add
no computation requirement. Tuples, nominal values, buffers, unbounded integers
and function environments retain the partial union of their evaluated children's
rows. Arithmetic and the canonical integer split add no allocation requirement.
Erased newtype conversions add no storage wrapper. Strict-child rows accumulate
in the existing left-to-right checking order.

A match has the scrutinee row unioned with every arm-body row. A block has every
initializer row unioned with its remainder row. A checking judgment also
requires the synthesized row to weaken to the expected row. The value-type,
pattern, coverage, and interface-obligation premises remain unchanged.

Thus every later displayed `GAMMA |- e ⇒ A` abbreviates
`GAMMA |- e ⇒ A ! effects(e)`, and every `GAMMA |- e ⇐ A` abbreviates checking
against the computation expected at that site. The convention does not apply to
application or primitive operation request; their row equations are
stated explicitly. Partial union failure is
`effect.row-union-ambiguous`. Union records requirements and does not license
evaluation reordering.

## Named source holes

A named hole contributes an obligation at a checked expected computation type
with a closed effect row. It may be the complete body or final block expression
of an equational global, an operational global, or an implementation method
equation, including nested blocks and the body of an authored `scope`
expression. Polymorphic globals and implementation methods parameterized over
ordinary `Type` variables are admitted when the hole's expected type has no
higher-rank `forall`, rigid index atom, open row tail, scope variable, support
parameter, or unresolved inference variable; open index equations at a hole
reject with `type.synthesis-open-index`. Equations with fixed
handler clauses perform continuation lowering before this boundary and are
outside the admitted hole positions. The ordinary checking context supplies
the expected value type, effect requirements, scoped evidence and in-scope
bindings. The hole label binds no name. Candidate checking includes the
enclosing definition's use, support and authority obligations. The candidate
can use local types and scopes visible at the hole. Local `newtype`
declarations and `scope` expressions require authored source coordinates
and are outside the candidate form. An unresolved hole prevents publication
of the module.

## Propositions and laws

Logical terms can use `Unit`, `Bool`, mathematical `Int`, ordered tuples,
and unrestricted module data types whose instantiated fields have admitted
sorts. A nominal sort retains its defining identity and type arguments.
Admission of an imported opaque nominal uses authenticated facts about its
defining constructor family. Ordinary visibility governs constructor use.
A recursive data case must use the same type application on each cycle.
The logical values of a recursive sort are finite constructor trees.
Acyclic sharing preserves finiteness. Constructor-guarded recursive
initialization alone does not establish a finite value.
Bindings, constructor and tuple fields, and matching preserve checked
finiteness along a normal path.

A logical match uses visible constructors and covers its subject.
Equality requires two terms of the same sort. Integer order requires
`Int` operands. Canonical integer addition and multiplication by a
literal use the corresponding mathematical operations. Determine
primitive interpretation from resolved operation and selected evidence.

A law declaration names a proposition parameterized by types, values,
and operations of fixed arity over logical sorts. Universal binders range
over admitted logical values. A check introduces fresh arbitrary values
for those binders. A scoped universal premise can supply an instance when
bounded matching identifies known Unit, Bool, or Int values of the declared
sorts. Repeated occurrences agree on each value, and the instance retains
the assumption identity of its premise. Law specialization substitutes the
exact resolved argument and operation identities. Apply an operation
parameter at its declared arity. It needs an admitted total interpretation.

Admit a separately checked total definition over first-order sorts with an
empty effect row. Its ordinary body can use exhaustive matches, immutable
bindings, direct calls to checked total definitions, and canonical integer
addition, multiplication by a literal and integer split. Check exact local
dependencies on demand before their callers, independent of source order.
A written precondition must hold for all admitted inputs before interpreting
the callable as total. Check primitive operations by their resolved identity.
Interpret a match in source arm order. When a symbolic input leaves an
earlier arm undecidable, the checker can retain the exact total application
for reasoning that uses its operation and argument identities.
Direct recursion follows a proper constructor subterm of one fixed data
argument. Matching and immutable bindings preserve the subterm's origin.
The initial argument is a finite logical value.

A declaration makes a proposition available for specialization. A proposition
operand written `law Name<T>(args)` specializes the resolved declaration and
expands its statement, preserving the binders in the specialized formula.
Check argument sorts and selected operations before expansion. A cycle in
the proposition reference dependencies prevents checking.
A successful named proof makes its instance available as a premise.
A named `unsafe assume` supplies an explicit assumed instance. A derivation
records the named premise it uses and the defining identities of any
assumptions it depends on. A qualified reference to a public law or proof
retains the defining identity and primitive interpretations.
An open instance prevents publication. The compiler charges bounded
logical work and reports exhaustion separately.

For a concrete implementation, specialize
each interface law with the implementation's type arguments and its checked
method definitions. The law operation requires the argument and result
sorts of the exact checked method scheme after implementation-head
substitution, with an empty effect row and no phase transition. The
current checked method fragment uses a single
exhaustive equation over admitted logical argument and result sorts and
requires a logical interpretation for its exact ordinary selections.
Check the requirements after ordinary method typing and before publishing
the implementation. A pending guarantee cannot justify its own admission.
An admitted operation contributes its logical interpretation when ordinary
checking selects its exact implementation method and satisfies its
prerequisites. A monomorphic `Int -> Int` method that delegates its whole
argument directly to one checked `Int -> Int` prerequisite method can
carry a conditional identity witness. The conditional witness identifies
the prerequisite slot, complete application, method, and law instance.
A caller can use the identity only with the corresponding witness on that
exact selected child. Any assumptions from the child's witness reach the
caller's derived proof. Evaluating the delegated method in a proof uses
the child's checked operation body independently of the identity witness.
A named law proof that uses such an operation records both the outer
method and the exact selected child's definition identity. Reuse requires
both identities to agree.

A checked abstract requirement identifies the method and law instance
available to its callable. When a ground scalar law gives the result of a
direct call on a known input, a checked postcondition can depend on that
instance. A subsequent caller can use the postcondition with the witness
from its exact selected implementation and method. The witness contributes
its assumption identities if the return fact is used. Without that witness,
the ordinary call supplies no such postcondition.

A well-formed `unsafe assume LawInstance` in an implementation applies
to the required instance with the same defining law, specialized arguments,
and checked methods. The operation must have an admitted logical
interpretation. Implementation-site assumptions in the current checker
support scalar and rigid type arguments in a head with no implementation
prerequisites, with scalar value arguments to the law. Each rigid type
argument denotes its ordinary implementation binder. A later selection's
concrete type preserves that binder's identity in the defining assumption.
The assumed judgment records its own defining identity and participates
in transitive strict admission. In the current checker, named law-proof type
arguments and direct law-method interface arguments are restricted to closed
scalars (`Unit`, `Bool`, `Int`) and bare (zero-parameter, non-lexical)
unrestricted module `Data` nominals.

## Callable contracts

A callable's precondition and postcondition are static propositions. In
both clauses, `arg` denotes the actual whole argument. In the postcondition,
`result` denotes a value reached on normal return. An omitted clause means
truth. A contracted definition uses an empty effect row and admits its
argument and result types to the first-order logical model.

At a call that crosses into a recursive logical sort, the caller must
establish finiteness of the argument before using its precondition.
The contracted definition must establish finiteness at each normal return.
Explicit assumptions cannot establish finiteness.

The caller establishes the precondition for an argument at each direct
call. A contracted callable cannot be transported as an ordinary function
value. A definition checks its body under its precondition and establishes
the postcondition on each normal return. Local callable contract checking
follows call dependencies independently of declaration order. A normal call
contributes the instantiated postcondition of an established contract outside
the caller's recursive call cycle. A confirmed callback through interface
evidence supplied to an imported callable contributes an edge to that cycle.
The generated `main ()` call also checks its precondition.

A checked postcondition records the assumptions used in its proof.
A caller's proof of a precondition records its own assumptions.
A contradiction that depends on an assumption supplies logical evidence.
The checker still validates the ordinary continuation for that return.
A well-formed `ensures Q by unsafe assume` establishes an explicitly
assumed postcondition. An open postcondition prevents publication. Strict
entry admission rejects an explicit assumption in the transitive source
graph, including a private one.

### Block assumptions

In a checked first-order callable body with an empty effect row,
`unsafe assume P` is a sequential block declaration. Check the proposition
using the ordinary types at that lexical point before checking logical
execution paths. Record the defining assumption identity. Subsequent
obligations in the same block can use the proposition, and their
derivations record its defining identity when they use it.

If a block supplies the callable's result, its assumptions are available
for the postcondition on that block's normal-return path. A match in
result position carries that position into each arm. Each arm uses the
facts on its own path.

When a block supplies a binding initializer, a scrutinee, a call argument,
or a tuple element, its ordinary value continues into the enclosing
expression. Discharge the block's local proof scope on exit. Premises
introduced in that scope and conclusions whose derivations use them
expire together. Enclosing premises and independently proved facts
remain available.

Contract proofs erase from executable Core. Strict entry admission and a
graph with propositions or callable contracts require authenticated producer
provenance for independently supplied modules. Independent validation of a
source-free Core artifact alone admits a runtime-only input and provides no
proof status or assumption inventory.

## Primitive expressions

Literals and resolved variables synthesize types. Any expression that
synthesizes a structurally equal type checks against that expected type.

```sequent
family primitive-typing:
  T-Int :=
    ===>
    GAMMA |- n ⇒ Int

  T-Bool :=
    ===>
    GAMMA |- b ⇒ Bool

  T-Unit :=
    ===>
    GAMMA |- () ⇒ Unit

  T-String :=
    s is a decoded string literal
    ===>
    GAMMA |- s ⇒ String

  T-Variable :=
    x : scheme in GAMMA
    instantiate(scheme) = type, obligations
    record_pending(occurrence(x), obligations)
    ===>
    GAMMA |- x ⇒ type

  T-Check-Inferred :=
    GAMMA |- expression ⇒ type_1
    type_1 = type_2
    ===>
    GAMMA |- expression ⇐ type_2
```

Here `n` ranges over integer literals, `b` over Boolean literals, and `x` over
resolved binder occurrences. `T-Variable` consults `GAMMA` by `BinderId`.
`instantiate` replaces all outer quantified variables at once and applies the
same substitution to the ordered requirements. An unconstrained occurrence
records an empty obligation sequence. The equality premise in
`T-Check-Inferred` uses the single type-equality rule above after inference
solutions are applied.

## Tuples and constructors

Tuple elements elaborate from left to right. When a tuple checks against a
tuple type of the same arity, contextual floating-point literals and field
blocks whose result ends in a named source hole receive the corresponding
element types. Other elements synthesize their types.
A constructor declaration under
`Owner<A_1, ..., A_n>` contributes a scheme quantified over those declaration
parameters and their declared kinds. The payload and fully applied owner both
have kind `Type`; a data constructor has this checked rank-1 term scheme rather
than a separate constructor kind. Instantiating a nullary constructor produces
the applied owner type. Instantiating a payload constructor produces an
ordinary unary term function from its substituted semantic payload to that
owner. Multiple declared fields form one tuple payload.

```sequent
family data-typing:
  T-Tuple :=
    for each i, GAMMA |- element_i ⇒ type_i
    n >= 2
    ===>
    GAMMA |- (element_1, ..., element_n) ⇒ Tuple(type_1, ..., type_n)

  T-Nullary-Constructor :=
    constructor : forall parameters. Constructor(owner<parameters>, none)
    instantiate(parameters, owner<parameters>) = owner<arguments>
    ===>
    GAMMA |- constructor ⇒ owner<arguments>

  T-Payload-Constructor :=
    constructor : forall parameters. Constructor(owner<parameters>, payload)
    instantiate(parameters, Function(payload, owner<parameters>)) = constructor_type
    ===>
    GAMMA |- constructor ⇒ constructor_type

  T-Newtype-Constructor :=
    constructor : forall parameters. Newtype(owner<parameters>, representation)
    instantiate(parameters, Function(representation, owner<parameters>))
      = constructor_type
    ===>
    GAMMA |- constructor ⇒ constructor_type
```

The constructor premises consult the immutable registry produced by name
resolution. `T-Newtype-Constructor` defines explicit wrapping and does not make
the representation and nominal types equal. Every constructor application then
follows `T-Apply`; it does not have a special call rule.

## Functions and application

An anonymous function checks only when an expected function type supplies its
parameter and computation result. Evaluating the function retains its actual
captures in implementation-managed storage. The body row remains latent.
Lookup, copying and type instantiation do not reconstruct captured state.
Application first synthesizes the function, then checks the argument against
its domain, and unions both strict-child rows with that latent row.

```sequent
family function-typing:
  T-Effectful-Function-Check :=
    pattern ⇐ domain => bindings
    exhaustive([pattern], domain)
    GAMMA, bindings |- body ⇐ codomain ! body_effects
    ===>
    GAMMA |- fn(pattern) { body }
      ⇐ Function(domain, codomain ! body_effects) ! {}

  T-Effectful-Apply :=
    GAMMA |- function
      ⇒ Function(domain, codomain ! call_effects) ! function_effects
    GAMMA |- argument ⇐ domain ! argument_effects
    result_effects
      = function_effects union argument_effects union call_effects
    ===>
    GAMMA |- function argument ⇒ codomain ! result_effects
```

`T-Effectful-Function-Check` preserves the existing pattern and coverage
checks. `T-Effectful-Apply` preserves strict evaluation order even though its
effect row is unordered. Any partial union failure follows the row-algebra rule
above.

An anonymous function normally checks from an expected function type. The one
additional synthesis site is an unannotated local binding whose initializer is
syntactically an anonymous function. That site allocates fresh inference
variables for the domain and codomain, checks the function, and applies the
local-generalization rule below. An anonymous function in any other synthesis
position is rejected with `type.function-needs-context`. The parameter position
is a pattern. Two or more syntactic parameters form one tuple pattern and
consume one tuple domain.
Because an anonymous or operational function has no alternate clauses,
`exhaustive([pattern], domain)` requires its singleton domain pattern to be
irrefutable under the same usefulness analysis as a local binding. The
`bindings` returned by pattern checking, rather than one distinguished binder,
extend the function body environment.

## Patterns, matches, and coverage

The judgment `pattern ⇐ type => bindings` checks a pattern against an expected
type and returns its typed binders. Wildcards return no binders. Boolean and
unit patterns require their corresponding primitive types. Tuple patterns
require equal tuple arity. A constructor pattern must belong to the expected
nominal type and must agree with the constructor's payload shape. Pattern
binders are pairwise distinct.

An accessible `newtype` constructor pattern has exactly one subpattern, checks
that subpattern against the substituted representation, and explicitly unwraps
the nominal value. It is irrefutable for its owner. The constructor remains
unavailable through an opaque or hidden source route, and no pattern matches a
representation value as though it had the nominal type.

A match synthesizes its scrutinee once, checks every arm pattern against that
type, and gives the resulting bindings only to that arm body. All arm bodies
have one type. The typed usefulness relation over closed nominal sums, tuples,
`Bool`, `Unit`, binders, and wildcards must find each arm useful and must find
no witness outside all arms. A useless arm is rejected with
`coverage.redundant-case`; a remaining witness is reported with
`coverage.non-exhaustive`.

For a local or imported transparent ordinary nominal, coverage uses its
complete constructor family. For a transparent `newtype`, coverage treats its
sole constructor as complete without requiring a runtime tag test. An imported
opaque or hidden nominal has no accessible constructor pattern and is not
treated as an empty sum. A binder or wildcard can cover such a value without
inspecting its representation.

```sequent
family match-typing:
  T-Match-Synthesize :=
    GAMMA |- scrutinee ⇒ input_type
    for each i, pattern_i ⇐ input_type => bindings_i
    for each i, useful(previous_patterns_i, pattern_i, input_type)
    GAMMA, bindings_1 |- body_1 ⇒ result_type
    for each i > 1, GAMMA, bindings_i |- body_i ⇐ result_type
    exhaustive(all_patterns, input_type)
    ===>
    GAMMA |- match scrutinee { arms } ⇒ result_type

  T-Match-Check :=
    GAMMA |- scrutinee ⇒ input_type
    for each i, pattern_i ⇐ input_type => bindings_i
    for each i, useful(previous_patterns_i, pattern_i, input_type)
    for each i, GAMMA, bindings_i |- body_i ⇐ expected_type
    exhaustive(all_patterns, input_type)
    ===>
    GAMMA |- match scrutinee { arms } ⇐ expected_type
```

A match has at least one arm. `T-Match-Synthesize` obtains its result type from
the first arm and checks every later arm against that type.
`T-Match-Check` propagates a result type supplied by the surrounding context to
every arm, including the first. This admits anonymous functions and other
checking-only forms in all arms when their context supplies a type.

The executable test
`static_semantics_contextual_match_checks_function_arms` checks this propagation:

```ash
fn choose(flag : Bool) -> Int -> Int {
    match flag {
        true => fn(value) {
            value + 1
        }
        false => fn(value) {
            value * 2
        }
    }
}

main : Unit -> Int
main () = choose true 41
```

The same usefulness relation checks equation groups. Each equation pattern
consumes one arrow domain, so `f left right = body` checks against two nested
arrows. All clauses have the same positive pattern count. The relation also
defines local-pattern irrefutability: a local `let` pattern is admitted only
when its singleton pattern set covers the initializer type.

The executable test `static_semantics_irrefutable_tuple_binding_is_executable`
checks local destructuring:

```ash
main : Unit -> Int
main () = {
    let (left, right) = (20, 22)
    left + right
}
```

## Blocks

Block bindings are checked from left to right. An annotated initializer checks
against its annotation. An unannotated initializer must synthesize its binding
type. The new pattern bindings are available only in the remainder. A block can
synthesize from its result or check by passing an expected type to its result.

```sequent
family block-typing:
  T-Block-Result :=
    GAMMA |- result ⇒ result_type
    ===>
    GAMMA |- { result } ⇒ result_type

  T-Block-Let-Inferred :=
    GAMMA |- initializer ⇒ binding_type
    pattern ⇐ binding_type => bindings
    exhaustive([pattern], binding_type)
    generalize_local(GAMMA, pattern, initializer, binding_type, bindings) = remainder_bindings
    GAMMA, remainder_bindings |- { remainder } ⇒ result_type
    ===>
    GAMMA |- { let pattern = initializer; remainder } ⇒ result_type

  T-Block-Let-Checked :=
    GAMMA |- initializer ⇐ binding_type
    pattern ⇐ binding_type => bindings
    exhaustive([pattern], binding_type)
    GAMMA, bindings |- { remainder } ⇒ result_type
    ===>
    GAMMA |- { let pattern : binding_type = initializer; remainder } ⇒ result_type

  T-Block-Check-Result :=
    GAMMA |- result ⇐ expected_type
    ===>
    GAMMA |- { result } ⇐ expected_type

  T-Block-Check-Let-Inferred :=
    GAMMA |- initializer ⇒ binding_type
    pattern ⇐ binding_type => bindings
    exhaustive([pattern], binding_type)
    generalize_local(GAMMA, pattern, initializer, binding_type, bindings) = remainder_bindings
    GAMMA, remainder_bindings |- { remainder } ⇐ expected_type
    ===>
    GAMMA |- { let pattern = initializer; remainder } ⇐ expected_type

  T-Block-Check-Let-Annotated :=
    GAMMA |- initializer ⇐ binding_type
    pattern ⇐ binding_type => bindings
    exhaustive([pattern], binding_type)
    GAMMA, bindings |- { remainder } ⇐ expected_type
    ===>
    GAMMA |- { let pattern : binding_type = initializer; remainder } ⇐ expected_type
```

`generalize_local` quantifies unsolved inference variables only when `pattern`
is one binder and `initializer` is syntactically an anonymous function. It
excludes inference variables free in `GAMMA` and preserves each selected
variable's fixed kind. Every other unannotated binding keeps the inferred
monotype, including an application that returns a function. An annotation
checks a monotype and introduces no type parameters. A use of a generalized
local binder instantiates its scheme as in `T-Variable`. A continuation
binding introduced by effect lowering keeps one monotype shared by its callers
and closes its evidence in the enclosing source owner.

The first three rules synthesize a block type. The last three rules check a
block, carrying the expected type through its bindings to the result. Every
binding checks its complete pattern, requires that singleton pattern to cover
the initializer type, and extends the remainder with all returned bindings.
The checking rules overlap with `T-Check-Inferred` when the result synthesizes,
but also admit a result that itself needs an expected type, such as an anonymous
function. The semicolons in the binding conclusions separate semantic fields.
They do not add semicolon punctuation to Ash source.

The executable test
`static_semantics_contextual_block_example_is_executable` checks a block whose
anonymous-function result receives the binding annotation's expected type:

```ash
main : Unit -> Int
main () = {
    let constant : Unit -> Int = {
        fn(ignored) {
            1
        }
    }
    constant ()
}
```

The executable test
`static_semantics_higher_order_operational_example_is_executable` checks the
same rule path in an inline operational body with a function-valued result
annotation:

```ash
fn add(left : Int) -> Int -> Int {
    fn(right) {
        left + right
    }
}

main : Unit -> Int
main () = add 20 22
```

### Local nominal scope

A local `newtype` checks its remainder with its rigid nominal and unary
constructor in scope. Construction, irrefutable pattern matching, and
representation substitution use the same rules as module `newtype`. No
representation interface evidence transfers to the local nominal.

At each declaration boundary, the compiler zonks the outward computation and
rejects a local identity in its value type, effect row, generalized scheme, or
requirements. Traversal includes function domains and codomains, tuple members,
nominal applications, effect arguments, and row structure. Solving an inference
variable in a preceding or enclosing binding must not carry the identity
outside the declaration's scope either, even when the block returns `Unit`.
If later constraint improvement solves an outward inference variable, its
solution must satisfy the same boundary before checked publication. This check
does not change ordinary unification, improvement, or evidence-selection order.

In the following rules, `n` is the resolved lexical nominal identity, `P` its
ordered parameters, and `R` its representation template. Extending `XI` with
`n(P) = R` also makes its constructor scheme available. `outward` includes the
zonked result computation, any outward scheme or requirement, and the zonked
types of bindings that preceded the declaration. The semicolons separate
semantic fields and add no source punctuation.

```sequent
family local-newtype-typing:
  T-Block-Newtype-Inferred :=
    n(P) = R is resolved and kind-correct
    GAMMA; XI, n(P) = R |- { remainder } ⇒ A ! epsilon
    n does not occur in outward(GAMMA, A ! epsilon)
    ===>
    GAMMA; XI |- { newtype n(P) = R; remainder } ⇒ A ! epsilon

  T-Block-Newtype-Checked :=
    n(P) = R is resolved and kind-correct
    GAMMA; XI, n(P) = R |- { remainder } ⇐ A ! epsilon
    n does not occur in outward(GAMMA, A ! epsilon)
    ===>
    GAMMA; XI |- { newtype n(P) = R; remainder } ⇐ A ! epsilon
```

Escape is `type.local-nominal-escape`. Its primary label identifies the
expression or binding whose outward type contains the identity, and a related
label identifies the declaration. The following complete module is rejected
at `Hidden(1)`, related to `newtype Hidden`, even though `escaped` is unused:

```ash
main : Unit -> Int
main () = {
    let escaped = {
        newtype Hidden = Hidden(Int)
        Hidden(1)
    }
    0
}
```

The executable test `local_newtype_escape_example_has_owned_diagnostic` checks
the reason and source labels. Returning the constructor, an identity-exposing
closure, or a pair of a hidden value and its eliminator is rejected by the same
rule. The last case would require an existential package, which Ash does not
infer. Using the nominal or constructor name after the block instead fails
during name resolution.

A closure may escape when its exposed computation is identity-free, even if
its body captures and unwraps a local value. The
[local-newtype example](README.md#local-newtypes) executes this case. Returning
the unwrapped representation or consuming a local value through an ordinary
polymorphic function with an identity-free result is also valid.

## Inference and rank-1 restrictions

Inference variables are compiler facts, not source types. Each inference
variable is registered in `OMEGA` with one fixed monomorphic kind before it
enters a type. Instantiating an outer scheme copies the corresponding declared
binder kind. Unification compares primitive and nominal identities, descends
structurally and injectively through unary applications, tuples, term
functions, computation codomains, and effect arguments, and checks kinds before
solving a variable. Row unification additionally applies the exact row algebra
and lacks constraints above. It may solve a
higher-kinded inference variable with a constructor or partial application of
the same kind. It cannot infer a kind, change the variable's registered kind,
synthesize a type lambda, abstract over mismatched application arguments, or
recover a missing or conflicting registry entry.

The occurs check visits both children of every unary application, each
computation row, and every effect argument, and rejects a solution containing
the variable being solved with `type.infinite`. While
checking one complete module, typing accumulates the substitution `THETA` and
records each allocated inference variable's causal origin in allocation order.
Successful module checking requires every allocated inference variable to
occur in the domain of `THETA`. Otherwise typing selects the first unsolved
identity in allocation order and reports `type.ambiguous` at its retained
causal origin. This check includes discarded expressions and unused
initializers. Every value-type and row inference variable must be solved or
generalized. Zonking removes every inference variable before a checked summary,
linked fact, or Core program is retained.

Global type parameters and generalized local parameters are rigid within their
definitions. A recursive self-use receives the same rigid arguments rather
than a fresh instantiation. A recursive call that would require a distinct
instantiation is rejected with `type.polymorphic-recursion`. Local recursive
annotations introduce no type parameters and remain monomorphic.

There are no source-denotable nested schemes or polymorphic function domains.
Generalization occurs only at global signatures and eligible local function
bindings. An eligible local may generalize inference variables of any fixed
monomorphic kind, but the variables remain outer scheme binders and the scheme
body must have kind `Type`. Source expressions cannot provide explicit type
arguments. Method schemes remain registry facts that each occurrence
instantiates; they do not make a polymorphic value available to source typing.
Global signatures may explicitly quantify complete `EffectRow` binders, and
the omitted global binder list discovers their first row-tail occurrences along
with ordinary type occurrences. Eligible local anonymous-function bindings may
generalize row variables not free in `GAMMA`, preserving their lacks facts.
Other local bindings remain monomorphic.

Local nominal identities are rigid constants and are never generalized.
Eligible local functions may quantify unrelated inference variables under the
existing rules; that quantification cannot hide a nominal identity or create an
inferred local requirement.

The executable test `static_semantics_rank_one_polymorphism_is_executable`
checks parameterized data, one implicitly quantified global, and one eligible
local generalization:

```ash
type Option<A> =
    None
    | Some(A)

id : A -> A
id value = value

main : Unit -> (Option<Int>, Bool)
main () = {
    let local = fn(value) {
        value
    }
    (id(Some(42)), local(false))
}
```

### Recursive block groups

Let `GAMMA_R` map every member of one nonempty recursive group to its required
declared monotype. All members enter the type environment before any initializer
is checked, and the same environment applies to the block remainder.

The initialization-safety judgment admits a direct anonymous function. It also
admits a data member when the initializer is rooted at a fully applied
constructor of the declared nominal type. A recursive occurrence under that
root may pass only through constructor or tuple construction, or occur in an
anonymous function body where evaluation delays it. A subtree with no
recursive occurrence may be any well-typed expression. An ordinary call,
primitive, match, or block cannot force or transport a recursive occurrence.

```sequent
family recursive-binding-typing:
  T-Block-Let-Rec-Synthesize :=
    GAMMA_R = { x_i : type_i | 1 <= i <= n }
    for each i, safe_rec(initializer_i)
    for each i, GAMMA, GAMMA_R |- initializer_i ⇐ type_i
    GAMMA, GAMMA_R |- { remainder } ⇒ result_type
    ===>
    GAMMA |- { let rec group; remainder } ⇒ result_type

  T-Block-Let-Rec-Check :=
    GAMMA_R = { x_i : type_i | 1 <= i <= n }
    for each i, safe_rec(initializer_i)
    for each i, GAMMA, GAMMA_R |- initializer_i ⇐ type_i
    GAMMA, GAMMA_R |- { remainder } ⇐ expected_type
    ===>
    GAMMA |- { let rec group; remainder } ⇐ expected_type
```

The semicolon separates the recursive declaration from the semantic remainder;
it is not Ash source punctuation. A nominal initializer without the required
constructor root is rejected with `recursion.unsafe-root`. A recursive
occurrence that crosses a forcing form is rejected with
`recursion.unguarded-use`.

The executable test
`static_semantics_rejects_unsafe_recursive_initialization` checks this rejected
program:

```ash
main : Unit -> Int
main () = {
    let rec value : Int = 1
    value
}
```

## Primitive operations

Source `+`, `*`, and `==` expand via selected expression syntax. The
[standard prelude](name-resolution.md#standard-library-prelude) uses these
interface methods:

| Operator | Interface method | Method type |
| --- | --- | --- |
| `+` | `Add<A>.add` | `(A, A) -> A` |
| `*` | `Mul<A>.mul` | `(A, A) -> A` |
| `==` | `Equal<A>.equal` | `(A, A) -> Bool` |

Ordinary application checks the operand tuple, and the caller's ordinary
module or lexical scope supplies evidence for `Add<A>`, `Mul<A>`, or `Equal<A>`.
With the standard `Int` evidence the result is `Int` for arithmetic and `Bool`
for equality. A constrained generic function or a caller with coherent local
evidence can use the same syntax for another type. The following program is
rejected with `type.argument` because its operands cannot satisfy one
application of the standard method.

```ash
main : Unit -> Int
main () = true + 1
```

## Machine scalars

The signed and unsigned machine integers are distinct types at the width
indicated by their names. `ISize` and `USize` use 64 bits on the admitted
GNU/Linux x86-64 profile. `F32` and `F64` carry IEEE binary32 and binary64
encodings. `CChar`, `CLongLong`, and `CULongLong` respectively carry signed
8-bit, signed 64-bit, and unsigned 64-bit values on that profile.

Construction and widening are explicit. For example, `i32_from_int` takes
`Int` and returns `I32Conversion`, whose alternatives are
`I32Converted(I32)` and `I32OutOfRange`. `i32_to_int` takes `I32` and returns
`Int`. The other integer families use their corresponding names and result
types. The C-specific stems are `c_char`, `c_long_long`, and `c_ulong_long`.
Floats use `f32_from_bits`, `f64_from_bits`, `f32_to_bits`, and
`f64_to_bits`; the numeric representation argument or result is an `Int`.
Ash provides no implicit numeric conversions.

A floating-point literal checks against an expected canonical `F32` or
`F64`. A type annotation or a function parameter can supply the expected
type, including the expected type of a tuple element. A literal
without a concrete floating-point width is a type error. For instance,
`let one : M.F32 = 1.0` checks when `M` names `@builtin.machine`, while
`let one = 1.0` has no width.

When checking an application whose argument is a floating-point literal
or a tuple with a direct floating-point literal element, the expected
result constrains the callee's result before argument checking. The
callee's domain then supplies the literal types. For example, if
`divide : (A, A) -> Outcome<A>`, checking `divide(1.0, 10.0)` against
`Outcome<F64>` gives both literals type `F64`. Interface evidence
selection uses the resulting argument types.

The compiler rounds the decimal directly to the selected format using
round-to-nearest, ties-to-even. Results may be subnormal or positive zero.
A result that rounds to infinity is a type error.

For `I32`, `U32`, `I64`, `U64`, `CLongLong`, and `CULongLong`, the
canonical module supplies `add`, `sub`, `mul`, `div`, and `rem` functions
prefixed by the type's conversion-function stem. They take two operands of
the same type and return the type's arithmetic result. For example,
`i32_div : (I32, I32) -> I32Arithmetic` has the alternatives
`I32Value(I32)`, `I32ZeroDivisor`, and `I32Unrepresentable`. Comparison
functions `eq`, `ne`, `lt`, `le`, `gt`, and `ge` use the same operand
types and return `I32`. The named scalar functions have empty effect rows.

### Direct checked I32 calls

The canonical module exports the sealed, parameterless `I32Failure` effect
and the functions `i32_checked_add`, `i32_checked_sub`, `i32_checked_mul`,
`i32_checked_div`, and `i32_checked_rem`. Each has type
`(I32, I32) -> I32 ! {I32Failure}`. These calls require an enclosing
computation that admits the effect.

`i32_handle : (Unit -> I32 ! {I32Failure}) -> I32Arithmetic` accepts a
thunk with a closed failure row and returns an ordinary arithmetic
outcome. Other requirements cannot be passed through this boundary.

## Source foreign declarations

A `foreign library` is passive. It has exactly one profile,
`"x86_64-unknown-linux-gnu"`, and zero or more symbols. Each symbol has a nonempty
NUL-free native link name and an admitted source function type. Symbols may bind
Scope parameters under the bounded foreign-abstract rules below; other generic
symbol parameters are unsupported. Unsupported profiles and signatures reject
statically. The library adds no provider or source lifecycle clauses.

The canonical `@builtin.foreign.Address` is an opaque nominal of kind `Type`.
Ordinary import, opacity and nominal identity rules apply. The builtin functions
`null : Unit -> Address`, `is_null : Address -> Bool` and
`equal : (Address, Address) -> Bool` have empty effect rows. No integer conversion,
ordering, arithmetic, dereference or memory-management operation is provided.
Pointer equality proves neither validity nor allocation identity. Raw Address
values have no resource dependency, ownership witness or escape restriction.
Ordinary modules may encapsulate them with ordinary data and functions.

The native mapping is fixed by the whole source domain and result. An
Address-like slot is the canonical Address or a saturated foreign-abstract
nominal whose authenticated representation erases directly to it; the nominal's
native indices must all be Scope parameters with kind-correct Scope actuals.
Other primitive representations or alias chains do not supply the pointer
ABI. A scalar slot must have a canonical machine scalar type.

| Source position | C mapping |
| --- | --- |
| Whole `Unit` domain | No arguments. |
| Whole Address-like domain | One data pointer, preserving null, under its authenticated erasure. |
| Whole `Bytes` domain, for an unscoped symbol | One readonly data pointer. |
| Machine scalar domain, for an unscoped symbol | One scalar by value. |
| Flat tuple of admitted slots | One argument per component in source order. |
| Address-like result | Data pointer, preserving null, under its authenticated erasure. |
| Flat pair of Address-like results | Fixed C pair of two data pointers in source order. |
| Whole `Bytes` result, for an unscoped symbol | Fixed two-word C slice `{ const uint8_t *ptr; size_t len; }`, synchronously copied into a fresh managed `Bytes`. |
| Machine scalar result, for an unscoped symbol | One scalar by value. |
| `Unit` result | Actual C void; no native result is read. |

Tuple results containing `Bytes`, mathematical `Int` slots, String inputs, out-pointers, Unit tuple
components, nested tuples, variadics, callbacks and other structs by value are
unsupported. An ordinary same-shaped nominal does not become Address.
There is no implicit
length, encoding, NUL, scalar conversion or ABI output storage.

Bytes arguments, Bytes results and scalar slots are admitted only when the symbol has no
Scope parameters and an empty phase contract. Flattening a source tuple
into arguments does not pass its managed representation to C.

On this profile the signed and unsigned fixed-width pairs use the C
`intN_t` and `uintN_t` types. The 32-bit pair corresponds to `int` and
`unsigned int`. The 64-bit pair corresponds to `long` and `unsigned long`.
`CLongLong` and `CULongLong` correspond to the distinct types
`long long` and `unsigned long long`. `CChar` corresponds to plain `char`.
`ISize` and `USize` use pointer-width signed and unsigned integer ABI
slots. `F32` and `F64` correspond to C `float` and `double`.

Bytes retains its ordinary immutable managed semantics. Its backing is held
through the synchronous native call. Empty Bytes supplies no readable byte and
the pointer does not encode length or emptiness. Native mutation or freeing of
managed backing violates the binding assumption. A function retaining or
returning that pointer requires the module to keep the original Bytes alive
through every subsequent native use. An Address result does not capture or
infer that relation. There is no Address-to-Bytes/String or arbitrary memory
read/write operation.

A foreign-abstract declaration, for example
`pub foreign linear type Authority<S: Scope> : F.Address @ {S}`, declares an
ordinary nominal type with a checked representation, permissions and retained
support. The bounded declaration correspondence admits direct primitive
representations or the authenticated canonical imported Address, under supported
Type/Scope parameters and qualifications. Other complex representations and
alias chains are unsupported. Native ABI admission is narrower: it requires direct
Address erasure and only Scope indices. Ash provides no constructor,
representation conversion or pattern elimination, including in the defining
module. These restrictions preserve the native boundary; they do not prove the
native implementation's freshness, association, isolation or physical release.

A symbol may quantify explicit Scope parameters and retain a checked phase
contract on its otherwise empty original operation row. The bounded native
signature requires a bare outer function arrow; an outer callable qualification
is unsupported. Domain and result qualifications follow the slot rules above.
An optional `callable name` clause introduces an ordinary function with the
library's visibility, bound to that exact original operation. Its requirements
and phase contract survive instantiation, opaque
imports and first-class use. The authenticated native boundary discharges its
exact locally instantiated requirement without capturing an Ash continuation.

Source signatures and native maps retain the original operation and ordered
Scope formal correspondence. Erasure does not equate Scope actuals, supply live
authority or discharge apartness. A flat pair of Address-like results uses the
fixed C pair of data pointers in source order; all fallible work needed to
accept and publish an owned reply completes before entering C. Managed Ash
closures, tuple representations and evidence cannot cross this boundary as
native arguments or retained callbacks. Only the listed pointer slots cross;
the admitted pair result is materialized as an ordinary Ash tuple.

Each symbol supplies one ordinary effect instance with operation
`call : Domain -> Result`, retaining its declared phase contract. A request
retains that symbol in the ordinary effect row, including when Result is Unit.
The generated linked host interprets only the exact required admitted native
symbol instances; those instances are subtracted from the entry row. Open or
unsupported requirements reject. Compilation
supplies no executable binding. Separately supplied callback entries are checked
against original symbols before Ash runs; a generated host sets up its
compiler-established bridge associations. A selected native invocation requires
its exact entry. These associations do not establish table completeness.

A source signature and link name assert an `extern "C"` signature and behavior;
the compiler does not establish the native assertion. Module-authored functions
supply null tests, length checks, errors, lifetime interpretation and cleanup.
Qualified programs satisfy the support and authority judgments above. Existing
work and depth limits remain in force. No compiler-interpreted foreign lifecycle
is introduced by this boundary.

## Managed construction and dependencies

Ordinary tuples, nominal values, callable and evidence environments, Bytes,
String and unbounded integers use implementation-managed storage. Construction
cannot invoke an Ash allocator, dispatch to a handler or expose a release
capability. Source region acquisition, allocation selection and their public
provider API are not admitted. There is no source-selectable storage profile.

Construction preserves operand evaluation order, complete initialization before
publication and actual field and capture dependencies. Recursive guardedness
and rejection of unfinished recursive data are unchanged. Capturing or resuming
control preserves completed construction and pending progress without replaying
operands or creating a whole-group rollback transaction.

Managed backing introduces no lexical Scope identity. Actual qualified types,
permissions, lexical support, Names, phase contracts and native authority remain
checked. An aggregate or closure cannot erase a younger field's or capture's
support. Explicit Scope-indexed foreign values still obey lexical exit, held
frame and early-close checks. A nominal wrapper around an unrestricted Address
establishes no native validity, fresh allocation or release contract.

`Int` remains mathematical and unbounded. Immediate and backed representations
have the same meaning; representation size adds no source lifetime dependency.
Arithmetic and `@builtin.integer.split_base256` preserve their actual value and
computation contracts without a selected allocator. Aliases, projections, calls
preserve actual dependencies of their values.

Managed backing remains valid while the supported evaluation or observation
owner retains the result. Returning from evaluation does not release backing
needed for later observation. This grants no source release capability or
source finalizer, and adds no API for invoking an extracted Rust function value.

## Interfaces and constrained schemes

An interface has a nonempty ordered vector of fixed-kinded parameters and a
nonempty ordered method list. An omitted parameter annotation means `Type`.
The interface may declare exactly one total determination edge. A determination edge is total: its nonempty, disjoint sides preserve declaration order and together name every interface parameter exactly once.
The left side supplies determinant positions; the right side is the dependent
complement. A dependent may occupy any declaration position.

An interface may declare a nonempty comma-separated list of implied
applications after its optional determination edge. Each application follows
the ordinary interface arity and kind rules in the declaring interface's
parameter scope. The directed graph of implications must be acyclic by
resolved interface identity, regardless of the arguments on an edge.

Substitute the complete source application's arguments for its interface
parameters to obtain each implied application. The checked requirements of a
global or implementation contain its written requirements first. Visit each
application in order and append its implied applications in declaration order.
Continue through the appended applications. An application already present by
complete identity occupies the same evidence position. The resulting
requirements must be jointly satisfiable. An equal determined key with
different dependent arguments is `constraint.determination-conflict`.
Concrete calls select implied applications after the source requirements
complete under the ordinary determination rules.

Separate scopes select their own concrete witnesses using ordinary visibility.
A private implementation can establish a prerequisite in its own module.
Callers choose evidence from their own visible implementations or abstract
premises. A method occurrence requires the selected application's implied
requirements to be satisfiable in the occurrence's scope.

Each method may have an explicit ordered list of fixed-kinded local parameters;
an omitted method-parameter kind means `Type`. Its value type has kind `Type`,
contains exactly its listed local parameters as its free variables outside the
interface parameter set, and has `Function` as its outermost constructor. With
no edge, every interface parameter must occur in each method value type. With
an edge, every determinant parameter must occur; a dependent parameter may
occur anywhere or nowhere. This occurrence rule is relational and does not
make a dependent an associated result. Interface declaration order fixes the
method positions used by checked evidence, and written method-parameter order
fixes each method scheme's binder order.

The following judgments check an interface method and then the complete
interface. `free_type_variables` and `occurs` compare resolved binder
identities, not spellings. The equation `method_type = domain -> codomain`
decomposes only the outermost constructor.

```sequent
family interface-well-formedness:
  WF-Interface-Method :=
    method_parameters = ordered declared parameters of method
    DELTA = kinds(interface_parameters) union kinds(method_parameters)
    DELTA; empty_OMEGA; XI |- method_value_type => Type
    free_type_variables(method_value_type) - set(interface_parameters)
      = set(method_parameters)
    required_parameters =
      if determination is absent then interface_parameters
      else parameters_at(determination.determinant_positions)
    every required_parameter occurs in method_value_type
    method_value_type = domain -> codomain
    ===>
    interface<interface_parameters> determination
      |-method method_name<method_parameters> : method_value_type ok

  WF-Interface :=
    IOTA(interface) = (interface_parameters, determination)
    interface_parameters is nonempty
    determination is absent or a total ordered partition of interface_parameters
    DELTA = kinds(interface_parameters)
    for each implication,
      DELTA; empty_OMEGA; XI; IOTA |- implication ok
    the declaration implication graph is acyclic by interface identity
    methods is nonempty
    for each method,
      interface<interface_parameters> determination |-method method ok
    ===>
    |-interface visibility interface<interface_parameters> determination
      implications { methods } ok
```

Resolved declaration checking supplies an empty `OMEGA`. `XI` contains all
accessible authenticated nominal kinds. `IOTA` contains authenticated imported
interfaces and pre-frozen canonical parameter and determinant records for all
local interfaces before the first local type-bearing declaration is checked.
`WF-Interface` authenticates the complete record. Only an entirely accepted
interface enters later checking.

After admission, a method occurrence consults `MU` by `MethodId`. It freshens
the whole interface vector in declaration order and then every method parameter
at the same fixed kinds. It applies one simultaneous substitution to the value
type. The complete interface argument vector creates one evidence obligation;
method arguments create none. The exact `MethodId`, ordered method arguments,
checked occurrence type, and selection remain private pending state until
whole-module inference closure.

```sequent
T-Method-Occurrence :=
  MU(method_id) =
    interface_id, interface_parameters, determination,
    method_parameters, method_value_type
  freshen(interface_parameters) = interface_arguments
  freshen(method_parameters) = method_arguments
  type = simultaneous_substitute(
    interface_parameters ++ method_parameters,
    interface_arguments ++ method_arguments,
    method_value_type)
  obligation = interface_id<interface_arguments>
  record_pending(occurrence(method_id), method_arguments, type, [obligation])
  ===>
  GAMMA; MU |- method_id ⇒ type
```

Evidence improvement and selection see the complete `obligation`. Neither
operation inspects, chooses, infers, or refines `method_arguments`. An
unresolved determinant argument is `constraint.ambiguous` when the owning
evidence scope closes. An otherwise unresolved method argument remains
`type.ambiguous` at whole-module inference closure. No kind inference,
higher-order matching, reversal of a determination edge, or inference of a
method-local argument follows from method instantiation.

A global signature carries an ordered requirement list after its complete
value type. When the declaration has an explicit binder list, that list must be
an ordered bijection with all free variables in the value type and
requirements, and its order becomes scheme order. An extra explicit binder is
`resolve.unused-type-parameter`; a free variable absent from a complete list is
`resolve.unknown-type`; and duplicate explicit binders are
`resolve.duplicate-type-parameter`.

When the declaration omits the binder list, free uppercase variables become
outer parameters in first-occurrence order: ordinary type and effect-row-tail
occurrences in the value type share that order, followed by first occurrences
found only in requirements. A name occurring only in ordinary type positions
has kind `Type`; one occurring only as an effect-row tail has kind `EffectRow`;
using the same name in both roles is invalid. In either form, a requirement
without a determination edge requires every free variable in its complete
application to occur in the value type. For a determined interface, every free
variable in the determinant key slice must occur in the value type; a
dependent-only binder may remain quantified in the constrained scheme.
Determination never propagates between requirements.
Here `requirement_key` is the determinant slice for a determined interface and
the whole ordered application otherwise.

Requirements in one signature are compared in source order. Identity-equal
complete applications are `constraint.duplicate-requirement`. Identity-equal
interfaces and keys with different dependent tuples are
`constraint.determination-conflict`. A public global may require only public
interfaces. A private global may also require a private interface declared in
its own module.

The judgment below constructs the checked constrained scheme for either an
equational or operational global signature. `requirement_key` is the complete
application for a no-edge interface and only its determinant slice otherwise;
dependent-only variables remain quantified.

```sequent
WF-Global-Signature :=
  parameters = bind_signature_parameters(explicit_binders, value_type, requirements)
  DELTA = kinds(parameters)
  DELTA; empty_OMEGA; XI |- value value_type ok
  for each requirement, requirement is a resolved interface application
  for each requirement, DELTA; empty_OMEGA; XI; IOTA |- requirement ok
  requirements have no duplicate complete applications
  determined requirements for the same InterfaceId have no equal-key,
    unequal-dependent pair
  for each requirement,
    free_type_variables(requirement_key(requirement))
      is a subset of free_type_variables(value_type)
  visibility = public implies every required interface is public
  checked_scheme = ConstrainedScheme(parameters, requirements, value_type)
  ===>
  module |-signature visibility name : value_type where requirements ⇒ checked_scheme
```

Requirements remain explicit on module-level signatures. Body checking never
infers a requirement and adds it to a checked global or export summary.
Equational and operational presentations with the same value type and
requirements produce the same constrained scheme. The checked scheme retains
the ordered `(TypeVariableId, Kind)` records rather than a second authoritative
kind representation.

A method with an absent parameter list and another free variable, or a method
that omits any required interface parameter, is
`interface.method-parameter`. The
absent-list check precedes any deferred invalid application-kind failure.
Present-list kind failures belong to kind checking. After kind checking
succeeds, the required-parameter check precedes outer decomposition; a method
whose outermost constructor is not `Function` is
`interface.method-not-function`. Duplicate
complete requirements are `constraint.duplicate-requirement`; equal determined
keys with unequal dependent tuples are `constraint.determination-conflict`;
an undetermined key variable is `constraint.undetermined-parameter`; and a
public signature that exposes a private interface is
`constraint.private-interface`.

## Implementations

An implementation head fixes one complete interface application. When the
declaration has an explicit binder list, that list must be an ordered bijection
with the free variables across the complete head vector, and its order becomes
head-parameter order. A listed binder absent from the head is
`resolve.unused-type-parameter`; an unlisted free head variable is
`resolve.unknown-type`; and duplicate explicit binders are
`resolve.duplicate-type-parameter`. When the declaration omits the list, free
uppercase variables in the head become ordered rigid parameters in first-
occurrence order across all arguments, each fixed to kind `Type`.

For a determined interface, the selection key is the determinant slice of the
complete application. Without an edge, the selection key is the complete
application. A generic head is `impl.variable-head` only when every selection-
key argument is a bare type variable. The dependent-head free variables must
be a subset of the key free variables; otherwise admission fails with
`impl.determination-coverage`.

A prerequisite cannot bind a new parameter: every free variable in its
complete application must already occur somewhere in the complete head. A
prerequisite-only variable remains `impl.prerequisite-variable` rather than
becoming an implicit binder. Prerequisites are compared in source order: each
current prerequisite is compared with earlier prerequisites in their source
order, complete identity before key identity. The first classified pair owns
the failure. Complete identity is `constraint.duplicate-requirement`; an equal
determined key with a different dependent tuple is
`constraint.determination-conflict`.

The orphan rule admits an implementation in a module that owns the interface
or an outer nominal constructor of one selection-key argument. A nominal nested
below a foreign outer constructor does not establish ownership. Primitive and
structural key arguments have no nominal owner, so only the interface owner can
implement such a key. Dependent arguments do not contribute orphan ownership.
An outer `newtype` is nominal for this rule exactly like ordinary data.

After freshening and alpha-normalizing a generic implementation, compare the
current selection-key tuple with each non-ground prerequisite selection-key
tuple. The tuples must have equal width. Each prerequisite component must be
identity-equal to or a strict syntactic subterm of the corresponding head
component, and at least one component must be strict. The comparison uses
resolved structure and identities. A ground prerequisite is exempt; a cycle
made only from ground complete applications is detected later during
selection. A public implementation must implement a public interface and may
name only public interfaces in its prerequisites.

These premises admit an implementation header. `owner` returns the defining
module of an interface or an outer nominal constructor, when one exists. Header
checking performs application arity before positional kinds; prerequisite pair
classification; variable-head, containment, determination-coverage, orphan,
decrease, and privacy checks in that order.

```sequent
WF-Implementation-Header :=
  parameters = bind_head_parameters(explicit_binders, head_arguments)
  DELTA = kinds(parameters)
  DELTA; empty_OMEGA; XI; IOTA |- constraint interface(head_arguments) ok
  for each prerequisite,
    DELTA; empty_OMEGA; XI; IOTA |- prerequisite ok
  prerequisites have no duplicate complete applications
  determined prerequisites for the same InterfaceId have no equal-key,
    unequal-dependent pair
  selection_key(head) is not an all-bare-variable tuple
  free_type_variables(prerequisites) is a subset of free_type_variables(head)
  free_type_variables(dependent_slice(head))
    is a subset of free_type_variables(selection_key(head))
  module = owner(interface)
    or module owns an outer nominal of selection_key(head)
  for each non-ground prerequisite,
    decreases(selection_key(prerequisite), selection_key(head))
  visibility = public implies interface and prerequisite interfaces are public
  checked_header = ImplementationHeader(
    visibility, parameters, interface, head_arguments, prerequisites)
  ===>
  module |-impl visibility interface<head_arguments> where prerequisites
    ⇒ checked_header
```

Before admitting an implementation, establish the applications implied by
its complete head. Use its checked prerequisites and ordinary visible
evidence. Withhold the implementation being established and mark its head
active during recursive selection. A path that needs the application being
established without an independent premise fails with `constraint.cycle`.
An implementation's expanded prerequisites follow the ordinary prerequisite
admission rules.

An implementation supplies every interface method exactly once and supplies no
other method. Contiguous equations with one method spelling form one method
definition. Method groups may appear in any order, but each definition checks
against its interface method type after simultaneously substituting the
complete head vector for the interface parameter vector and retaining the
method parameters. The implementation head and method parameters stay rigid as two ordered, distinguishable
sequences. Source equations do not inherit or bind the interface method's
parameter spellings. All ordinary globals and implementation methods in one
module share one simultaneous recursive scope.

Substitution acts on occurrences inside the method domain and codomain without
changing the outer `Function` constructor. The resulting `expected` type is
therefore callable when the positive-pattern equation group checks against it.

A generic implementation method has the conceptual checked scheme shown below.
Each prerequisite contributes its interface's method positions in prerequisite
and interface declaration order.

```text
forall implementation_head_parameters method_parameters.
    evidence(prerequisite_1) ->
    ... ->
    evidence(prerequisite_n) ->
    substituted_method_value_type
```

The membership judgment compares resolved method identities before any
implementation body is checked. The method-typing judgment then checks each
grouped definition against its substituted required type.
`GAMMA |-equations group ⇐ expected` applies the equational-clause typing,
usefulness, and exhaustiveness rules to the complete method group and returns
the pending obligations on its constrained-term occurrences. `close_and_select`
uses the selection judgment below to fill every such occurrence in source order.
Here and in the global judgments, that helper also uses each occurrence's
retained lexical evidence scope, not the scope at closure time.

A scoped evidence declaration establishes the applications implied by its
head using the preceding evidence scope before its methods become evidence.

```sequent
family implementation-method-checking:
  WF-Implementation-Membership :=
    declared_methods(interface) = required_methods
    grouped_methods(body) contains every required method exactly once
    grouped_methods(body) contains no method outside required_methods
    ===>
    |-impl-membership interface<head_arguments> { body } ok

  T-Implementation-Method :=
    method<method_parameters> : method_value_type in declared_methods(interface)
    expected = simultaneous_substitute(
      interface_parameters, head_arguments, method_value_type)
    head_parameters = ordered rigid parameters of head_arguments
    current = the exact current implementation header and identity
    abstracts = ordered abstract evidence for current.prerequisites
    head_parameters followed by method_parameters is the checked scheme order
    head_parameters are rigid while checking the method
    method_parameters are rigid while checking the method
    GAMMA; abstracts; current; effective
      |-equations grouped_methods(body, method) ⇐ expected, obligations
    close_and_select(abstracts, current, effective, empty_active, obligations)
      = selections
    ===>
    GAMMA; effective |-impl-method grouped_methods(body, method)
      ⇐ expected, selections
```

The abstract evidence in `T-Implementation-Method` has one requirement identity
per declared prerequisite in order. Substitution preserves kinds, so replacing
the interface parameters with the already checked head arguments leaves the
method value type at kind `Type`. Exact current-implementation selection may
use only the same rigid head and that abstract prerequisite evidence. A direct
recursive occurrence of this implementation method reuses its rigid method
arguments; a different instantiation is `type.polymorphic-recursion`. Other
method occurrences instantiate their declared schemes normally. Closing the
method fixes each selection but leaves its occurrence private until module
inference closure freezes the zonked interface and method arguments. The
`selections` output denotes those pending structural fields, not a detached
selection vector.

A public implementation that exposes a private implemented or prerequisite
interface is `impl.private-interface`. An all-variable selection key is
`impl.variable-head`; a prerequisite-only variable is
`impl.prerequisite-variable`; dependent coverage failure is
`impl.determination-coverage`; an owner violation is `impl.orphan`; and a
non-decreasing generic prerequisite is
`impl.prerequisite-not-decreasing`. Missing, repeated, and extra method groups
are `impl.missing-method`, `impl.duplicate-method`, and `impl.extra-method`.
Method body failures retain the existing `type.*`, `pattern.*`, and
`coverage.*` reasons.

The effective implementation environment of a module contains all its local
private and public implementations plus only the public implementation facts
selected by its targeted `impl Interface` items. A selector operates on its
direct dependency summary's public implementation closure, so it may select a
fact declared by that dependency or re-exported through it. Complete imports
and targeted name items admit no implementation facts. Multiple selected
routes to one stable implementation identity deduplicate before comparison.
The [name-resolution rules](name-resolution.md#imports-and-namespaces) choose
one deterministic effective route independently from any public re-export
route.

Every pair of distinct implementation heads for one interface in the effective
environment is freshened independently, preserving every binder kind. Matching
and unification use kind-preserving first-order application structure. If the
selection keys do not unify, the pair is coherent. If the keys and complete
applications unify, the environment is rejected with `impl.overlap`. If the
keys unify but the complete applications cannot unify, it is rejected with
`impl.determination-conflict`. For an interface without an edge, the key is the
whole application, so this reduces to the predecessor overlap rule.
Prerequisites, source order, dependency order, and import order never select a
winner. Header admission precedes environment construction, so an invalid local
header reports its own failure and cannot cause a secondary coherence failure.
The first module whose effective environment combines the two distinct facts
owns the failure and publishes no summary. Membership and bodies are checked
only after coherence succeeds.

```sequent
WF-Effective-Implementations :=
  local = admitted_local_impls(module)
  selected = selected_public_impls(implementation_items(module), dependency_summaries)
  effective = local union selected
  effective is deduplicated by stable implementation identity
  for each distinct pair for one interface,
    not unifies(freshen(selection_key(left)), freshen(selection_key(right)))
  ===>
  module |-implementations effective coherent
```

## Scoped exact evidence

A sequential `with Interface<arguments> { methods }` supplies one exact complete
application. Its arguments must be explicit, well-kinded, and inference-free;
enclosing rigid parameters are permitted. At least one active local nominal
must occur structurally in its selection key: all arguments for an interface
without a determination edge, or just the determinants otherwise. A local
nominal beneath another constructor counts. Occurrence only in a dependent
argument does not count. No head matching or representation-derived evidence
is introduced, and module implementation coherence and orphan rules are unchanged.

Two simultaneously active sources for the same interface cannot have
identity-equal keys. Identical complete applications are `evidence.duplicate`;
equal keys with unequal dependent tuples are `evidence.determination-conflict`.
Disjoint scopes may supply different methods for the same nominal identity.
Nested distinct nominal identities remain distinct keys.

The declaration supplies every interface method exactly once. Contiguous
equations form groups as in an implementation; groups may appear in any order.
Check membership before checking bodies. Substitute the complete interface
arguments into each required method type and check its equations with fresh,
independent rigid method parameters in declared order and kinds. Their spellings
do not enter the body's source type namespace. Existing pattern, coverage,
contextual checking, and closed effect-row rules apply unchanged.

Bodies see the preceding term and evidence scopes and retain the enclosing
definition's abstract and exact-current contexts. The new source is unavailable
in every supplied body, so it grants no implicit self or sibling selection.
Preceding ordinary values and recursive functions may be captured. Admit the source only after every supplied method checks.

Lexical evidence follows these ordinary checks and carries no required
interface-law witness. Law-based proof use requires a witness from the
exact selected evidence.

The source is available in the following block remainder, including bodies
defined there. Each pending occurrence retains that original lexical scope
through inference closure; leaving the block does not change its selection
context or force early closure. New occurrences outside cannot select it.
A checked closure may retain the selected ordinary method functions and their
captures. A selected `N -> Int` method can leave an inner evidence block while
an enclosing `N` remains active. At the nominal boundary, existing outward
type, row, scheme, requirement, and inferred-binding escape checks still apply.
An identity-free closure may cross that boundary. No lexical evidence fact is
exported through a scheme, inferred requirement, summary, import, or package.

This complete module is rejected with `evidence.missing-local-key`: a nominal
introduced at module level is not an active local nominal.

```ash
interface Read<A> {
    read : A -> Int
}

newtype Token = Token(Int)

main : Unit -> Int
main () = {
    with Read<Token> {
        read ignored = 42
    }
    read(Token(0))
}
```

## Constraint satisfaction and checked evidence

Evidence selection uses exact nominal identities. A `newtype` representation
supplies no interface evidence for its owner: an implementation for the
representation does not satisfy a goal for the `newtype`, and wrapping or
unwrapping does not copy, lift, or select evidence.

Instantiating a constrained term creates one evidence obligation for each
requirement in source order. A method occurrence creates one obligation with a
complete application. Ordinary kind-aware bidirectional unification runs before
interface improvement.

Before improvement mutates inference state, the checker takes one fixed
snapshot of the authored determined obligations whose complete determinant
keys contain no unsolved inference variable. It visits only those obligations, once, in
source order. For each, the first applicable source is:

1. an abstract requirement with the same interface identity and identity-equal
   zonked key;
2. the exact current implementation with that key;
3. the lexical source with an identity-equal key in the occurrence's original
   scope; or
4. the unique visible implementation whose independently freshened key
   kind-preservingly first-order matches the known key.

The source supplies its complete dependent tuple. Improvement is mandatory
when a source exists, even when ordinary typing already fixed every dependent.
The checker transactionally unifies the whole supplied tuple with the pending
application. A disagreement is `constraint.determination-conflict` and
publishes no partial inference solution. Improvement never guesses or refines a
key, reverses an edge, inspects prerequisites, constructs evidence, records a
selection, repeats to saturation, or unlocks an obligation outside the fixed
snapshot. It creates no cross-obligation or cross-requirement propagation.

After improvement, the owning closure begins root selection only when the
complete goal is zonked and contains no inference variable. Snapshot eligibility
gates only pending determined occurrence roots at their owning closure. Such a
root must have belonged to the fixed snapshot. An unresolved key, a known key
with no source and an unresolved dependent, or a pending determined root outside
the snapshot is `constraint.ambiguous`. An eligible inference-free complete root
with no matching evidence source is `constraint.unsatisfied`. A pending root for
an interface without an edge does not participate in the snapshot and retains
the predecessor full-application gate.

Implied applications are complete goals selected after improvement and full
substitution of their source requirements. They do not participate in the
authored snapshot. The checker compares the instantiated requirement product
for incompatible determinations before admitting the call.

After that root gate succeeds, the evidence-selection judgment below carries no
snapshot context. A prerequisite generated by concrete selection has already
been substituted to a complete application. It uses ordinary full-application
selection and full-application active-cycle detection without snapshot
membership.

In particular, lexical `R<N, Int>` conflicts with a pending root `R<N, Bool>`
during mandatory improvement. A recursively generated complete prerequisite
`R<N, Bool>` instead skips that different complete lexical application and may
use concrete evidence for `Bool`. Lexical evidence adds no key barrier to
recursive complete-goal selection.

A concrete implementation candidate is freshened independently with its declared binder
kinds. First-order matching may substitute only that candidate's head
parameters, must preserve their kinds, and matches the complete application.
Matching cannot solve or refine a variable in the goal, synthesize a type
lambda, or use higher-order unification.

Selection receives the ordered abstract requirements of the current global or
implementation, an optional current implementation, the occurrence's lexical
sources, the effective
implementation environment, an active-goal set, and one resolved complete
interface application. It does not receive the determination snapshot; the
owning closure has already applied that gate to the pending root. Selection
considers sources in this order:

1. An identity-equal complete abstract requirement from the current definition.
2. Exact current-implementation evidence for an implementation method's rigid
   complete head.
3. Identity-equal complete lexical evidence in the occurrence's original scope.
4. The unique matching concrete implementation in the effective environment.

Abstract and exact-current evidence therefore precede lexical evidence, which
precedes a matching generic concrete implementation. Exact current evidence
uses the current implementation's already-abstract prerequisite evidence; it
does not freshly instantiate the implementation or select its prerequisites
again. The general concrete branch excludes the current implementation. A
concrete match may substitute only that implementation's bound head parameters.
It selects prerequisites recursively in declaration order.

The rules below describe successful selection. `earlier_source_absent` means
that the preceding entries in the ordered search above did not apply.
`select_all(abstracts, current, lexical, effective, active, goals)` applies this same
selection judgment to `goals` in order with the supplied abstract, current,
lexical, effective, and active contexts. It returns the corresponding ordered evidence
sequence and never consults the determination snapshot.

```sequent
family evidence-selection:
  Select-Abstract :=
    goal contains no inference variable
    requirement = identity_equal_complete_requirement(abstracts, goal)
    ===>
    abstracts; current; lexical; effective; active |- goal
      ⇓ Abstract(requirement, interface_methods(goal.interface))

  Select-Current-Implementation :=
    goal contains no inference variable
    no identity-equal complete abstract requirement exists
    current has the same interface and exact rigid complete head as goal
    ===>
    abstracts; current; lexical; effective; active |- goal
      ⇓ Implementation(current, identity, abstract_prerequisites, impl_methods(current))

  Select-Lexical :=
    goal contains no inference variable
    earlier_source_absent(abstracts, current, goal)
    source = identity_equal_complete_source(lexical, goal)
    ===>
    abstracts; current; lexical; effective; active |- goal
      ⇓ Lexical(source, interface_methods(goal.interface))

  Select-Concrete-Implementation :=
    goal contains no inference variable
    earlier_source_absent(abstracts, current, lexical, goal)
    goal is not in active
    unique_kind_preserving_match(effective excluding current, goal)
      = implementation, substitution
    prerequisite_goals = substitute(substitution, implementation.prerequisites)
    select_all(abstracts, current, lexical, effective, active union {goal}, prerequisite_goals)
      = evidence
    ===>
    abstracts; current; lexical; effective; active |- goal
      ⇓ Implementation(implementation, substitution, evidence, impl_methods(implementation))
```

The matching substitution is applied to every prerequisite before recursive
selection. Sibling prerequisite goals preserve declaration order, share the
same abstract, exact-current, lexical, and effective environments, and keep their parent
goal active until their ordered selections complete. The implementation-header
containment rule ensures that substituting a complete matched head also makes
each prerequisite free of inference variables. These recursively created goals
were never pending occurrence roots and therefore need no snapshot membership.

If the concrete branch re-enters an active canonical complete interface
application,
selection reports `constraint.cycle`. If no implementation matches, it reports
`constraint.unsatisfied`. Coherent effective environments ensure that concrete
selection has at most one matching implementation after identity
deduplication. Candidate enumeration consults only the effective environment.
An implementation that is private in another module, or public but absent
because no implementation item selected an authorizing direct or re-export
route, contributes no candidate. Without another evidence source, the
obligation is `constraint.unsatisfied` at its constrained occurrence, and that
occurrence owns the failure.

For a name-only import, deterministic related labels identify the original
method or constrained-global declaration, the name import used by the
occurrence, and the owning interface. They do not reveal a private or
unselected implementation. If a selected implementation fails because one of
its prerequisites is unsatisfied, the labels additionally identify the
original implementation and method declarations and every import hop of the
chosen authorization route in order.

A local generalized function cannot acquire a new requirement.
For an eligible unannotated anonymous-function initializer, typing closes and
selects every obligation before `generalize_local` chooses generalized
inference variables. An obligation containing a would-be generalized variable
is therefore ambiguous. Other local forms remain monomorphic and close their
obligations at the enclosing global or implementation method. Recursive
constrained globals reuse their declared abstract requirements and cannot gain
polymorphic recursion.

Checked selections have three forms. Each root retains one complete
interface application. An abstract selection records its requirement identity
and ordered interface methods. A lexical selection records its distinct
source identity and ordered interface methods. An implementation selection records the stable
implementation identity, its head substitution, its ordered
prerequisite selections, and its implementation-method identities. These are
compiler annotations, not source values or runtime dictionaries.

```text
EvidenceSelection =
    Abstract(requirement, methods)
  | Lexical(source, methods)
  | Implementation(implementation, substitution, prerequisites, methods)
```

Every resolved method or constrained-global occurrence owns one structural
evidence field. A method field has one position for its interface requirement
and retains the exact `MethodId`, complete zonked interface arguments, ordered zonked
method arguments, checked occurrence type, and selection. A constrained-global
field follows the global signature's requirement order. The first closure that
owns an occurrence fixes its selection. An eligible unannotated anonymous-
function initializer closes before `generalize_local`; every other local
occurrence closes with its enclosing global or implementation method.

Selection may finish before the complete module substitution is closed. The
field therefore remains private pending state until whole-module inference
closure zonks every retained argument. Publication preflights and freezes all
occurrence fields atomically; an unsolved argument or any earlier failure
publishes neither a checked module nor a summary. The frozen field remains on
the checked definition returned by `T-Module`. Static checking neither joins a
detached selection list by source span nor repeats implementation selection.

The executable test
`static_semantics_generic_prerequisite_evidence_example_is_executable` checks
that a concrete generic implementation receives evidence for its strict-
subterm prerequisite:

```ash
type Option<A> =
    None
    | Some(A)

interface Equal<A> {
    equal : (A, A) -> Bool
}

impl Equal<Int> {
    equal (left, right) = left == right
}

impl Equal<Option<A>> where Equal<A> {
    equal (None, None) = true
    equal (Some(left), Some(right)) = equal(left, right)
    equal _ = false
}

main : Unit -> Bool
main () = equal(Some(1), Some(1))
```

The executable test
`static_semantics_determined_generic_prerequisite_uses_recursive_complete_selection`
checks that a determined prerequisite created by concrete selection uses the
ordinary recursive path rather than the pending-root snapshot gate:

```ash
type Option<A> =
    None
    | Some(A)

interface Measure<Key, Result> where Key -> Result {
    measure : Key -> Int
}

impl Measure<Int, Int> {
    measure value = value
}

impl<A> Measure<Option<A>, Option<A>> where Measure<A, A> {
    measure value = 42
}

main : Unit -> Int
main () = measure(Some(1))
```

## Globals and modules

A procedural syntax transformer is an unconstrained, monomorphic global of its
defining module. Its domain and result are the canonical syntax `Input` and
`MacroResult`; its closed latent row contains only the optional canonical
syntax `Ops` effect. Admission checks the actual
function type and does not add effect subtyping. A template's substituted
output and a transformer's admitted output receive the ordinary checks in
this chapter. The compile-time boundary is described in
[syntax expansion](syntax-expansion.md#transformer-execution).

An equational global signature must expose at least as many arrow layers as
each clause has patterns. The patterns receive those domains in order, and the
body checks against the remaining codomain. An inline operational header
supplies its domain and computation result directly. One typed parameter gives
that domain; multiple typed parameters combine into one tuple domain. Each
presentation contributes one rank-1 constrained scheme. All local global
schemes form `GAMMA_G` before any ordinary global or implementation method body
is checked.
Imported schemes come from immutable summaries of direct dependencies.

For these rules, `close_and_select` traverses the named obligation sequence in
source order with the supplied abstract, current, effective, and active
contexts. It fixes each pending occurrence selection and returns the ordered
pending fields retained by the body-checked definition. A global's abstract
context is its declared requirements, its current-implementation context is
absent, and its initial active-goal set is empty. The `selections` output does
not denote a separate side collection; `T-Module` owns its later atomic
publication after inference closure.

The notation leaves occurrence-owned lexical contexts implicit here. Each
pending field supplies the lexical scope retained at its own occurrence;
`close_and_select` does not substitute the scope at closure time.

```sequent
family global-typing:
  T-Equational-Clause :=
    patterns ⇐ domains => bindings
    useful(previous_clauses, patterns, domains)
    GAMMA, bindings; abstracts; current; effective
      |- body ⇐ codomain ! effects, obligations
    ===>
    GAMMA; abstracts; current; effective |-clause name patterns = body
      ⇐ Function(domains, codomain ! effects), obligations

  T-Equational-Global :=
    checked_signature = forall parameters. requirements => definition_type
    definition_type = Function(domains, codomain ! effects)
    abstracts = ordered abstract evidence for requirements
    current = none
    effective = module's effective implementation environment
    parameters are rigid while checking clauses
    for each clause_i in source order,
      GAMMA; abstracts; current; effective
        |-clause clause_i ⇐ definition_type, obligations_i
    obligations = concatenate(obligations_i in source order)
    exhaustive(clauses, domains)
    close_and_select(abstracts, current, effective, empty_active, obligations)
      = selections
    ===>
    GAMMA; effective |-definition signature; clauses
      ⇒ name : checked_signature, selections

  T-Operational-Global :=
    checked_signature
      = forall parameters. requirements => Function(domain, codomain ! effects)
    definition
      = fn name(header_pattern : domain) -> codomain ! effects where requirements { body }
    abstracts = ordered abstract evidence for requirements
    current = none
    effective = module's effective implementation environment
    parameters are rigid while checking the header and body
    header_pattern ⇐ domain => bindings
    exhaustive([header_pattern], domain)
    GAMMA, bindings; abstracts; current; effective
      |- body ⇐ codomain ! effects, obligations
    close_and_select(abstracts, current, effective, empty_active, obligations)
      = selections
    ===>
    GAMMA; effective |-definition definition
      ⇒ name : checked_signature, selections
```

`T-Equational-Clause` checks one clause against the monotype opened from the
global signature. `T-Equational-Global` checks every contiguous clause under
the same rigid parameters and requires the complete group to be exhaustive
under the shared coverage relation. The global conclusion closes that scope by
retaining its outer parameters and ordered requirements. An empty parameter
sequence and empty requirement sequence produce a monomorphic unconstrained
scheme.

The definition judgments check parameters and bodies but do not determine
global visibility. While definition `i` is checked, its own environment entry
is the opened monotype plus its abstract requirements. Recursive
self-occurrences therefore use the same rigid arguments and abstract evidence.
Other local and imported globals remain constrained schemes and instantiate
freshly. For an operational global, one typed source parameter is
`header_pattern`; two or more typed source parameters normalize to one tuple
pattern and one tuple domain. Singleton exhaustiveness requires that pattern to
be irrefutable.

Module checking receives resolved identities and headers. Imports use the
immutable body-free nominal, binder, scheme, effect, interface, and
implementation facts checked by each defining module before publication.
The importer checks its new routes, namespace and identity collisions,
availability, coherence and required hidden dependency closure. An alias,
facade, opacity boundary, transitive route, or dependency diamond cannot
recompute a defining kind or effect identity.

After resolution allocates all nominal and parameter identities, kind
checking derives and freezes every module-level nominal constructor kind and every
canonical interface parameter vector and interface determinant
record. Imported primitive facts and authenticated local native signatures supply
the identity and parameter authority needed while checking computation rows in
module-level constructor payloads and `newtype` representations. Those checks
include nested effect-instance arity, positional argument kinds, and row
formation in combined cross-declaration source and structural type order. Only
after all those types are kind-correct does checking construct and traverse the
module-level newtype-only representation graph. It then completes
global-signature, interface, implementation-head, and prerequisite checks in
deterministic dependency, declaration, binder, and type traversal order. No
body or public summary can observe a partially admitted kind or effect registry
or representation graph. Local-newtype representations are kind-checked under
their enclosing type scope when resolved-kind checking visits body annotations
in source order; they are not vertices of that module representation graph.

The remaining static stages check interface declarations and admit
implementation headers, build and check the effective implementation
environment, check exact method membership, then check ordinary globals and
implementation method bodies in deterministic source and method order.
`THETA` is the accumulated kind-preserving first-order substitution described
above. Resolution has already staged the name and implementation facts selected
by public imports, but none enters a summary until all these checks succeed.

```sequent
family module-and-program-typing:
  T-Module :=
    imported kinded facts come from checked direct dependency summaries
    allocate all local nominal and declaration-parameter identities
    XI = imported nominal kinds plus derived local nominal kinds
    PHI = checked imported primitive requirements plus authenticated local native signatures
    IOTA = imported interface parameter vectors and determinant positions
      plus pre-frozen local interface parameter vectors and determinant positions
    for each module-level constructor payload and newtype representation in combined order,
      DELTA; empty_OMEGA; XI |- value type ok
    the module-level newtype-only representation graph is acyclic
    local-newtype representations pass resolved body-annotation kind checks in lexical scope
    GAMMA_D = checked kinded schemes imported from direct dependency summaries
    for each local interface, |-interface interface ok
    admitted_impls = admitted local implementation headers
    selected_impls = explicitly selected implementation facts from dependency summaries
    effective_impls = effective(admitted_impls, selected_impls)
    module |-implementations effective_impls coherent
    for each local implementation, |-impl-membership implementation ok
    GAMMA_G = all local schemes accepted by WF-Global-Signature
    GAMMA_M = checked schemes for all local implementation methods
    for each ordinary global or implementation method in deterministic source and method order,
      GAMMA_D, GAMMA_G, GAMMA_M |-body definition ok
    every inference variable allocated by these premises is in domain(THETA)
    checked_definitions
      = freeze_occurrence_evidence(body-checked definitions, apply(THETA))
    nominal payload permissions and checked definition uses satisfy value-use checking
    freeze_module_and_public(module, checked_definitions, admitted_impls,
      staged public name and implementation re-exports, apply(THETA))
      = checked_module, summary
    ===>
    summaries(direct_dependencies) |-module module ⇒ checked_module, summary

  T-Program :=
    modules are in dependency order
    for each module_i,
      summaries(direct_dependencies_i) |-module module_i ⇒ checked_module_i, summary_i
    checked_program = checked_modules in dependency order
    main is a local checked scheme in entry
    main is monomorphic Function(Unit, result_type ! effects) with no requirements
    effects is a closed row containing only admitted native symbol instances
    closed(result_type)
    ===>
    |-program checked_program, entry ⇒ result_type
```

`T-Module` establishes all local global and implementation-method schemes
before checking any body, which creates one simultaneous recursive scope for
those definitions. Its inference premise closes inference over the complete
module, including types inferred only inside discarded expressions. All
retained schemes contain ordered `(TypeVariableId, Kind)` binders and a zonked
kind-`Type` body. `freeze_occurrence_evidence` preflights every staged
selection, zonks its interface and method arguments and occurrence type, and
publishes all fields together. It publishes none if any retained inference
variable or relationship is invalid.

`freeze_module_and_public` completes the lowered module graph, selected
evidence and anchors, closure layouts and capture contracts from
`checked_definitions`. It constructs the returned checked module and its
source-body-free checked summary in one atomic publication after the complete
module succeeds. Any failure publishes neither result. Public local
declarations, effects, and implementations retain the facts established by
their owning judgments. The summary retains public
kinds, effects and operations, and the hidden kind and identity closure
required by public schemes, constructors, effects, interfaces, ordered parameters and
determinant positions, ordered method binders and bodies, complete
implementation heads, prerequisites, and selected evidence. Publicly selected
name and implementation re-exports preserve the
checked facts and defining identities from their dependency summary while
adding the current public spelling or authorization hop. Any import admission,
kind, header, overlap, membership, body, inference-closure, or selection failure
publishes no summary. The [name-resolution
specification](name-resolution.md#imports-and-namespaces) defines the summary's
public facts, required hidden closure, access effects, and authorization routes.
Defining checks establish complete interface-application arity and positional
kinds before classifying detached prerequisite pairs. New combinations retain
the same current-then-earlier source order and complete-before-key identity
precedence as source header admission.
Publication also checks nominal usage permissions and all ordinary body uses
before issuing a summary. Opaque and hidden nominal facts retain their fixed
permissions for dependent checking; they do not grant constructor access.
Publication also completes capture inference and retains the inferred control
summary of each exported function value. These private summaries carry the
type and effect identities needed to check calls after specialization, without
importing or reinferring dependency source bodies. Capture failure publishes
neither a checked module nor its summary.

For every module-owned `newtype` identity retained by a summary, the canonical hidden closure includes
its declaration kind, ordered parameters, sole constructor identity and owner,
representation template, access, origin, and representation provenance. A
transparent projection exposes the source facts authorized by visibility;
opaque and private projections do not expose the representation or constructor.
Checked lexical facts remain separate from this summary closure, as specified
by [elaboration](elaboration.md#module-linking-and-entry-generation).

The completed checked modules become inputs to
[module linking](elaboration.md#module-linking-and-entry-generation). Linking
preserves their selected evidence and metadata without rechecking provider
bodies or selecting implementations again. It checks new link and entry
obligations, and the newly assembled Core receives independent validation.

`T-Program` checks each module after all its dependencies. The entry must
declare exactly one local `main`; an imported `main` cannot satisfy the
premise. Its checked scheme must have no type parameters, domain `Unit`, a
closed result and no requirements. Its latent effect row is closed and contains
only admitted native symbol instances. Ordinary module construction uses
managed storage; explicit native interpretation discharges required admitted
symbols. The final outer
expression has an empty row; the raw main application retains its complete row. Entry failures have this
order: missing local `main`, polymorphic scheme, wrong domain, inadmissible effect
row, open result, then constrained scheme. An ordinary outward effect, unresolved
row tail or unsupported effect requirement is `entry.main-effects`. This preserves
the relative order of the predecessor entry-shape failures. The closed
`result_type` is the type observed for the whole program, and `main` need not be
public. Every evidence obligation in a well-shaped `main` body must therefore
select concrete or scoped exact evidence at its occurrence; `main` supplies no
abstract requirements.

Semicolons in these judgments separate semantic fields and are not source
punctuation. Resolution has already ensured global-name freshness and
equational name agreement.

The executable test `static_semantics_operational_tuple_pattern_is_executable`
checks a destructuring operational parameter:

```ash
fn add((left, right) : (Int, Int)) -> Int {
    left + right
}

main : Unit -> Int
main () = add(20, 22)
```

## Failure ownership and constraint resources

The first judgment that can establish a failure owns it. Parsing owns malformed
`newtype` shape, parameter lists, and determination syntax. Resolution owns
duplicate names, `resolve.newtype-constructor-name`, inaccessible constructors,
duplicate interface binders, and unknown names in a determination side. Kind
checking owns invalid ordinary payload and newtype representation kinds.
Static nominal admission owns `newtype.recursive-representation` only after all
those payload and representation kind checks succeed. Interface-application
checking owns missing or extra arguments as `interface.argument-count` before
kind checking owns an arity-correct positional failure. Interface admission
owns an invalid partition as `interface.determination-parameter` and an
incomplete method seed as `interface.method-parameter`.

Value-use checking owns `type.value-usage` for forbidden omission, duplication,
capture, permission-erasing payloads and unsupported restricted combinations.
It follows ordinary type and evidence checks and precedes summary publication.
Exhaustion of its bounded work is a resource diagnostic. Independent Core
validation rejects forged permissions or bodies as internal validation failures.

For local `newtype`, resolution additionally owns sequential visibility and
lexical identity assignment; kind checking owns the representation under the
enclosing type scope. Ordinary source typing owns `type.local-nominal-escape`
after zonking at the declaration's outward boundary. An earlier name, kind, or
ordinary typing failure retains its existing ownership. Linked and Core
validation reject forged local facts and scope relations only after source
checking succeeds.

For local evidence, resolution, application arity, and positional kinds precede
local-key admission. A missing active local nominal in the key is
`evidence.missing-local-key`. Active-key duplicate or conflict checking follows,
then complete method membership, then method bodies. A missing method is
`evidence.missing-method`, a repeated group is `evidence.duplicate-method`, and
an unrelated group is `evidence.extra-method`. Existing type, pattern, coverage,
and improvement failures keep their owners.

Missing-key diagnostics label the new header. Duplicate and conflicting sources
label that header and relate the earlier header. Missing methods label the
header and relate the required interface method. Repeated groups label the
repeated name and relate the earlier group name; extra groups label that name
and relate the interface declaration. Forged checked source or selection facts
are internal validation failures, not source diagnostics.

Parsing owns malformed computation rows. Resolution owns unknown primitive
requirements or operations, namespace and visibility failures, stable identity
assignment and row-tail scope.
Effect instance arity precedes positional kind checking. Kind checking owns
an invalid effect argument, row tail, or forbidden use of `EffectRow`.
Within a written type, an arity-invalid effect instance reports
`effect.argument-count` with expected and supplied counts, its complete
application and its original effect parameter declaration. A malformed
authenticated retained carrier remains a compiler failure.
Row formation owns a duplicate written member and an unsatisfied lacks fact.
Ordinary expression typing owns operation operand and latent-row failures.
Entry checking owns unsupported or open linked entry requirements.

Implementation requirement pairs, visibility, head, prerequisite, coverage,
orphan, and termination failures belong to header admission. Effective-
environment construction owns `impl.overlap` and
`impl.determination-conflict`. Method membership and bodies belong to their
respective checks. Improvement owns a dependent disagreement as
`constraint.determination-conflict`; ambiguity, cycle, and unsatisfied failures
belong to the closing improvement-and-selection path. Linked and Core
validation own forged retained carriers only after all source checks succeed.
Kind checking owns the first kind rule that can establish an invalid resolved
source type:

- `kind.not-applicable` means the function position of a type application did
  not synthesize a function kind;
- `kind.argument` means a type-application argument did not match the function
  kind's domain, or an arity-correct interface argument did not match its
  positional interface parameter kind; and
- `kind.expected-type` means an owning `K-Value-Type` check found a kind other
  than `Type`.

Each kind diagnostic retains the causal application, argument, or value-type
site, the declaration site when it explains the found kind, and structured
expected and found kinds. Rendering does not reconstruct these fields from
diagnostic text. An unavailable implementation item, an interface used as an
ordinary type constructor, or a file-wide import-name conflict remains a
resolution failure. Earlier parser and resolution failures are not reclassified
by static checking.

Within one source unit, causal precedence is:

1. parsing and recovery;
2. name resolution, including nominal and primitive identities and row-tail scope;
3. module-level constructor-payload and
   `newtype`-representation kinds in combined declaration and structural type
   order, including effect-instance arity, positional argument kinds, and row
   formation encountered within those types;
4. the module-level newtype-only representation-cycle pass;
5. complete primitive requirement applications, with arity before
   positional argument kinds and effect-row formation;
6. determination partition admission;
7. method-binder and method-kind checks, then method seed and function shape;
8. implementation prerequisites in current-then-earlier source order with
   complete identity before key identity, then variable-head, containment,
   determination coverage, orphan, decrease, and privacy;
9. effective-environment pair coherence;
10. implementation method membership and bodies;
11. per-occurrence ordinary and row unification, unresolved-key ambiguity, atomic improvement and dependent
    conflict, remaining dependent ambiguity, full-application selection,
    active-goal cycle detection, and unsatisfied evidence; and
12. whole-module inference closure, method ambiguity, capture checking, and
    publication, then entry checking, summary admission, linking, elaboration,
    and Core validation.

An earlier failure prevents publication to later boundaries. Existing
predecessor diagnostics within one listed family retain their internal order
unless a rule above narrows it. Traversal follows dependency, import, selector,
declaration, binder, type, requirement, and method order. Chosen authorization
routes follow their deterministic hop order, so one source program has a
deterministic first failure and label sequence.

One graph-wide interface-and-constraint work budget persists from dependency-
summary admission through effective-environment construction, header and body
checking, evidence selection, linking, and linked evidence validation. The
static stages charge proportional work before retaining or visiting interface
and implementation facts, each parameter and complete-application argument,
determinant position, selector expansion, effective and public route, summary
field, occurrence evidence field, coherence pair and key comparison,
improvement snapshot entry and candidate, obligation, selection candidate,
substitution, prerequisite edge, active complete goal, route hop, and linked
authentication fact. A retained simultaneous vector and any separately retained
owner index are charged independently before allocation. Validation of one
canonical improvement goal is charged once; each candidate and comparison
remains separately charged.
[Elaboration](elaboration.md#module-linking-and-entry-generation) defines the
link-retention and route-checking charges. Exhaustion at any stage is
`internal.resource.constraint-work`; validation has no separate resource
reason. Active-goal cycle detection precedes resource exhaustion for the same
retained selection work. Type inference, module construction, final assembly
and independent Core validation retain their own work accounting.

Effect syntax charges the existing syntax ledger. Effect and operation facts,
effect instances, computation codomains, row variables, row members, and lacks
facts charge the type-work ledger of the stage that visits or retains them.
Row equality, substitution, unification, union, weakening, and exact removal
charge each visited member, pending comparison, and lacks relation before the
work or retention occurs. Effect summaries, linked facts, and Core validation
charge their existing owning ledgers; they do not introduce a separate effect
budget. Exhaustion publishes no partial row, checked module, summary, or Core
program.
Capture-summary construction, composition, identity admission and validation
charge their existing owning work ledgers, including retained control and
type metadata, candidate comparisons and filtered scans. Capture queries use
finite control states and iterative walks; exhaustion publishes no partial
permission. A retry with sufficient work must agree with a fresh run.

Kind traversal, cloning, equality, hashing, rendering, substitution,
unification, matching, summary admission, validation, and disposal use
iteration or explicit bounded work stacks. Resolved kind checking,
elaboration, and retained kind cloning charge their owning type-work ledger.
Method binder records, schemes, instantiation arguments, substitutions,
adapters, and Core types also charge their owning type-work ledger; binder-list
syntax charges the syntax budget. Core construction and independent Core
validation retain separate cumulative ledgers.
Newtype declaration and constructor records, representation types and
substitutions, summary and linked facts, conversion nodes, generated binders
and functions, transform copies, and Core validation facts charge their
existing owning syntax, type-work, graph-wide, Core-construction, or
Core-validation ledgers. Every proportional allocation or traversal charges
before publication.
Lexical nominal and constructor names, canonical local facts, scope nodes,
and independent validator indices charge their owning ledger before allocation
or publication. Outward escape inspection charges the existing iterative type
and row traversal, including preceding binding types affected by inference.
Failure publishes no partial lexical registry or checked module; lexical scope
restoration and disposal remain iterative, and a fresh budget permits retry of
the same logical input. Local identities add no runtime resource ledger.
The module type-work ledger also owns newtype representation substitution and
graph construction and traversal. Each discovered representation occurrence,
retained edge or owner-index entry, pending-stack entry, and visited or active
entry charges before retention or traversal. This is not interface constraint
work. Exhaustion is `internal.resource.type-work`; it publishes no checked
module or summary. The partial graph is released iteratively, and the same
logical input may be retried with a replenished type-work budget.
Interface, implementation, evidence, and linked-authentication traversal or
comparison charge the graph-wide constraint budget; retaining a structural
type, substitution, kind, or binder-kind record additionally charges the
applicable type-work ledger. A kind node, unary application node, or
binder-kind record is charged before its owning visit or retention. Retaining
a record also charges the type and kind nodes it copies. Comparing a kind pair
charges one comparison unit in the traversal's owning ledger. A failed
operation publishes no partial checked fact or summary.

These ledgers are bounded compiler-resource policy. They do not add runtime kind
values or evaluator work, alter newtype erasure or effect evaluation, or make a
resource ceiling part of Ash value semantics.

Ash has no kind polymorphism, general higher-rank source values, explicit
source term type application, type lambdas, higher-order unification, broad
application-shaped local generalization, subtyping, implicit conversions,
explicit structural recursive-type operators, or polymorphic recursion.
Unauthenticated nested Core schemes remain invalid. Interfaces add no
associated declarations, associated-output projections or equations, multiple
or partial edges, neutral parameters, reverse or injective determination,
specialization, priority, default or negative implementations, inferred global
requirements, first-class dictionaries, runtime implementation lookup, or
interface-specific Core mechanism. Ordinary data declarations may refer to
themselves and to other nominal declarations in the same module; `newtype`
representations retain the narrower acyclic rule above. Recursive
global visibility does not cross a module boundary. The interface evidence
family is not effect-handler or provider authority, proof or proposition
evidence, common universal evidence, or an existential package. An effect row
is a computation requirement; primitive interpretation is authenticated
separately and is not inferred from interface determination.
