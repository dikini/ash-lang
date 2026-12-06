# CP-0045: First-order laws and contracts

- ID: `CP-0045`
- Status: accepted
- Related: [DN-0080](../design/DN-0080-late-stage-0-readiness.md),
  [DN-0081](../design/DN-0081-stage-0-laws-and-contracts.md),
  [CP-0044 (history)](https://github.com/dikini/ash-lang/blob/2b6a97dcd738a33485a4ab0ba34af392c06072d1/docs/proposals/CP-0044-algebraic-index-checking.md),
  [AD-0021](../decisions/AD-0021-revision-bound-compiler-services.md),
  [AD-0022](../decisions/AD-0022-on-demand-property-testing.md)

> This accepted proposal describes behavior to be delivered in Stage-0.

## Current behavior

Ash checks ordinary types, interface evidence, effects, value use, lexical
support, and Scope phases. Trace and Dimension have their own conversion
rules. The source spelling `==` can select an ordinary `Equal` method.
Named holes check candidates in the enclosing definition before publication.
The current language has no proposition, law, or contract judgment.
[Static semantics][static] · [Checked lowering][holes]

## Proposed behavior

### Logic

Propositions are static. A proposition can use truth, falsity, conjunction,
disjunction, negation, implication, equality, integer order, and explicit
universal quantification. It can match a logical data term on visible
constructors using exhaustive patterns. Proposition equality compares values
in the logical model and supports substitution. The proposed spelling is
`=` inside a proposition. Ordinary `==` still calls the resolved `Equal`
operation. An admitted Boolean operation can appear in the logic as a term.
Its result can be compared with `true`.

The admitted sorts are `Unit`, `Bool`, mathematical `Int`, ordered tuples
of admitted sorts, and fully applied unrestricted module data types whose
instantiated fields are admitted sorts. Check recursive data applications
at the same instantiation. Reject changing recursive type arguments and
payload graphs that reach an inadmissible sort. A nominal data type retains
its defining identity. An opaque admitted data sort can appear in logical
terms. Its constructors and payloads follow ordinary source access. The
checker can use the defining module's sort-admission fact without exposing
private fields. Local nominals, newtypes, callable values, restricted and
qualified values, and Scope-bearing types are outside the logical sorts.
Checking an abstract type parameter records a sort requirement and discharges
it at each concrete instantiation.

For a recursive data sort, the logical values are finite constructor trees.
Ordinary Ash may share subtrees or construct cycles. Sharing is admissible
when the reachable constructor graph is acyclic. A value of an admitted type
enters the logic only with a checked finiteness fact when its type can reach a
recursive payload graph. The fact follows value identity through immutable
bindings, constructors, tuple construction, projection, and matching. A
constructed value is finite if its fields are finite. A field reached by
matching or projecting a finite value is finite. At a join, every normal
incoming path must establish finiteness. Constructor-guarded recursive
initialization alone does not establish finiteness.

Contract callers establish argument finiteness before using the precondition.
Contract bodies take that fact at entry and establish result finiteness on
every normal return. A normal call can use checked result finiteness from the
exact selected callable under the same dependency rules as its postcondition,
or from a checked total application on finite arguments. Opaque values can
carry the defining producer's checked fact without exposing fields. The
checker refuses a crossing for which it has no checked finiteness fact.
Explicit assumptions may justify propositions but cannot establish
finiteness. Test case values at the boundary carry the same requirement.

Admitted term operations are constructors, visible matches, tuple construction
and projection, logical literals, mathematical integer addition, subtraction
and multiplication by an integer literal, and calls to admitted
total definitions. Identify primitive interpretations by resolved operation
and evidence. In particular, source `+` supplies integer addition only when
its selected evidence denotes that operation. Canonical base-256 split maps a
negative argument to `Negative` and a nonnegative argument to `Parts((q, r))`,
where `n = 256*q + r`, `q >= 0`, and `0 <= r < 256`.
[Primitive observations][split] · [Ordinary operator dispatch][operators]

An admitted total definition has first-order arguments and result, an empty
effect row, and a body in the logical term fragment. Admit exhaustive
matching, immutable local bindings, calls to previously admitted total
definitions, and direct self recursion on a fixed data argument. Every
recursive call passes a proper constructor subterm of that argument exposed
by matching. Descent starts on a finite logical value of the admitted sort.
Admit exact dependencies on demand before checking their callers.
Admission is independent of declaration and specialization order.
All other cycles, dynamic calls, native operations, and effect or
authority operations are outside the logical term fragment. This rule
establishes totality in the value model. Runtime resource refusal remains
observable, so a failed execution supplies no logical result.

### Laws and specialization

A module-level law declaration names a proposition. Its parameters are
ordered type parameters, immutable logical values, and operations with fixed
arity over admitted sorts. To use an operation parameter, apply it to its
full argument list. A proposition can refer to a law instance as an operand
with `law Name<T>(args)`. The `law` marker selects the law namespace.
The instance uses the same qualification, ordered arguments, and visibility
as a named proof's instance. It contributes the specialized statement.
Expand proposition references by resolved identity in an acyclic order.

For example, the proposed associativity form binds an operation in the
header and three arbitrary data values in the body.

```text
law Associative<A>(op : (A, A) -> A) =
    forall (x : A, y : A, z : A).
        op(op(x, y), z) = op(x, op(y, z))
```

In a specialization, substitute the types and values and bind each operation
to its resolved declaration, type arguments, and actual selected prerequisite
evidence. Check that the argument and result sorts are admitted and that the
operation has a total interpretation. Retain the universal binders after
specialization. For example, canonical integer addition gives an obligation
over all mathematical integers. Subtraction gives a different obligation
over the same sort. For a polymorphic check, an abstract admitted operation
can be a fixed uninterpreted symbol with the available named premises.

Check a universal goal using fresh arbitrary variables of its declared
sorts. A proof for that check establishes the universal proposition.
Instantiate a universal premise by capture-avoiding substitution of
well-sorted terms. The operation supplied to a law header is a fixed symbol
in the proposition. Universal quantification ranges over admitted data values.

The rules below show the one-variable cases. `GAMMA` contains sorted
variables and available premise instances. `K` is the set of named
assumptions used by the derivation. A fresh variable is absent from
`GAMMA` and from the assumptions in `K`. Using a proof at a particular
term preserves its trust dependencies.

```sequent
family universal:
  P-Forall-Check :=
    S is an admitted logical sort
    a is fresh for GAMMA and K
    GAMMA, a : S |- P[a/x] proved with K
    ===>
    GAMMA |- (forall x : S. P) proved with K

  P-Forall-Use :=
    GAMMA |- (forall x : S. P) established with K
    GAMMA |- t : S
    ===>
    GAMMA |- P[t/x] established with K
```

A law instance enters the premise context through a successful named
`prove` declaration, a checked interface guarantee, or an explicit
assumption. `prove` supplies the exact law instance and can name premise
instances in a `using` list. The checker discharges the obligation using the
rules below. A law declaration alone contributes a statement to instantiate.
For example, `prove addAssociative = Associative<Int>(canonicalAdd)` names
the checked instance for the resolved `canonicalAdd` operation. The name
can be selected as a premise after publication. Law, proof, and assumed
instance names follow module visibility. Aliases preserve defining identity.
In an interface body, `law Associative<A>(combine)` names a required
instance for the interface method `combine`. An implementation supplies its
proof at admission. Use `unsafe assume Associative<Int>(combine)` inside a
concrete `Combine<Int>` implementation to discharge that corresponding
requirement explicitly. Type arguments resolve in the implementation's
ordinary type scope. A type variable such as `A` uses an in-scope type
binding declared by the implementation.

An interface can require a named law specialized to its types, immutable
values, or method symbols. During implementation admission, instantiate the
requirement with the complete implementation head, resolved method body, and
its selected prerequisite evidence. Check each resulting proposition after
checking the methods and before publishing the implementation. A caller can
use the guarantee through that exact selected evidence, including abstract
evidence that already carries it. Exclude the pending guarantee and any
derived claim that depends on it from its premise context. Law instances
leave ordinary implementation keys, determination, and overlap rules intact.

A lexical `with` declaration follows ordinary evidence admission. It carries
no interface-law witness. A proof that uses an interface law still requires
the witness from its exact selected evidence.

### Function contracts

Global equational signatures and operational function headers can append
`requires P` and `ensures Q` after any ordinary `where` requirements.
They bind the whole argument as `arg`, and `ensures` also binds the normal
result as `result`. For clauses that destructure the argument, the proposition
can destructure `arg` using ordinary visible patterns. An omitted clause
means truth. For this Stage-0 profile, contracted callables have first-order
argument and result sorts and a closed empty effect row. Check their contract
bodies through direct calls, immutable bindings, and ordinary matches.
Reject contracted definitions with explicit Scope or continuation control
whose paths would cross the contract boundary. Ordinary uncontracted
functions keep their existing typing and execution rules.

Resolve and evaluate the actual argument once under the ordinary calling
rules. At checking time the call obligation uses the corresponding value
identity. The caller must establish the callee's `requires` at each call.
The definition checks its body with its own `requires` in scope and must
establish `ensures` on every normal return. A match arm gets the constructor
facts from that arm. Use a fact past a join when all incoming normal paths
justify it. A normally returning call supplies its instantiated result
contract on that path. Failure and divergence supply no return fact.
Totality for logical operations remains a separate judgment.

Apply the precondition rule to generated calls, including the executable
`main ()` call and generated test entries. Refuse admission when such a call
cannot establish the precondition. Require direct resolved uses of a
contracted callable in this profile. Refuse transport through a first-class
function value or alias that would erase the caller obligation. Within a
recursive call cycle, each call must satisfy the precondition. A proof may
use only already established contracts outside that cycle as normal-return
premises. [Current entry admission][entry]

### Checked derivations and assumptions

Local checking uses logical introduction and elimination rules for the
admitted connectives, checked universal introduction and instantiation,
equality reflexivity, symmetry, transitivity and congruence, visible
constructor rules, and sound linear integer normalization and bound
combination. Unfold an admitted total definition at a checked application
when the rule for its body applies. Use finite deterministic work and charge
before growing terms, arithmetic coefficients, or derivations. Use named
premises and bounded instantiation over terms in the goal and local context.
The check can leave a true proposition open. Report work exhaustion distinctly
from an established failure. No inductive proof rule or external solver is
required by this fragment.

An author can attach `unsafe assume` to an exact declaration or body
obligation. Bind it to the well-formed proposition, its operation and
evidence identities, and its source origin. At a body obligation it is
available only at the named site and the continuation where the corresponding
checked fact would be available. It supplies neither totality nor ordinary
type, effect, use, Scope, or foreign admission. A structured notice records
the assumption. Every derivation records the union of assumption identities
used by its premises. An undischarged or exhausted obligation remains open
unless the author explicitly assumes it.

A module-level `unsafe assume name = Instance` names the assumption for
that law instance. A contract header
may mark its postcondition `ensures Q by unsafe assume`. A block-level
`unsafe assume P` makes exactly `P` available for subsequent obligations in
that block and records its assumption identity. Its evidence is subject to
normal lexical and path scope. It is available for the enclosing function's
postcondition when that block returns normally in the function's result
position. Other paths do not acquire that premise. An assumption at an
implementation law site applies to the exact required instance. An assumption
whose site, sorts or references are invalid fails before it can enter any context.

The checker distinguishes a proof with an empty assumption set, a derivation
depending on assumptions, an explicitly assumed obligation, and an open
obligation. Under the allowing policy, the compiler can publish a checked
module with explicit assumptions and report them. Open obligations prevent
publication. The program's strict policy, exposed as `--deny-assumed`, rejects
every assumption in admitted modules of the transitive entry graph, including
private assumptions and assumptions in a dependency selected through an alias
or re-export. Choose a stable first cause and report origins and import paths.
Apply this policy after establishing the complete checked graph and before
execution, native emission, or serving any cached test result.

### Publication, erasure, and test interpretation

Publish a verified module only after ordinary module checks and the contract
producer have established the propositions, their statuses and their complete
assumption inventory. Public facts bind the proposition to its resolved
declaration, arguments, and evidence. A stable identity covers the semantic
facts that a dependent check uses. Keep source locations and import hops as
provenance. A changed proposition, proof status, or premise identity invalidates
any dependent check using it. A body-only inventory change must reach strict
program admission even if importer checking can be reused. Deduplicate by
assumption identity and retain the actual defining origins.

Contract proofs erase from executable Core. Keep audit facts in authenticated
producer metadata bound to the exact source checking basis and verified
artifact. Apply current policy to warm cached producers as well as fresh
ones. The Stage-0 contract profile supports source-backed verification and
matching private-cache reuse. Refuse explicit source-free export of a
producer using this profile until its proof status and assumption inventory
can be authenticated. A source-free artifact admitted by independent Core
validation alone is a runtime-only input. It carries no guarantee about the
proof status or assumption inventory of an original Ash producer. Reject
such an input for strict admission and for a graph using the Stage-0
contract profile. Stripping proof metadata cannot establish eligibility.
Ordinary Core validation checks the executable program's rules
independently. A digest identifies the checked inputs. Producer
correspondence needs verification against source or the results of an
authenticated producer check. [Module publication][entry]

For an explicitly requested property test, specialize the same proposition
to concrete case values and evaluate it over the actual observed result or
operation. After specialization and expansion of proposition references,
each leading universal binder receives a typed value from the case, in
binder order. Reject a property with a residual quantifier in its precondition
or oracle. An executable law instance binds all its operation parameters to
the operations named in the instance. A law without any operation parameters
can be tested without naming a subject. Static proofs can use those
propositions. A contract test first
evaluates its precondition and checks the
postcondition only after a normal return. A case outside the precondition
is discarded. Divergence, runtime refusal, and oracle exhaustion are
distinct from a false proposition. A test of a proposition may use a
separately well-typed subject with the same admitted sorts. It gains no
static evidence that the proposition holds. A guard may establish a call
precondition in the generated test entry only when the compiler checks its
correspondence to the logical proposition and the actual argument identity.
The executable test interpretation follows the same access rules as source
terms. Evaluate equality only where the relevant value observations are
available to the oracle. Mathematical subtraction in the oracle can use
canonical addition and multiplication by `-1`. The `Negative` branch of
canonical split on `x - y` recognizes `x < y`. This expresses the comparison
through existing execution operations and preserves any runtime resource
failure as a test outcome. Passing samples leave proof and assumption status
unchanged. [Tool execution contract][runner]

## Semantic delta

Add a first-order judgment for propositions and total logical operations.
Attach law obligations to interface implementation admission and
preconditions and postconditions to direct function checking. Bind checked
guarantees and assumption inventories to verified summaries, and apply the
selected assumption policy at program admission. Expose incomplete obligations
to the existing hole lowering and provide an explicit test interpretation of
concrete propositions.

## Affected specification areas

- [Syntax][syntax] and [name resolution][resolution] for declarations, binders,
  clause scopes, assumption sites, and imported law identities.
- [Static semantics][static] for logical sorts, totality, proof and contract
  judgments, interface admission, module summaries, and program policy.
- [Elaboration][holes] for inspection obligations, candidate substitution,
  contract erasure, and test entry generation.
- [Dynamic semantics][split] for the logical interpretation of admitted
  operations and its correspondence to concrete normal-return observations.

## Resulting specification truth

A checked derivation records the assumptions it used. Its proposition holds
in the specified first-order model under those assumptions. A checked call
satisfies its precondition and supplies its postcondition on normal return.
A published implementation's law applies to its selected evidence and
prerequisites. A successful program check under strict policy has an empty
transitive assumption inventory. Ordinary execution uses the existing runtime
after erasure.

## Interactions

Trace and Dimension continue to check by index conversion. The proposition
checker reads ordinary selected evidence and control facts. It supplies no
operational permissions or changes to type conversion. Named hole candidates
must finish their enclosing contract obligations before publication.
Test observations and verdicts are bound to executable inputs separately from
source-backed producer proof reuse. [DN-0082][inspection] · [DN-0084][qualification]

## Non-goals

SMT integration, general proof search, induction, function quantification,
optimization from laws, implicit premise creation, runtime precondition
assertions, untracked first-class contract transport, source-free proof
portability, and Stage-1 workload design are outside this proposal.

## Required evidence

1. Check canonical integer associativity and reuse it through an explicitly
   instantiated premise. Refuse the law for a total non-associative operation
   and refuse quantification over callable values. Show that selecting a
   different operation through the same spelling cannot reuse the proof.
2. Admit an interface implementation with a checked law and a consumer using
   it through its exact evidence. Refuse a wrong implementation, wrong
   prerequisite evidence, and a proof that depends on its own pending claim.
3. Check a provider/importer split contract. Accept `Parts` with a reconstructed
   input and in-range remainder and require `Negative` for negative input.
   Refuse a type-correct bad postcondition, a false call precondition, and a
   false generated entry precondition. A failing or diverging computation
   supplies no normal-return premise.
4. Refuse partial, divergent, foreign and unsupported callable terms in the
   logic. Check explicit structural recursion on a constructor subterm.
   Accept a finite recursive value with a shared subtree and refuse a cyclic
   ordinary value at a logical crossing.
   Exercise deterministic work exhaustion and a nearby obligation that fits.
5. Replay checked, assumed, and rejected hole cases. Verify producer and
   importer cache behavior after changing evidence, proof status, a private
   assumption, and display-only provenance. Refuse forged or omitted audit
   metadata. Re-encode an independent Core input without the private audit
   and cache key. The result can qualify only for runtime-only admission.
   Exercise allowing and strict policies through interpretation, native
   builds, and test-cache hits.
6. Execute the split proposition against an independently well-typed faulty
   subject. Retain and replay a generated counterexample. Compare the same
   concrete cases through Core and standalone ELF. Complete the end-to-end
   client workflow and the other connected Stage-0 acceptance cases.
   Test leading universal case binders and reject residual quantification,
   including a universal proposition under negation.
   [DN-0080][target]

[static]: ../../spec/static-semantics.md
[holes]: ../../spec/elaboration.md#checked-source-hole-lowering
[operators]: ../../spec/static-semantics.md#primitive-operations
[split]: ../../spec/dynamic-semantics.md#managed-construction
[entry]: ../../spec/static-semantics.md#globals-and-modules
[syntax]: ../../spec/syntax.md#grammar
[resolution]: ../../spec/name-resolution.md
[inspection]: ../design/DN-0082-source-hole-snapshots-and-candidate-checking.md
[runner]: ../design/DN-0083-stdio-compiler-harness.md#property-test-execution-and-replay
[qualification]: ../design/DN-0084-stage-0-bootstrap-qualification.md
[target]: ../design/DN-0080-late-stage-0-readiness.md#delivery-target
