# DN-0081: Stage-0 laws and contracts

- ID: `DN-0081`
- Status: exploring
- Related: [DN-0059](DN-0059-compositional-contracts-and-evidence.md),
  [DN-0073](DN-0073-refinement-types-and-local-entailment.md),
  [DN-0074](DN-0074-algebraic-indices-laws-and-program-calculation.md),
  [DN-0080](DN-0080-late-stage-0-readiness.md),
  [CP-0045 (history)](https://github.com/dikini/ash-lang/blob/358faa59803e24b349c398a7e4212dc94df5cf01/docs/proposals/CP-0045-first-order-laws-and-contracts.md)

> This note records an exploratory design.

The alternatives here explain the design behind the first-order fragment
delivered in Stage-0. The specification defines the current rules.
[Propositions and laws](../../spec/static-semantics.md#propositions-and-laws) ·
[Callable contracts](../../spec/static-semantics.md#callable-contracts)

## Question

What is the smallest checked contract fragment that helps write the compiler
and its library while preserving Ash's current operational judgments?

## Context

Ash already separates index equality, interface evidence, and structural value
use. Trace and Dimension solve equations over their own kinded terms. The
checker composes saturated use intervals over normal syntactic paths and
verifies lexical support and Scope phases. The surface operator `==` can
select user-defined `Equal` evidence. A mathematical equality for
specifications needs its own meaning, tied to admitted values or observations.
[Indices](../../spec/static-semantics.md#algebraic-indices) ·
[Value use](../../spec/static-semantics.md#value-usage-permissions) ·
[Scope rules][scope] ·
[Primitive operations](../../spec/static-semantics.md#primitive-operations)

## Constraints

- Specify logical observations before checking propositions about them.
  An empty effect row alone establishes neither termination nor totality.
  Arithmetic on mathematical `Int` and arithmetic on machine-width values
  have different rules.
- Keep contract checking independent of permissions, Scope phase transitions,
  row admission, representation, and FFI authority. A proof or an explicit
  assumption cannot discharge those judgments or remove a runtime check in
  this slice.
- Check with a finite, deterministic budget. Distinguish an invalid logical
  term, an undischarged goal, work exhaustion, and a checked derivation.
  Issue a counterexample only when validated against the applicable premises.

## Candidate directions

### Logic and total operations

Start with equality and order on supported first-order values, Boolean
connectives, and linear arithmetic over mathematical integers. Admit
immutable constructor and tuple observations as needed to state the split
contract. Give logical primitives a total specification interpretation.
Introduce universally quantified law declarations with rank-1 `Type`
parameters and explicit `forall` binders over first-order values. Keep the
two binding sites distinct. Declaration parameters select types, immutable
values, or pure and total operations of fixed arity. The body quantifies over
values of admitted first-order data sorts. Ash function values also have kind
`Type`, so admission checks the sort of each quantified variable after type
substitution. Operation parameters appear in applications at their fixed
arity. [Ash kind rules](../../spec/static-semantics.md#kinds-monotypes-and-schemes)

For example, the following uses schematic notation and logical equality.

```text
law Associative<A>(op : (A, A) -> A) =
    forall (x : A, y : A, z : A).
        op(op(x, y), z) = op(x, op(y, z))
```

Specializing the declaration fixes `A` and the resolved `op`, including
its selected prerequisite evidence, and retains the universal quantifier over
`x`, `y`, and `z`. For canonical integer addition, the resulting obligation
ranges over all mathematical integers. To check the universal claim, introduce
fresh arbitrary values for those variables and check the body. A declaration
names the proposition. A derivation or an explicit assumption establishes its
status.

Begin with a closed set of logical primitives and acyclic, total specification
helpers. Check the transitive call graph and definedness of every admitted
operation. Exclude native calls, state and control effects, partial
operations, and arbitrary executable callbacks in this fragment. Admit
structural recursion on an ADT only with a rule that checks decreases and
totality through each recursive edge. Comparing acyclic helpers with a small
structural recursion extension will show which Stage-0 properties need it.
`unsafe assume` presupposes a well-formed proposition and supplies no
termination evidence. [Verus mode and termination model](https://arxiv.org/abs/2303.05491)

### Function and interface obligations

For global signatures, including operational definitions, investigate
`requires` at each admitted call and `ensures` at every normal return. Check
the body with its preconditions in scope. At a call, instantiate the contract
with the actual value identities after argument evaluation. A successfully
returning call supplies its postcondition to that continuation. A failure,
divergence, or abandoned continuation supplies no such fact. A join keeps
only facts justified on every incoming normal path. Unsupported control shapes
require an explicit admission decision. Admission must check preconditions at
generated calls as well, including `main ()` and any other generated entries
within the contract profile. Refuse an entry whose generated call cannot
establish its precondition. `ensures` proves partial correctness
of executable functions, while total specification helpers have a separate
admission rule. [DN-0073](DN-0073-refinement-types-and-local-entailment.md#check-explicit-contracts-and-infer-local-facts)

Start with direct, resolved calls and named laws about concrete operations.
The next comparison instantiates an interface law for each admitted
implementation after checking its methods and prerequisite evidence.
An abstract caller can use the law of the particular evidence it receives.
Changing method selection or prerequisite evidence changes the relevant
instance. Keep law obligations out of `IOTA`, dispatch and `impl.overlap`.
Prevent an implementation from using its own pending guarantee to prove that
guarantee. Recursive contract use needs its own justified rule. The first
profile can reject circular contract dependencies and contract-bearing
callable escape through untracked aliases or higher-order arguments. Wider
transport needs checked contracts on those values. Ordinary unconstrained
function types cannot silently erase a caller obligation.
[Interfaces][interfaces] ·
[Implementations](../../spec/static-semantics.md#implementations)

### Local discharge

Stage-0 uses a compiler-owned derivation checker and bounded local discharge
for the admitted first-order fragment. SMT integration and Djinn/LJT-style
proof search are outside this scope. Specializing a law produces an
obligation. A checked derivation or an explicit assumption is required before
the law can supply premise instances.

Use an established universal law by substituting well-sorted terms for its
`forall` variables. Compare explicit named instantiations and a small checker
against bounded rewriting over the same equality rules. Start with ground
congruence, instantiated equalities, and deterministic matching against terms
already present in the goal and premises. Reflexivity, symmetry, congruence,
transitivity and checked substitution suffice for the first algebraic cases.
For linear integer arithmetic, start with normalized linear forms and sound
combinations of integral bounds and equalities. Record the steps and which
premises they used. Leave general integer satisfiability outside the first
comparison. Treat an unresolved goal as open, including when a budget
expires. [DN-0074](DN-0074-algebraic-indices-laws-and-program-calculation.md#laws-and-observations)

Test a capped e-graph only if qualified cases need terms the smaller matcher
misses. Measure added proof coverage against terms, matches, coefficient
growth, steps, and memory charged before retention. Feed both candidates into
the same derivation checker. Use the existing structural work policy
(`TypeWorkBudget` in the implementation) for type work and define shared
limits for logical search and derivation checking. Reuse the current index
solvers at kinded conversion boundaries. The checker already enforces
`0 <= lo <= hi <= 2` for its use-count domain by construction. A library may
use arithmetic contracts to express its own analogue.
[Type work budget](../../src/types.rs) · [Equality saturation precedent](https://arxiv.org/abs/2004.03082)

For later proof-system comparison, [AnTT](https://github.com/anthropics/rattle/blob/main/antt/README.md)
uses a dependent proof language with deterministic checking limits,
declaration-level caching, and a kernel that checks elaborated proof terms.
[Rattle's contract translation](https://github.com/anthropics/rattle/blob/main/rattle/compiler/proving/statements/README.md)
includes resource assertions and ordinary mathematical specifications in the
same logic. Its proof generator can leave goals for explicit proofs, including
those for representation and ownership. This provides a reference for a
possible future extension beyond Ash's bounded first-order discharge while
preserving explicit obligations, exact evidence provenance, and predictable
checking. It supplies no justification for admitting such proofs to the
current fragment or changing authority, effects, or Scope judgments.

### Assumptions and publication

Consider `unsafe assume` on an exact, resolved law or proposition at its
obligation site. Mark that admitted obligation as assumed, retain the origin,
and report it as a structured notice such as `law.assumed` or
`predicate.assumed`. Derived facts retain their used assumption identities.
A missing proof, invalid premise, or exhausted solver never introduces an
assumption implicitly. Display three distinct outcomes for successful
checking with a goal: derived without assumptions, derived with named
assumptions, and explicitly assumed at the obligation site.

Carry two products across the module boundary. The importable contract facts
bind a statement and its proof status and premise IDs to the resolved
declaration, arguments and evidence. Separately, retain the assumption
inventory needed by program policy, including private obligations in admitted
modules. Display provenance links the defining module and source site, with an
import chain available to explain transitive uses. Source coordinates alone
are insufficient identity. Invalidate reuse of dependent checking when an
exported claim changes its statement, proof status, or premise identity.
Display-only location changes can refresh the audit using provenance.

Freeze the facts with the successful source module and bind them to the
verified producer artifact. A producer checker must authenticate the proof
status and dependencies before freezing them. Keep logical evidence out of
executable Core as side metadata. Compare that erasure with `Unit` placeholders
only if a consumer requires placeholders and they preserve evaluation and
layout. Ordinary Core validates executable judgments after erasure. It cannot
recover omitted logical facts from runtime terms. A warm cache or supported
source-free artifact must preserve and authenticate the same audit information.
If the source-free path cannot do so, refuse export or admission of that
profile until it can. [Module publication][publication] ·
[AD-0019](../decisions/AD-0019-verified-core-modules-and-incremental-cache.md#provenance-diagnostics-and-tamper-resistance)

Start with a conservative `--deny-assumed` policy at linked program
admission, before execution or executable emission. Reject a program if
any admitted module in the entry's transitive graph carries an assumption,
even when the assumed obligation is private or currently unused at runtime.
Apply the current policy before serving a cached property-test result.
Use the same closure on cold, warm, and authenticated source-free paths.
Report a repeatable, deduplicated path to each relevant origin. Imported
facts cannot gain stronger status during aliasing or re-export. Compare the
conservative closure with a future policy restricted to assumptions reachable
from an exported claim or an entry. Labels and diagnostic codes remain
working names.

### Property tests

Use the same checked proposition as the oracle for an explicit property test.
Instantiate it on a concrete operation with fixed type arguments and interface
evidence. Use an explicit generator. For a function contract, generate
inputs that satisfy `requires` and check `ensures` on normal returns. Count
discarded inputs and work exhaustion separately from passing cases. Report a
run with zero admitted cases as inconclusive. The oracle evaluates the
proposition on actual input and output values. A test can apply it to a
separately well-typed subject whose behavior violates it. A shrink must preserve
the precondition and reproduce the failure. A counterexample on an admitted
input refutes the property for that implementation. A passing run records the
sampled cases and leaves proof status to the static checker.
[DN-0001](DN-0001-reboot-foundations.md#15-generative-testing-of-laws) ·
[Test execution and replay](DN-0083-stdio-compiler-harness.md#property-test-execution-and-replay)

## Evidence and experiments

| Case | Required observations |
| --- | --- |
| Base-256 split | For `n >= 0`, require `Parts((q, r))` with `n = 256*q + r` and `0 <= r < 256`. Require `Negative` for `n < 0`. Reject a type-correct wrong result and a false call precondition. [Primitive behavior](../../spec/dynamic-semantics.md#managed-construction) |
| Totality and paths | Refuse a recursive loop, a partial helper, a foreign call, and a falsely treated overloaded equality. Exercise a normal return, a branch join with a missing premise, and a non-returning computation. Refuse a generated entry call whose precondition cannot be established. |
| Polymorphic law | Derive the fourth-operand reassociation from an explicit total-operation law. Show that checked reasoning preserves order and actual evidence identity. Reject self-use, false identity or distributivity, and a proof under the wrong selected method. Show that proof metadata cannot change implementation overlap. |
| Universal quantification | Specialize `Associative` to canonical integer addition and check the body for arbitrary operands. Reject a specialization that makes a quantified variable callable. Accept a premise instance at well-sorted values and reject an instance at the wrong sort. |
| Assumption flow | Use an assumed associativity law, such as a future list example needing induction. Show the difference between an open goal and an explicit assumption. Test private, aliased, re-exported, and diamond dependencies, stricter replay, forged metadata, and assumption removal. Check notice and policy parity on cold, warm, linked Core, and standalone paths. |
| Bounds and erasure | Exhaust the rewriting and integer budgets deterministically. Keep source origin and used-premise provenance. Run identical admitted programs through Core and standalone, including required failure and effect observations. Compare runtime arity and layout before and after logical erasure. |

For the connected case, a provider's checked contract gives `0 <= r < 256`
on the `Parts` branch. The client can prove `1 <= r + 1 <= 256` for the
corresponding normal return by adding one to both bounds. Supply `r + 1`
and `r + 257` as same-typed candidate expressions. Use a fixture with
`n = 511` and expect `256`. A separate candidate call supplies a negative
input to a wrapper whose precondition requires a nonnegative argument.
Use explicit boundary inputs and seeded nonnegative inputs to property-test
the split. Include a deliberately wrong implementation and replay its
counterexample. Exercise the `Negative` branch as a separate property.

Record the outcomes and trust dependencies from the delivered checker and its
normal compilation, test, and cache paths. Retain the counterexamples
and measurements with the Stage-0 qualification evidence.

## Delivery findings

Current Ash can construct `let rec ones : Stream = Next(1, ones)`. A
recursive call on the matched tail receives the same value again.
The delivered fragment requires checked finiteness at ordinary Ash crossings
into recursive logical sorts. This gives the proper-subterm rule a finite
value on which to descend.
[Recursive group checks](../../spec/static-semantics.md#recursive-block-groups) ·
[Recursive evaluation](../../spec/dynamic-semantics.md#recursive-bindings) ·
[Logical sorts](../../spec/static-semantics.md#propositions-and-laws)

Sampling a universal binder under negation can misreport a false oracle.
`not (forall (x : Int). x = 0)` is true even though the body evaluates to
true at zero. The test runner limits executable specialization to the leading
universal binders and requires a quantifier-free residual proposition.
[AD-0022](../decisions/AD-0022-on-demand-property-testing.md#decision)

Re-encoding Core after removing its private audit can leave independently
valid mandatory sections. Those sections cannot establish the assumption
inventory of the original source producer. Independent admission supports
runtime-only graphs. Strict or proof-bearing admission requires authenticated
producer provenance.
[Explicit Core artifacts](../tools/ash.md#explicit-core-artifacts)

## Open questions
- Which total user operations and interface-law shapes do the Stage-0
  fixtures need, and which fit an ordinary checked-result API?
- What contract syntax communicates proposition equality, normal-return
  obligations and explicit trust without colliding with existing operators?
- Which imported contract and policy facts must invalidate dependent checking,
  and which can be refreshed during program admission alone?

[scope]: ../../spec/static-semantics.md#qualified-values-and-lexical-authority
[interfaces]: ../../spec/static-semantics.md#interfaces-and-constrained-schemes
[publication]: ../../spec/static-semantics.md#globals-and-modules
