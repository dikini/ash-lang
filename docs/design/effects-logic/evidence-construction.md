# Constructing and transporting structural evidence

Related: [DN-0064: Logical account of Ash effects](../DN-0064-logical-account-of-ash-effects.md),
[DN-0059: Compositional contracts and evidence](../DN-0059-compositional-contracts-and-evidence.md),
[generic support composition](generic-support-composition.md), and
[guarded use](guarded-use-derivation.md).

This is a design investigation. It does not change Ash semantics, select a
source syntax or authorize product implementation. It asks whether the generic
witness rule can have constructible, independently checkable premises, rather
than merely assuming that a capture is safe.

## Bounded experiment: question and retention conditions

Use a small executable model of *generic* control support and owner references,
not an Ash parser, compiler or resource implementation. Can one common
certificate check admit resource-free replay and two different owner strategies,
track bounded residual use, and reject incompatible links or missing cleanup
interpreters? Compare the actual observed branch and close traces with the
claimed support. Include both successful and deliberately invalid instances.

The experiment must exercise: an exact two-entry budget which rejects a third;
a resource-free repeated choice; independent branch owners with consistent
references; a shared outside owner with the stated lifetime; rejection of an
alias mismatch and of a missing close interpreter; and a zero-use case that
requires an admitted close. It must reject an invalid demand or link *before*
using that certificate. The model may restrict itself to finite sequential
normal runs and atomic, successful owner preparation, but must state that
restriction and must not treat those results as Ash execution, a general
semantic-law checker, an inference algorithm, or a proof for failures,
suspension or arbitrary polymorphism. Retain the experiment only if all named
positive and negative checks pass, its scope is documented, and it distinguishes
its component-contract assumptions from properties it actually checks.

## 1. Existing support and missing authority

Current Ash interfaces provide fixed-kinded parameters, generic requirements,
implementation prerequisites, scoped and imported evidence, and selection of
an available implementation. The checker retains exact occurrence selections;
linked Core validation authenticates identities, substitutions, prerequisites
and import routes. See [interface checking](../../../spec/static-semantics.md#interfaces-and-constrained-schemes),
[selection](../../../spec/static-semantics.md#constraint-satisfaction-and-checked-evidence),
and [module evidence validation](../../../spec/elaboration.md#module-linking-and-entry-generation).
These are useful precedents for finding and transporting evidence. They do not
establish a semantic law or a per-capture ownership/interpreter contract.

Several details prevent treating the earlier sketch as existing Ash syntax or
machinery:

- Current interfaces require a nonempty method list. An empty marker interface
  and a `witnesses` annotation would require a language change. See
  [interface well-formedness](../../../spec/static-semantics.md#interfaces-and-constrained-schemes).
- Effect-row variables cannot appear as ordinary interface arguments, and
  source types do not provide a capture-polymorphic continuation subject. See
  [kinds](../../../spec/static-semantics.md#kinds-monotypes-and-schemes) and
  [effect admission](../../../spec/static-semantics.md#effects).
- Generic implementation headers have variable-head, prerequisite, orphan and
  decrease restrictions. The proposed evidence relationships cannot be assumed
  to fit every current implementation head. See
  [implementation headers](../../../spec/static-semantics.md#implementations).
- Evidence methods lower to ordinary Core functions; selection and type
  checking authenticate the application and methods, not a general proof of
  their behavioral laws. See
  [evidence lowering](../../../spec/elaboration.md#interface-evidence-lowering).

Current analysis already preserves some resource dependencies and call/control
relationships across modules, with linked reconstruction; see
[resource summary validation](../../../spec/elaboration.md#module-linking-and-entry-generation)
and [effect admission](../../../spec/static-semantics.md#effects). These are
possible starting points, not an existing multi-shot support producer.

## 2. What must be constructed

Use four separate logical objects. They may share representation, but their
meanings and trust conditions differ:

1. A **rule identity and contract**, controlled by the language or its trusted
   extension mechanism, defines the rule's subject, admissible evidence,
   assumptions, operational interpretation and observable guarantee. A name
   alone does not define a law.
2. A **rule witness** says that a particular continuation subject and policy
   meet that rule's contract. Its evidence may be selected parametrically.
3. A **context certificate** describes the relevant actual or abstract support
   graph, the local witnesses and unresolved boundary ports. It is indexed by
   the capture and current phase, not just its ordinary reply and answer types.
4. A **link certificate** relates those subjects, ports, owners, interpreter
   requirements, permitted interference and residual use. It establishes the
   joint premises described in [generic composition](generic-support-composition.md#4-linking-judgment-and-conditions).

A candidate checking flow is: derive clause demand; obtain and authenticate the
rule witness; derive or instantiate a support summary; select local evidence;
link the shared subjects and outside requirements; and check demand against the
remaining policy. The result is an internal certificate tied to the actual
selection and capture. This is one generic rule shape, not a claim that every
step is already decidable or implemented. Code may need to execute a runtime
operation to realize a witness even if its authority is established statically.

### Evidence validity and assumptions

The compiler must distinguish evidence *selection* from evidence *validity*.
Possible sources of a semantic contract include a compiler-defined primitive
with a specified contract, a proof or derivation accepted by an appropriate
checker, and an explicitly identified assumption. A runtime check can establish
a fact only within the property and executions it actually checks. These are
possible trust boundaries, not a decision to introduce a proof language or to
trust arbitrary declarations.

For example, an implementation that returns a value of the expected type does
not thereby prove that replaying a unique external owner creates an independent
obligation or that two actions do not interfere. If a law is assumed rather
than proved, its identity and assumptions must remain visible in the claimed
result. A language design must decide which assumptions are admissible for a
particular guarantee. Merely marking an implementation as a witness must not
silently promote an unverified assertion into a soundness theorem.

## 3. Residual use, not a reusable label

A witness has a policy and a remaining-use state. For a small sequential
normal-run comparison let `R` mean a returned replay, `C` a completed close,
and `F` clause completion. Let `P` be a language of permitted traces and
`P / a = { t | a followed by t is in P }` its residual after action `a`.
A transition can use `a` only if this residual is nonempty, and must produce
context evidence valid for the resulting world and residual policy. Closing
also requires the relevant close contract and effects.

For example, take `P_2 = { R R C F }`. Its successive residuals after the
first and second replay are `{ R C F }` and `{ C F }`; after a third `R` the
residual is empty. Thus a witness admitting exactly two uses cannot be applied
recursively as though it were unrestricted contraction. By contrast, a policy
`{ R^n C F | n >= 0 }` admits every finite replay count followed by close,
provided the context witness is re-established after every permitted use.
Neither example identifies `C` with current Ash's implicit completion or
prescribes source syntax.

More generally a demand judgment overapproximates actual control. Exclusive
branch alternatives combine possible traces; sequential evaluation composes
them in order, respecting the residual state. Evidence itself may carry
unique authority and must not be copied merely because the interface name is
reusable. A `resume` operand is evaluated before the capability is consumed;
its effects and possible control capture require corresponding intermediate
states in a full account. The alphabet above deliberately omits those states,
failures and interleavings and proves no property of them.

A schematic guarded step is:

```sequent
Guarded-Use-Step :=
  J; Gamma |- w_k authenticates rule, continuation subject and policy P
  J; Omega |- k has capture K and current support witness w for (P, M)
  J; Gamma; Omega |- remaining clause demand U is covered by P
  J; Omega |- operation a is permitted and P / a is nonempty
  J; Omega |- link(w_k, w, K, a, P, M)
  the operation contract covers every actual outcome of a from Omega
    under its stated assumptions
  for every such outcome,
    the contract accounts for its result, effects and remaining obligations
  for each outcome that continues with K' in Omega',
    it supplies w' supporting K' for residual policy P / a under M
  ===>
  J; Omega |- use(k, a) is admitted with its specified outcomes and residual evidence
```

`w_k` is the continuation rule witness; `w` is the linked context evidence.
The operational premise is a contract for the chosen semantics, including
what is preserved, consumed or transferred. It must cover actual behavior;
an excluded failure or suspension needs evidence that it cannot arise under
the stated assumptions. The separate demand premise covers all possible
remaining clause traces, not just the existence of one viable next action.
These premises do not by themselves prove progress or eventual completion.
The final premise is a proof
obligation about the result, not something guaranteed by an annotation. For
close, the result may no longer include a reusable continuation; its residual
certificate accounts for any still-required completion. A typing derivation
must additionally type operands, answers and every effect of the action.

## 4. Deriving evidence at a capture

Assume a finite abstract representation is available at an admission point.
A bounded producer can construct a candidate certificate by:

1. deriving a control-demand approximation and identifying the rule and
   subject, retaining exact effect-instance and delimiter constraints for each
   possible selection;
2. extracting frame fragments with ports for values, owners, phases,
   dependencies and handler contexts;
3. obtaining contracts for the known fragments and preserving unknown ports as
   explicit assumptions rather than assuming they are empty;
4. linking equal subjects and required aliases under a single policy-specific
   realization relation; checking access, lifetimes, interpreter positions,
   close order, interference and effects;
5. checking the use demand against the policy and retaining the rule witness,
   component evidence, link proof, substitutions and residual obligations.

The list describes dependencies of an abstract derivation. It does not require
one particular pass order or a runtime graph. In particular, a graph can contain
cycles, a component can own multiple related nodes, and a summary can retain
abstract or recursive ports. A sound finite implementation could use an
explicit joint contract, a checked fixed point or conservative rejection; the
note does not establish a terminating solver for the full language.

At the validation boundary, the consumer must check the certificate's exact
subject, trusted rule and evidence provenance; substitutions and authenticated
implementation identities; graph/port and alias links; handler/owner authority;
the use policy and residual transitions; effect and close requirements; and
all outstanding assumptions. Authentication of an implementation is not a
proof of its semantic law. If linked Core or an intermediate transform changes
control, captures or evidence, the applicable proof or checked summary must
still establish the same contract for the resulting code. This is the role to
be achieved, not an assertion that the current validator already checks it.

## 5. A parametric caller boundary

Consider a generic helper with `x : T`. On one path it performs an operation
with reply `Bool`, and its remaining local frame examines `x` and returns an
answer. A handler outside the helper supplies the selected clause. For this
case assume there is no earlier matching handler between the request and that
outside handler. The saved segment includes both the helper's frame and the
caller's continuation up to the selected delimiter:

`chi_capture = frame(x, remaining_local_control) ++ alpha_caller ++ handler`.

`alpha_caller` is an abstract support port, not a current Ash source type or a
claim that the entire caller stack is captured. The selected delimiter decides
where the actual cut ends. A candidate helper summary records a conditional
request/control relationship, the local value and callable dependencies, and
its open caller port. At the actual selection it can be instantiated with the
relevant caller segment and a policy supplied by the selected clause.

A hypothetical `Duplicable<T>` requirement can contribute value evidence for
`x`; it is insufficient if the called observer is a closure with its own
capture, or if `alpha_caller` contains an owner, alias or interpreter dependency.
The linked certificate needs evidence for those subjects and their
relationships as well. Requiring multi-shot support of every caller at every
call would be a sound possible overapproximation only under suitable contracts,
but would unnecessarily exclude paths that never perform the operation or
whose selected clause uses it once. A precise summary should retain the
selection and demand conditions, or admit a documented conservative loss of
precision.

If a matching handler is inside the helper, or a nested request captures a live
clause, the decomposition and selected support differ. The summary therefore
cannot fix the above cut for every call; it must cover each admitted selection
or conservatively reject an unproved case. The current helper control summaries
show why the question arises, but do not already supply this hypothetical
support parameter.

## 6. Specialization, linking and proof obligations

At instantiation, apply one substitution to the helper's type and row
parameters, effect instances, evidence subjects and open ports, and carry the
resulting equality, alias and lacks constraints into selection and linking.
For example, two effect instances involving abstract parameters may become
equal after specialization. A producer must not have assumed they were
unequal merely because their parameters had different names; nearest-handler
selection must remain valid under the actual substitution. Similarly, two
ports can become the same owner and must not be independently given
incompatible branch realizations.

For a sound abstract representation, the intended substitution obligation is:
every actual specialized capture and transition admitted by the source program
is represented by the specialized summary and its constraints. Exact
syntactic equality of summaries is not required if a conservative
abstraction covers those states. Open-row union must use justified lacks facts;
unknown equality or a missing fact is not evidence of inequality. Recursive
and higher-order calls require a sound invariant or checked fixed point, or a
conservative rejection. These are properties to establish, not properties of
the schema by definition.

### Selection-sensitive specialization

As a symbolic example, let the request be `Ask<A>.op`, with an inner handler
for `Ask<B>` and an outer handler for `Ask<A>`. The handler boundaries are in
the caller context, and `A` and `B` are initially distinct binders with no
proof that their instantiations differ. Write `F` for the intervening request
frames. The table describes the cuts for these two substitutions, assuming no
other accepting boundary:

| Substitution | Nearest matching handler | Captured segment, inner to outer |
| --- | --- | --- |
| `A = Int`, `B = Bool` | outer `Ask<Int>` | `F`, inner `Ask<Bool>`, outer `Ask<Int>` |
| `A = Int`, `B = Int` | inner `Ask<Int>` | `F`, inner `Ask<Int>` |

The outer handler belongs to the outside context in the second row. A generic
summary that commits to the first cut solely because `A` and `B` have
different names is unsound for the second substitution. A suitable summary
can preserve conditional selection and support alternatives, or make a sound
conservative approximation; after substitution its certificate must describe
the cut actually selected. The table is a hand derivation from exact-instance
selection, not a test of a new compiler summary or a complete source program.

The supporting results still required are:

- **Producer:** the inferred summary covers all actual selections, captures,
  uses and relevant outcomes of its checked code under its explicit assumptions.
- **Specialization:** substitution preserves that coverage and exact instance,
  identity and alias constraints.
- **Linking:** actual caller support satisfies the open assumptions, and local
  witness contracts jointly establish the invariant for the selected policy.
- **Transitions:** replay, suspension, transfer and close preserve the
  invariant and produce or consume residual evidence for every admitted case.
- **Boundary validation:** checked summaries and certificates remain bound to
  their subjects and assumptions through modules, imports and transformations;
  an independent validator checks the properties entrusted to it.
- **Correspondence:** the validated operational semantics preserves the
  chosen observations and the effect/context typing judgment. Stronger
  equations, such as moving or duplicating effectful preparation, require
  additional evidence about effects and failure; a structural rule alone does
  not justify them.

Assumed totality does not prove any of these properties. Nor does a sound
conservative checker have to accept every semantically safe higher-order
program. Completeness and implementation cost remain separate questions.

## 7. Bounded experiment results

The subsequent [generic witness calculus](generic-witness-calculus.md) makes
the bounded control and linking judgments explicit and checks additional
generic alias and residual-demand sublemmas.

[witness_construction_experiment.py](witness_construction_experiment.py)
implements the finite comparison above. The same `construct` function checks
links and budgets for three trusted model strategies and creates a certificate for a
resource-free, independently owned, or shared-outside strategy. It then runs
these positive and negative cases:

| Case | Checked observation |
| --- | --- |
| Exactly two resource-free entries | Replies `true` and `false` produce `1` and `2`; their sum is `3`. The shared trace is `prefix, true, false`. Early close and a third entry reject. |
| Aliased certificate | Shallow copies consult the same residual-use and close ledger; they cannot each spend the original budget. |
| Independent owners | Each branch's two saved reference occurrences select its fresh owner; the branch closes it once and the retained template closes separately. An existing owner name is not overwritten. |
| Shared outside owner | Both entries use the same outside owner; closing the capture leaves that owner live. An expired outside owner rejects before entry. |
| Evidence subject | Duplicate issuance for the modeled capture rejects; replacing the owner at its name rejects at entry or close without spending the remaining budget or emitting effects. |
| Incompatible link | A branch-local reference and a cleanup reference mapped to the template reject at certificate construction, before any trace or owner mutation. |
| Missing support | A missing close interpreter, excessive use demand, or missing close witness rejects before use. |
| Zero entries | With close evidence, closing discharges the retained template without an entry. Without it, certificate construction rejects. |

All eight printed assertion groups pass with:

```sh
python3 docs/design/effects-logic/witness_construction_experiment.py
```

This is evidence that those fixed checks and policies can coexist in one small
model. The constructor's known strategies are hard-coded trusted instances;
it is not a general witness implementation resolver or a proof that their
contracts apply to an Ash owner. Its interpreter evidence is a Boolean, not
actual nearest-handler selection. Its residual state is an exact finite count,
not an implementation of arbitrary trace derivatives or structural
contraction. In particular it does not check source typing, generic
specialization or separate modules. The Boolean checks assume atomic successful
preparation and completion and say nothing about cleanup suspension or partial
failure. The model has no source-level rollback and does not claim that these
observations characterize all legal owner policies. Its API assumes callers do
not forge or directly mutate certificate and issuance fields or deep-copy the
world. Python does not enforce linearity or supply a security boundary; the
shallow-alias check is not a proof of unforgeability.
