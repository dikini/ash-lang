# Common typing judgments for effects and captured resources

This working derivation belongs to [DN-0063](../DN-0063-resources-through-typed-capabilities-and-handlers.md)
and [DN-0064](../DN-0064-logical-account-of-ash-effects.md). It starts the
[authorized four-step route](redesign-catalogue-and-proof-plan.md#recommended-route-and-replacement-criteria)
on 2026-11-12. It is a candidate calculus fragment and derivation record, not
current Ash, accepted replacement semantics or a completed soundness proof.

The [concept reference](redesign-catalogue-and-proof-plan.md#concept-reference)
owns the lookup of existing results. This record uses those results to propose
concrete judgments, derive cases, and identify the missing proof bridges.

The subsequent [qualified capture/fresh authority contract](qualified-capture-and-fresh-authority.md)
selects the next bounded implementation: first-class chi, constructorless fresh
Scope opening, foreign-abstract authority, actual completion and explicit
native assumptions. It resolves choices this earlier candidate leaves open;
its authorization does not make the entire calculus proved or implemented.

## Candidate semantic boundary

Start with DN-0063's ordinary explicit-CPS foundation:

- A service is an ordinary value. Applicable interface evidence selects its
  methods. Lexical binding and explicit arguments determine the service used.
- A continuation is an ordinary closure, or ordinary nominal state with
  methods. An operation receives its remainder explicitly; no baseline call
  captures an unpassed runtime stack segment.
- Evaluation is strict and preserves the program's sequencing. An operation's
  reply type, the surrounding answer type and the method's work after invoking
  its continuation remain distinct.
- General type rules govern values, function application, data, evidence,
  scopes and transitions. There is no compiler-owned worker computation form.
- Current resource APIs are removal targets. The examples below introduce no
  successor cell, Store or Network API.

This boundary removes the *implicit-capture* part of the old analysis only
where every producer and consumer follows the explicit contract. A retained
native primitive or helper that captures an unpassed remainder would violate
this boundary. Later direct-style syntax needs a typed translation into it.
Preserving current nearest dynamic handler selection and deep restoration
would require an explicit context-passing translation and its own theorem;
ordinary lexical service application does not establish that equivalence.

The choice is a candidate specialization of DN-0063, not an acceptance of a
new source language or a claim that all current programs translate unchanged.

## Judgment basis

Use the following metanotation. No spelling selects a source type constructor,
new kind, runtime record or Core storage format.

| Symbol or judgment | Meaning |
| --- | --- |
| `A` | Ordinary value shape: base, nominal, product or function. |
| `q` | Structural permissions drawn from weakening `W` and contraction `C`. Linear is empty; affine is `{W}`; unrestricted is `{W,C}`. |
| `rho` | Bound on the lexical support retained by a value. It includes actual transitive backing/access dependencies, rather than every surrounding binding. |
| `tau = A[q; rho]` | Qualified value contract: shape, permitted structural use and retained support. |
| `Theta` | Static lexical scope parameters and their validity/outlives relationships. A scope name alone supplies neither ownership nor live access authority. |
| `Psi` | Evolving authority state: the live or closed phase of each introduced scope activation. It contains no second copy of an owner, loan or completion value. |
| `Gamma` | Reusable binding assumptions. Every binding here admits both `W` and `C`. |
| `Delta` | Restricted value and completion authority available to the term. Each binding has an identity and qualified type. |
| `F` | Typed values and completion held by surrounding evaluation, protected while this term runs. It includes pending operands and callbacks, not just source variable names. |
| `J` | Authenticated interface evidence and declared primitive assumptions, with their subjects and prerequisites. |
| `Theta; J; Gamma; F \| Delta ⊢ e : tau ! epsilon [Psi_in => Psi_out]` | A normally returning computation consumes its allocated restricted context, protects F, produces the qualified result, satisfies its requirements and establishes the outgoing authority state. Unused affine inputs require weakening. |
| `Theta; J; Gamma; Delta; Psi ⊢v v : tau` | Value introduction/checking in the current authority state. This judgment does not itself execute a transition. |

`epsilon` denotes the chosen ordinary callable/computation requirements. This
draft does not select current `EffectRow` as their final representation or
assume rows become ordinary interface arguments. Capability parameters and
interface requirements can express some requirements directly. Any retained
implicit requirement needs an explicit rule and producer.

Function shapes contain qualified domain and result contracts, latent
requirements and an authority transition contract `chi`. The function value
has its own `q` and `rho`. Write the shape as
`Function(sigma, tau, epsilon, chi)`, where `chi` declares its input and output
authority assertions and the scopes it may change. It must be checked from the
body or an admitted primitive contract; an impl cannot assert it freely.
Here chi names the information a composition needs, not a proved necessary
new function-type field. The [explicit-token comparison](#explicit-token-comparison)
below may derive it from ordinary input/output state types. Psi is likewise
a judgment/proof index, not a selected runtime ledger.
Thus a function may accept a linearly used argument while remaining reusable,
or accept an unrestricted argument while holding a captured linear owner.
Result-support and transition relationships can mention symbolic argument/scope
parameters. Their formation, quantification and instantiation remain open
beyond the fixed-scope fragment below; no higher-rank polymorphism is assumed.

Results must have live support in `Psi_out`. Intermediate values require live
support when used. A reusable name may remain lexically visible after its
support closes; that name then has no variable-use derivation. Mandatory
completion is a restricted value, never an inert reusable name.

Every computation judgment requires joint context well-formedness: F and
Delta cannot independently own the same nonduplicable authority. Shared
backing/support is permitted where the access contracts allow it; it does not
issue a second owner. Gamma contains only justified reusable assumptions.

The value rules check administrative values and their already constructed
environments. Source construction of a tuple, closure or dictionary also needs
a typed construction contract accounting for allocation, initialization,
failure and the value's own backing dependency. These value rules do not make
source construction allocation-free.

### Types, arrows and invocation

The candidate places the same permissions on function values as on other
values. A separate arrow form is not yet necessary; source notation could
abbreviate these qualified contracts. The distinctions to preserve are:

| Contract | Consequence |
| --- | --- |
| `Function(sigma,tau,epsilon,chi)[linear;rho]` | The function value cannot be copied or structurally dropped. Its consuming use may invoke it, transfer it or use an admitted close operation. |
| The same shape with `[affine;rho]` | Structural omission is permitted; copying is forbidden. Mandatory completion cannot be hidden in such a value. |
| The same shape with `[unrestricted;rho]` | Sharing and omission are permitted, while each invocation still checks live support and chi. |
| Reusable function taking `sigma[linear;rho_arg]` | Each call consumes its argument's authority; the function code may itself be reused with another admitted argument. |
| Linear template returning a successor template | Sequential replay can proceed without contraction. The method must re-establish its declared successor contract. |

Thus consuming a linear function argument does not mean executing its body
exactly once. Forwarding it or invoking its consuming settlement method can
also account for it. An operation promising exactly one *entry* rather than
one consuming use needs that stronger operation/state contract; ordinary
linearity alone must not be presented as its proof.

## Structural context rules

`Delta = Delta_1 split Delta_2` is an identity-preserving context allocation:
each incoming binding occurs in at least one side unless it admits `W`, and
in at most one side unless it admits `C`. An occurrence on both sides denotes
permitted uses of the same value, not issuance of a second owner. A restricted
binding cannot move into `Gamma` without a derivation of both permissions.

The variable rule consumes one restricted binding. The empty restricted context
for an unrestricted variable ensures any other linear obligations are handled
by the surrounding derivation rather than silently ignored.

```sequent
family variable-use:
  T-Restricted-Variable :=
    tau well_formed under Theta and J
    support(tau) subset_of live(Psi)
    ===>
    Theta; J; Gamma; x:tau; Psi |-v x : tau

  T-Reusable-Variable :=
    x:tau in Gamma
    support(tau) subset_of live(Psi)
    ===>
    Theta; J; Gamma; empty; Psi |-v x : tau
```

An already constructed administrative value returns without changing authority.
This rule lifts value checking into the computation judgment; it does not
erase the source construction effects described above.

```sequent
T-Value :=
  Theta; J; Gamma; Delta; Psi |-v v : tau
  F and Delta jointly well_formed with disjoint nonduplicable authority in Psi
  ===>
  Theta; J; Gamma; F | Delta |- v : tau ! empty [Psi => Psi]
```

Weakening and contraction are explicit admissible structural steps. Here
`e[x/x_1,x/x_2]` replaces two permitted uses with one shared binding identity;
it does not copy an underlying ownership token. The substitution law still
needs proving for the selected semantics.

```sequent
family structural-use:
  T-Weaken :=
    Theta; J; Gamma; F | Delta |- e : tau ! epsilon [Psi_in => Psi_out]
    W in permissions(sigma)
    ===>
    Theta; J; Gamma; F | Delta, x:sigma |- e : tau ! epsilon [Psi_in => Psi_out]

  T-Contract :=
    Theta; J; Gamma; F | Delta, x_1:sigma, x_2:sigma |- e : tau ! epsilon [Psi_in => Psi_out]
    C in permissions(sigma)
    ===>
    Theta; J; Gamma; F | Delta, x:sigma |- e[x/x_1,x/x_2] : tau ! epsilon [Psi_in => Psi_out]
```

Branching checks alternative arms from the same post-scrutinee restricted
context. Each normally returning arm must account for that context according
to its permissions. Splitting the context between mutually exclusive arms
would incorrectly admit a branch that loses a linear obligation.

Structural permissions are an upper bound. Granting fewer permissions to a
value is safe only through a qualification rule preserving its shape, support
and other contracts. An affine or linear value cannot gain contraction by
wrapping it, changing an annotation or selecting an interface implementation.

The conservative qualification rule preserves value shape, grants fewer
structural permissions and permits a larger declared support bound. The
expanded bound must itself be valid under the active scope assumptions.

```sequent
T-Qualify :=
  Theta; J; Gamma; Delta; Psi |-v v : A[q; rho]
  q_new subset_of q
  rho subset_of rho_new
  rho_new subset_of live(Psi)
  ===>
  Theta; J; Gamma; Delta; Psi |-v v : A[q_new; rho_new]
```

## Ordinary capture and aggregate introduction

Let `Delta_cap` contain the actual restricted bindings captured by a closure;
the remaining `Delta_out` stays with the surrounding computation. Reusable
free bindings come from `Gamma`. The body's judgment includes its qualified
parameter and checks that parameter's use independently of closure use.

The following is the candidate closure introduction shape. `rho_env` is the
constructed environment's own backing, and `rho_cap` bounds that backing and
the complete retained support derived by value formation. The body is checked
under the callable's declared input assertion, for every admitted unchanged
outside state, and must establish its output assertion. It is not checked by
pretending that construction executes the body. Formation of general support
and transition contracts is a named proof gap below. The permission bound
includes restricted completion/evidence carried by the captured context.

```sequent
T-Closure :=
  Theta; J; Gamma; F_any | Delta_cap, x:sigma |- e : tau ! epsilon [Psi_body_in => Psi_body_out]
  body derivation establishes chi for every admitted outside state
  rho_env union retained_support(Delta_cap, free_reusable_bindings(e)) subset_of rho_cap
  constructed_environment_backing(rho_env) admitted
  rho_cap subset_of live(Psi_now)
  q subset_of intersection(permissions(b) for b in Delta_cap)
  qualified_function_contract(sigma, tau, epsilon, chi, rho_cap) well_formed
  ===>
  Theta; J; Gamma; Delta_cap; Psi_now |-v fn x => e : Function(sigma, tau, epsilon, chi)[q; rho_cap]
```

The empty intersection permits `{W,C}`. That applies only when there is no
retained restricted obligation; an unrelated linear variable outside the
closure stays in `Delta_out` and does not make the closure linear. Capture
transfers the selected bindings into the closure. They cannot remain as
independent spendable authority outside it.

An ordinary product or evidence record uses the same value-formation principle:
split its construction context across fields, retain their support plus any
record-backing dependency, and grant no permission forbidden by a field. An
owning linear field therefore makes the aggregate nonduplicable and
nonweakenable. Destructuring returns its fields with their own contracts.
Projection may discard an unselected field only if that field admits weakening
or is consumed by a separate typed operation. A blanket projection rule that
drops a hidden linear field is invalid.

Nominal abstraction preserves these contracts and the declared representation
invariant. A nominal wrapper around an unrestricted foreign Address does not
prove unique ownership of the referenced object. The constructor and primitive
contracts must establish any claimed authority; opacity prevents clients from
bypassing those contracts but does not prove the defining implementation.

For products, the value rule makes the field split and permission bound
explicit. `rho_record` accounts for the constructed record's own backing.
The corresponding elimination must retain those backing dependencies for an
inline view; exposing an independent stored reference need not retain its
former container. This is the existing dependency/projection distinction.

```sequent
T-Product :=
  Delta = Delta_1 split Delta_2
  Theta; J; Gamma; Delta_1; Psi |-v v_1 : A_1[q_1; rho_1]
  Theta; J; Gamma; Delta_2; Psi |-v v_2 : A_2[q_2; rho_2]
  q subset_of q_1 intersect q_2
  rho_record union rho_1 union rho_2 subset_of rho
  constructed_record_backing(rho_record) admitted
  ===>
  Theta; J; Gamma; Delta; Psi |-v (v_1,v_2) : Product(A_1[q_1; rho_1], A_2[q_2; rho_2])[q; rho]
```

Materialized method dictionaries use this same field rule. Compile-time-only
selection of a named method instead instantiates its authenticated scheme;
it creates no runtime authority or dictionary record by itself.

For the nonrecursive fragment, derive support structurally: an immediate
literal has empty support; a variable uses its checked qualified contract;
product support includes each field and record backing; closure support
includes its actual captured values, evidence and environment backing.
Introduction of an opaque nominal checks these relationships against its
representation, and elimination exposes the declared field/result relation.
A scope annotation with no such introduction derivation is not sufficient.
Recursive data, abstract support parameters and mutable retention need further
formation rules; this finite fragment does not solve them by traversing an
opaque implementation at a call site.

## Application and sequencing

An application derives its callee and argument under a permitted context split,
checks the qualified domain contract, and instantiates the declared result
support and requirements. The callee value is used once by this application;
reuse requires contraction or a separately typed state-returning protocol.
F is a metacontext, not another source type or Core form. Its support is
transitive, like a value's. The following rules show how evaluation protects
authority reserved for later work without passing it to the running term.

Define `retired(Psi_0,Psi_1)` as the scopes live in the first state and closed
in the second. Inside a lexical boundary, transitions preserve existing
activation identities and only move them from live to closed. They may add
fresh live activations; they never reactivate a closed one.
`stable(F,Psi_0,Psi_1)` means F's required support is live initially and disjoint
from that retired set, and its authority identities are not consumed by the
evaluating term. An affine held value may be removed by weakening before this
check. A required linear value cannot be removed that way. This defines
lifetime stability only: a live backing is not itself a permission to read,
write or lend it. Access operations must additionally receive their ordinary
qualified permission/state values. The frame contract must preserve those
values' invariants under the admitted operations.

```sequent
T-Apply :=
  Delta = Delta_f split Delta_a
  Theta; J; Gamma; F, Delta_a | Delta_f |- f : Function(sigma, tau, epsilon_f, chi)[q; rho_f] ! epsilon_1 [Psi_0 => Psi_1]
  stable(Delta_a, Psi_0, Psi_1)
  Theta; J; Gamma; F, held_f | Delta_a |- a : sigma ! epsilon_2 [Psi_1 => Psi_2]
  stable(held_f, Psi_1, Psi_2)
  support(function_value) union support(argument_value) subset_of live(Psi_2)
  instantiated chi admits Psi_2 => Psi_3 and satisfies the surrounding held frame
  instantiated result has live support in Psi_3
  ===>
  Theta; J; Gamma; F | Delta |- f(a) : instantiated(tau) ! compose(epsilon_1, epsilon_2, epsilon_f) [Psi_0 => Psi_3]
```

This is a rule schema, not a completed inference algorithm: the instantiation
and requirement-composition relations must be defined without reopening the
callee body. Evaluation remains callee then argument then body. Actual
allocation and failure requirements cannot disappear from `compose` merely
because the call implements an effect in CPS.

The live-support check occurs again at invocation. Checking f before evaluating
its argument is insufficient: that argument might close f's backing. A reusable
binding can remain stale in Gamma, but cannot supply a later invocation. In
this conservative rule, the evaluated callee is protected because application
still needs it, so closing its support also fails the held-frame premise.

Sequential binding similarly gives the first computation a context share,
then checks the remainder with its result and the other share. Producing an
unrestricted result is lawful after consuming linear input through an admitted
operation. The result does not inherit the input's use restriction merely
because that input occurred earlier. Retained dependencies, however, follow
the result contract rather than being erased by an unrestricted qualifier.
The suffix must use the first computation's outgoing authority state.

```sequent
T-Let :=
  Delta = Delta_first split Delta_rest
  Theta; J; Gamma; F, Delta_rest | Delta_first |- first : sigma ! epsilon_1 [Psi_0 => Psi_1]
  stable(Delta_rest, Psi_0, Psi_1)
  Theta; J; Gamma; F | Delta_rest, x:sigma |- rest : tau ! epsilon_2 [Psi_1 => Psi_2]
  ===>
  Theta; J; Gamma; F | Delta |- let x = first in rest : tau ! compose(epsilon_1, epsilon_2) [Psi_0 => Psi_2]
```

For an ordinary Boolean branch, both arms receive the same restricted context
after checking the condition. Their result can be conservatively joined by
reducing permissions and enlarging the support bound through `T-Qualify`.
Both arms must establish the same poststate at this boundary. If one returns
an open owner and the other has closed it, a later common use is not justified.
A typed sum carrying the distinct successor states is a possible extension;
there is no implicit union that treats closed authority as live.

```sequent
T-Branch :=
  Delta = Delta_condition split Delta_arms
  Theta; J; Gamma; F, Delta_arms | Delta_condition |- condition : Bool[unrestricted; empty] ! epsilon_c [Psi_0 => Psi_1]
  stable(Delta_arms, Psi_0, Psi_1)
  Theta; J; Gamma; F | Delta_arms |- when_true : tau ! epsilon_t [Psi_1 => Psi_2]
  Theta; J; Gamma; F | Delta_arms |- when_false : tau ! epsilon_f [Psi_1 => Psi_2]
  ===>
  Theta; J; Gamma; F | Delta |- if condition then when_true else when_false : tau ! branch_compose(epsilon_c, epsilon_t, epsilon_f) [Psi_0 => Psi_2]
```

`branch_compose` bounds the requirements of either arm after the condition;
it does not assert that both branches execute. Its concrete representation
must obey the selected computation-requirement rules.

## Lexical validity and live authority

Scope checking needs two facts: a lexical validity bound and a justified live
authority under which dependent operations are available. The source lifetime
name and each execution's owner activation must remain related through
substitution, recursion and suspension. They are not the same identity.

The user selected early close and live-authority transitions for the initial
foundation on 2026-11-12. Closing may therefore happen before lexical exit.
The name remains in `Theta`; the corresponding activation is closed in `Psi`.
Subsequent dependent access, projection, capture, invocation and return must
fail unless their contracts no longer depend on that activation.

The minimal state fragment has these rules:

- Acquisition introduces a fresh activation associated with a lexical scope
  parameter, an ordinary owner value and live authority. It cannot revive a
  closed activation. Repeated execution of the same lexical binder introduces
  distinct activations; the static-to-dynamic correspondence must prove this.
- Retiring an activation consumes its actual owner. Owner, loan and completion
  authority occurs once in values or held frames, not again in `Psi`.
- Each primitive transition has a checked or explicitly admitted contract.
  Ordinary method bodies compose those transitions. Declaring an impl or a
  `Live`-named interface cannot establish a transition by assertion.
- Every retained restricted frame must remain stable across a call. Before a
  close, an obligation depending on that scope must be consumed, settled or
  transferred into a close implementation that finishes it while still live.
- An unrestricted stale view may remain as an inert name. It cannot be read,
  passed, projected, captured or returned after close. Such a view admits
  weakening and carries no mandatory destructor. Retaining inaccessible bits
  is different from retaining usable authority.

Here is the frame fact used by sequencing and application. Held components
have checked qualified types; their nonduplicable authority cannot also occur
in the running term. Primitive contracts preserve storage outside their
admitted changes. This candidate must prove frame preservation, rather than
assume the whole successor state is valid. The following smaller fact establishes its lifetime
component, not arbitrary access/alias invariants.

```sequent
T-Frame-Live :=
  support(F) subset_of live(Psi_in)
  support(F) intersect retired(Psi_in, Psi_out) = empty
  phase transition preserves existing identities and only moves Live to Closed
  ===>
  support(F) subset_of live(Psi_out)
```

To prove it, take any s in F's support. It is live initially. If it were not
live afterward, it would be in `retired`, contradicting the disjointness
premise. Fresh introduction does not change that argument. This is a set-level
derivation; it is not a proof that source inference computed complete support.

The full frame rule additionally requires that the running term cannot spend
F's nonduplicable authority and cannot invalidate its typed access invariants.
The first condition follows from context allocation; the second needs the
checked body or primitive footprint. Intermediate lending must be checked at
each internal call. Equal live input/output phases alone cannot certify a
function that lends exclusive access and calls an incompatible callback before
restoring it.

A generic admitted transition can instantiate owner release. In this example
`Owner_s` denotes the ordinary representation's release authority, not a
compiler-recognized family. Its native release contract consumes that authority
and establishes `Closed(s)`. The result is independent Unit. A library wrapper
must first run or transfer its owned completion and loans through checked code;
native release does not silently discharge them.

```text
release_s : Owner_s[linear; s] -> Unit[unrestricted; empty]
chi_release : Psi, s:Live => Psi, s:Closed
```

At a call site, `T-Frame-Live` rejects release while a held linear loan or
completion still depends on s. Moving that obligation into the release
wrapper does not erase it: the wrapper's body must consume it before release
or return a justified independent successor. A loan protocol must establish
which owner/access operations are disabled while lent out; the owner name or
a bare borrowed pointer cannot certify this. Fractional access, overlap and
reentrancy are not supplied automatically by the phase map.

Lexical scope exit requires the activation closed, owned completion settled,
and its parameter absent from the outgoing value, evidence and outside support.
Capture preserves an owner activation until the captured work settles it;
textual departure alone does not release it. Internal close before scope exit
does not relax those nonescape requirements.

The existing [scope-support results](redesign-catalogue-and-proof-plan.md#concept-reference)
justify dependency bounds and nonescape in their annotated models. Some prove
the stronger absence of *any* retained dead reference. Allowing inert reusable
names here instead needs an erasure or usable-root correspondence argument;
those theorems do not directly prove it. General scope introduction, transition
formation, frame soundness and activation realization remain proof bridges.

These judgments describe normal return. Typed failure, suspension and
nonreturning branches need explicit outcomes and their residual authority:
failure cannot make unfinished linear completion disappear. Until those
outcomes are specified, a close that may fail or suspend is not justified by a
single unconditional `Live => Closed` contract.

For example, an ordinary result sum could distinguish successful close with
independent Unit and `Closed(s)`, refusal returning the owner with `Live(s)`,
and progress returning a nonweakenable state owning the unfinished work.
The progress state replaces the consumed owner; it cannot coexist with another
fully enabled owner. Each variant needs its own authority postcondition.
Whether a separate closing phase is needed depends on the access operations
admitted during progress. Two-phase backing liveness alone does not specify it.
Linear use constrains admitted execution and outcomes; it does not prove
termination or eventual cleanup of a diverging computation.

### Explicit-token comparison

Before adding a separately represented chi, compare an ordinary token-passing
protocol. The following names denote library-defined ordinary states. Owner
and Access are successive forms of the *same* nonduplicable authority, not two
independently issued tokens. The arrows consume their token arguments.

```text
acquire_s : ... -> Owner_s
lend     : Owner_s -> Access_s
read     : (View_s, Access_s) -> (Access_s, A)
recover  : Access_s -> Owner_s
close    : Owner_s -> Unit
```

After close there is no Owner or Access token with which to read a still-visible
View. A closure performing reads must capture or accept Access and account for
it. An opaque helper publishes its token inputs/successors; callers need not
know its body. For this sequential protocol, ordinary qualified argument/result
types expose the transition. A separate ambient phase transformer is not yet
shown necessary. This is a candidate encoding, not current Ash source syntax
or a proof that arbitrary native providers obey it.

For example, `fn access => read(view,access)` captures only the reusable view
and may remain reusable, while its argument is linear. A closure capturing
Access instead is linear under the move-capture rule. Replay can similarly
accept and return Access on each entry rather than duplicate it.

The alternative view-only method `read : View_s -> A` has no explicit access
token. If early close remains possible, its checked contract must obtain live
authority elsewhere, and callers must track invalidation across opaque calls.
The Psi/chi account makes that obligation explicit. Choosing this convenience
would need justification against the smaller token-passing discipline.

Neither presentation solves complete support automatically. A separate linear
Completion_s or held closure backing can still depend on s. The token protocol
must bundle that work with authority, disable the closing state until it is
settled, or establish the general frame rule. A bare `Owner_s -> Unit` signature
does not prove that no outside obligation was stranded. Alias/access laws,
fresh activation identity, nonescape, allocation and failure remain obligations
in both presentations. Arbitrary phantom tags around Address do not establish
the token/owner correspondence.

The token-only interface may allow moving an inert stale handle even though it
cannot authorize referent access. The Psi fragment above deliberately rejects
such value use through its live-support premise. These are different policies,
not a proved equivalence. Closure invocation, projection or copying that itself
touches reclaimed backing must remain protected in either presentation; not
every stored value is an independently backed inert handle.

## Operations and alternative continuation eliminations

An ordinary operation takes its service, payload and continuation explicitly.
For fixed payload `P`, reply `Q` and answer `A`, its contract has the shape:

```text
operation : (H, P, K) -> A
K admits entry with Q and return with A
```

The displayed arrow is schematic: argument consumption, support and latent
requirements must be given by the general function contract above. `H` is the
actual service value; evidence selects the implementation. An impl must satisfy
that contract, including its use of `K`. A method body that uses the same
linear receiver twice has no permitted context split.

Separate interface methods can offer alternative eliminations of one ordinary
receiver `K`: `enter(K,q)` or `close(K)`. Each consumes the same receiver.
The method dictionary supplies code; it does not contain a second copy of K.
This avoids a pair of independently owned closures that both capture the same
linear environment. A linear continuation without admitted close can only use
its available consuming operations. An affine continuation can be weakened
only where its complete support admits that structural rule.

`close` is an effectful consuming elimination when it runs completion. Its
implementation must discharge or lawfully transfer every owned obligation,
retain valid support through completion and satisfy its interpreter/capability
requirements. Ordinary weakening performs no such action. If a close method
is absent or its implementation cannot be typed, the interface name supplies
no authority to abandon the receiver.

Answer polymorphism is not silently inserted into a continuation. A fixed
answer is a valid first path. Current method-local type parameters can bind an
answer for a generic method; constraints on an abstract continuation receiver
must also be expressible at the relevant interface or callable boundary.
The needed general constraint placement and support/usage quantification are
formation questions, not solved by existing rank-1 schemes alone.

## Multi-shot as a residual state contract

Compare two ordinary representations in the common design:

1. A closure with reusable support may be invoked repeatedly when its complete
   function/control contract permits this. Permission to share a closure does
   not create duplicate exclusive ownership.
2. An owned retained template can have a consuming replay operation that returns
   a successor template together with the answer. Final settlement consumes
   that successor. Repeated invocation does not require duplicating the template.

The second contract is schematic:

```text
replay : (K, Q) -> (K_next, A)
settle : K_next -> Unit
```

Both calls consume their receiver according to the general rules. Equality
`K_next = K` must be justified by the method's result contract; it is not a
default. A branch may consume captured authority, acquire new authority or
return a value retaining branch support. Restoring a template must not also
put the same independently spendable authority in the answer. Ending branch
backing must not invalidate that answer. An implementation that cannot prove
the required residual relation does not supply a reusable replay method.

The [lending and cleanup models](redesign-catalogue-and-proof-plan.md#concept-reference)
already supply bounded preservation and settlement results under stated
reference, branch, framing and interpreter premises. They establish that
one-shot consumption is not the only possible policy. They do not construct
the source typing derivation for this state protocol or guarantee arbitrary
resources support it. Sequential replay, overlapping replay and rollback
remain distinct contracts; no automatic rollback is assumed.

## Worked derivations and rejections

These are derivations in the candidate rules, not executable current-Ash tests.
Primitive operations below have explicit admitted contracts; their native
implementation, where any, remains a named premise.

### Linear capture and one entry

Take `x : Token[linear; s]`. Suppose `finish` consumes x, preserves live s and
produces an independent Int, and the branch code uses a Bool reply to choose
that operation in either arm. Both arms account for the same x and establish
the same authority state. Closure introduction transfers
x into `k`; the permission intersection is empty, so k is linear. An operation
using `k(true)` once can compose with it. An operation forming two calls to k
would need contraction, which is absent. Returning an unrelated answer while
ignoring k would need weakening, also absent. The outer computation cannot use
x after transferring it into k.

If another unrelated linear value z remains outside the closure, it stays in
the outer context and must be consumed there; it does not become a dependency
of k. This checks actual capture rather than the whole lexical environment.

### Affine capture

Replace x with an affine permit carrying no owned completion obligation.
Closure introduction yields affine k. Ignoring k is admitted by weakening;
two calls still require forbidden contraction. If the closure also owns an
independent linear completion action, that component makes the complete k
linear. The qualifier of one saved variable cannot erase a frame obligation.

### Reusable capture and distinct reply/answer

Let k capture only unrestricted immutable support and map Bool replies to Int
answers 1 and 2. An operation can call it with true and false, then return 3.
The two calls are justified by contraction; Q is Bool and A is Int. Its service
method can also do work after each call returns. No equality between reply
and answer types or tail-call restriction is imposed.

### Alternative entry and close

Let an opaque linear K have admitted consuming `enter` and `close` methods.
A match chooses one method in each arm using the same incoming K. This is
alternative consumption, not duplication. Constructing two closures that each
capture K for later independent entry/close fails the context split. Supplying
two method-code values that each require K as an explicit argument is lawful:
possession of code does not create another receiver.

### Replay settlement and escaped answers

A replay operation that returns `(K_next,A)` uses product introduction, so
exclusive authority cannot be placed independently in both fields. If A is
an independent Int and the method restores the template invariant, another
replay can use K_next, then settle it once. Concretely, from `k0:K_s` and live s:

```text
(k1,a) = replay(k0,true)     // returns K_s and independent Int; s stays live
(k2,b) = replay(k1,false)    // a is a stable held value; s stays live
settle(k2)                 // a and b need no s; s becomes closed
a + b
```

If A is an unrestricted view depending on s, settlement may follow justified
weakening of the unused view, but `use(A)` afterward has no variable-use rule.
If A carries a linear obligation depending on s, holding it across settlement
fails `T-Frame-Live`; it must first be settled or lawfully transferred. These
are different rejections. A later replay while A remains live also needs its
access/alias contract preserved, not merely its backing left live.

### Early close through a captured owner

Let `shutdown` capture the actual linear owner of s and call the admitted
release operation. Its value is linear, its latent transition is
`s:Live => s:Closed`, and its result is independent Unit. Calling it once
consumes the owner captured in the closure. A reusable access view still
lexically visible outside cannot be used afterward. Holding an outside linear
completion that needs s rejects the call through the frame rule, even though
that completion is absent from the closure's environment.

### Argument closes a callee's support

Let f be a reusable function retaining an access view of s. In
`f({ release(owner_s); () })`, evaluating f succeeds while s is live. The
proposed argument would change the authority state, invalidating the pending
callee. `T-Apply` rejects through its held-frame premise and invocation support
requirement. An unrestricted qualifier on f cannot turn stale support into
valid support. The same rejection applies to a linear callee, with the added
prohibition on omitting its required consuming use.

## Proof reuse and remaining bridges

| Candidate obligation | Existing result to reuse | Missing bridge |
| --- | --- | --- |
| Retained support matches actual closure dependencies | `ScopedTyping.Typed.lambda`, `typed_value_support`, `typed_return_excludes_resource` | General qualified function/data/evidence formation, support polymorphism and source inference. |
| Capture transfers supported ownership and protects outside authority | `capture_wellFormed`, `resume_wellFormed`, `captured_private_access_cannot_cross` | Translation from the chosen explicit callable contracts to the annotated support invariant; no automatic implicit-stack equivalence. |
| Closing owners cannot leave usable retained references | `access_run_no_completed_retained_reference`, lexical-region `trace_coherent_preserves` | General transition and frame preservation; dynamic activation realization, supported storage operations and erasure/usable-root refinement for stale unrestricted names. |
| Replay can temporarily lend and restore authority | `retained_return_restores_owners`, `lending_return_close` | Complete method result-support contracts, alias/access validity, branch freshness and actual implementation conformance. |
| Final settlement and interpreter conditions remain accounted for | `SingleCleanup.completed_trace`, generic residual-policy sublemmas | General composition of typed close/replay operations and their latent requirements, including answers retaining support. |

The existing theorems remain within their original model and premises. This
record supplies no new Lean theorem or product verification receipt. A full
substitution theorem, value-use safety, progress/preservation, source inference
soundness and typed elaboration/runtime correspondence are still required.

Substitution must replace a *value* and its qualified authority/support
contract together. Substituting an effectful computation twice would duplicate
its execution and is not justified by contraction on its result type.
Scope substitution must preserve actual activation equality and freshness;
different parameter spellings do not establish disjoint owners. The proof
should induct over these introduction, application, branch and frame rules,
reusing the existing support lemmas at the stated representation boundary.

## Boundary and replacement work

The production acceptance path should start with two modules: a public
operation interface and opaque explicit-CPS helper, and a client supplying
the lexical service and continuation. Use Bool replies, Int answers and work
after continuation return. The client cases must cover unrestricted, affine
and linear captures, evidence captures, one unrelated outside linear binding,
alternative entry/close and a retained-template settlement protocol.

The producer/consumer chain is source contract formation, inference/evidence,
module publication, instantiation/linking, complete typed Core validation,
ordinary execution, and a supported transform. Core validation checks the
actual contracts and composition; it does not trust a source permission flag.
Malformed-Core and imported-body-substitution controls remain required.

### Published contracts and independent validation

These are required facts, not a selected serialization or additional Core
expression forms. A published callable contract must be sufficient for an
opaque call; the importing checker must not rediscover its body.

| Fact | Producer | Consumer and validation |
| --- | --- | --- |
| Qualified argument/result shapes and scheme parameters | Declaration formation and checked body | Application, import instantiation and Core type checking authenticate the scheme and substitute consistently. |
| Value permissions | Function/data/evidence introduction and primitive contract | Context allocation, structural rules, branch checking and ordinary elimination reject invented contraction/weakening. |
| Complete retained support and result-support relationship | Actual captures/fields/backing and checked abstraction | Variable use, application, construction, return and lexical exit check the instantiated support. Recursive and polymorphic formation remains open. |
| Authority transition and invalidation footprint | Body derivation over ordinary calls, or explicit primitive assumption; possibly derived from ordinary token input/successor types | Callee/argument sequencing, held frames, branch poststates and result validity check composition. Phase endpoints alone do not certify intermediate access. Separate chi serialization is not established as necessary. |
| Actual scope/activation relationships | Checked scope introduction and authenticated acquisition/owner representation | Scope substitution, freshness, release and runtime realization preserve identity. A type parameter's name is insufficient. |
| Completion and residual states | Nonweakenable ordinary state/value construction and checked consuming methods | Forwarding, entry, settlement, outcome joins and replay account for the same owned obligation. No universal completion API is required. |
| Computation requirements and evidence | Ordinary method bodies, application and admitted primitives | Requirement composition, selected evidence authenticity and scope validity are checked without assuming a particular row representation. |
| Allocation/native behavior | Construction contracts and declared trusted primitive boundary | Compiler/runtime correspondence and native evidence justify freshness, isolation, residency and actual release; source method typing alone does not. |

An imported body swapped under an unchanged claimed contract must fail its
defining-module validation or artifact authentication. A transform changing
capture, support, sequencing or transitions must supply and validate the new
derivation; reusing the old annotation is insufficient. Independently validating
the same general typing rules at Core is part of this type-system goal, not an
unexplained second effect verifier.

### Disposition of the current fact inventory

This table assesses the [F01–F23 inventory](../effects-resources/first-slice-facts-and-obligations.md#effects-and-computation-facts)
under explicit lexical CPS. A row can contain both a reusable general fact and
deleted API behavior. These are design dispositions, not deletion receipts.
The existing E/R catalogue remains the detailed source-rule cross-reference.

| Fact IDs | Proposed disposition and remaining obligation |
| --- | --- |
| F01 | Reuse identity, kinds, method formation, imports and substitution through ordinary interface/nominal authentication. Dedicated effect declaration identity need not remain. |
| F02–F03 | Reuse requirement equality, composition and substitution. Exact rows/lacks or an ordinary replacement remain a representation decision; explicit service parameters may remove some implicit requirements. |
| F04 | Reuse ordinary payload/reply application and requirement composition. No dedicated request node is forced. |
| F05 | Reuse impl completeness and answer typing. Current handler clause coverage, bypass and exact row discharge need a selected translation or retirement; lexical application does not prove them. |
| F06 | Add complete callable usage/support/transition contracts and prove composition. Explicit CPS removes the implicit-stack query only when no admitted producer captures an unpassed remainder. |
| F07–F08 | Reuse reply/answer typing; replace hidden-capability usage/barrier checks with general context and value rules. Consuming use remains distinct from exactly one entry. |
| F09 | Lexical service application replaces nearest dynamic selection in this candidate. Any retained nearest/deep semantics requires explicit context passing and correspondence evidence. |
| F10 | Derive capture transfer from ordinary closure/state introduction. Delete implicit cut reconstruction only for the complete explicit boundary. |
| F11 | Derive consuming close, outside framing, live dependencies and completion from ordinary transition/state contracts. The old traversal is not itself a requirement. |
| F12 | Publish complete callable contracts across abstraction. A hidden request that still captures callers would leave this obligation unresolved. |
| F13 | Delete builtin cell Provider/acquisition authority. Retain general scope introduction and fresh activation realization where lexical ownership remains. No successor resource API is required. |
| F14–F15 | Generalize access versus ownership, support, escape and payload transfer through values/data/evidence. Remove cell-recipient exceptions. Access/loan formation still needs proof. |
| F16–F17 | Delete builtin cell mutation, snapshot and interception behavior. Any admitted ordinary mutable representation must separately justify its retention and access rules. |
| F18 | Delete cell interpretation and acquisition discharge. Reuse answer typing and general lexical-exit checks. |
| F19 | Delete cell payload/capacity restoration. General captured ownership and dependent support remain. |
| F20–F22 | Generalize completion ownership, consuming elimination, requirements, saved-result support and valid progress states. Current cleanup syntax, phase tags, dynamic reconstruction and least-residual-row algorithm are not forced. |
| F23 | Retain general backing validity and construction obligations. Native allocator/isolation assumptions remain explicit. Placement inference and runtime failure guarantees need their own contracts. |

Each retirement must name the actual producer and all consumers on the retaining
implementation. If a consumer still needs a fact not derivable from the chosen
type rules, that part remains open; labeling its query an ordinary interface
does not close the gap.

### State of the four-step route

1. The common normal-return, nonrecursive, fixed-scope fragment above now has
   concrete rules and discriminating derivations. Scope acquisition, abstract
   support/transition formation, recursion, loans and non-normal outcomes are
   not yet a complete calculus or inference design.
2. The live-frame set argument and worked positive/negative cases are derived
   here. Existing formal models are indexed with their transfer premises.
   General substitution, preservation, progress and elaboration are unproved.
3. The published-contract boundary and every F inventory entry now have an
   initial disposition. Their concrete Core representation, full E/R consumer
   audit and invalidation/authentication path remain to be completed.
4. The user subsequently requested token evaluation and step 4 implementation
   on 2026-11-12. The [initial nominal-usage slice](../../proposals/CP-0032-row-indexed-handler-contexts.md#authorized-initial-nominal-usage-slice)
   and [execution plan](../../tasks/TASK-0065-effects-through-ordinary-interface-composition.md#archived-execution-plans) bound that
   work. It begins with ordinary nominal states and rejects restricted closure
   capture and unsupported control combinations. This does not establish the
   remaining scope, outcome or full-calculus proof bridges above.
