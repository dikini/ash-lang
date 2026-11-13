# Composing continuation component contracts

Related: [the bounded generic witness calculus](generic-witness-calculus.md),
[clause-boundary and capture-transfer contracts](boundary-transfer-contracts.md),
and [generic support composition](generic-support-composition.md).

This note develops proof interfaces for the next part of the bounded
calculus. It is design research, not Ash semantics. Its subject remains a
finite, sequential, normal-success fragment. The component relations below
are assumptions that a particular witness implementation must establish;
they are not consequences of an interface name, a row, or a use policy.
The follow-on [operational evidence bridges](operational-evidence-bridges.md)
examine how these contracts relate to selected activations and effect traces.

## 1. Ownership and access are different relations

The transfer experiment associates each owner with one holder and moves
captured owners from their frame holders to a continuation holder. This
describes the location of the completion obligation. It does not by itself
describe which principals can access each owner.

For example, suppose frame principals `f1` and `f2` respectively own `a` and
`b`, and initially each can access only its own owner. If transfer maps both
principals to `k` and the access rule grants `k` every owner it holds, then
the transported `f1` principal acquires access to `b`. Every owner still has
exactly one holder, but the access relation has changed. Conversely, leaving
`f1` unchanged loses its former access to `a`. Neither result proves a flaw
in Ash; these are alternative interpretations of an abstract candidate map.

A certificate-transport contract therefore has two distinct parts:

- Reassign each captured completion obligation once, preserving owner
  identity, phase and component state, and framing noncaptured obligations.
- Re-establish each required access, lifetime and dependency fact under the
  new authority. Preserve the intended distinction between unrelated grants,
  or explicitly justify any newly permitted access under the selected
  observation and component policy.

[GenericTransport.lean](GenericTransport.lean) checks a finite certificate
model for this distinction. Given pre-transfer claim validity, unchanged
opaque component state and claim-scoped access transport, its
`certificate_transport` derives validity of the rebased claims. The file
also checks both loss of old access and creation of cross-owner access under
the holder-equals-principal interpretation. As a contrasting model,
`certificate_transport_with_fixed_access` keeps principals and explicit
per-owner rights fixed while moving the owner locus. It does not prove that
those rights remain live or justified in a real component. A separate
relational stability premise is required for component invariants; merging
frame holders can break such an invariant even when each individual claim
transports. The model does not construct an access relation or prove lifetime,
component-operation or Ash contracts.

[GenericIntegration.lean](GenericIntegration.lean) connects the two ownership
and certificate models. It proves that their holder representations and
pointwise transfers agree under an injective adapter, then applies certificate
transport to the `GenericTransfer` post-world. Under that model's freshness
predicate over ledger, holder and evidence maps, it also shows that a
certified subject at the capture originated in a selected frame. The model
does not represent all machine frames or prove whole-configuration freshness.
Access transport, complete frame extraction and component laws remain
premises. This is a connection between the two abstract models, not a proof
that the compiler or runtime establishes those premises.

For example, an implementation could retain per-owner or per-origin grants
under a common continuation holder, or define a richer relation between old
and new principals. These are candidate interpretations, not a requirement
to add a particular source type or runtime representation. Whether access
rights need to be observationally unchanged or may be widened is a contract
decision for the relevant component and policy.

## 2. Composition at actual close positions

A support link contains an ordered sequence of owned actions `a_1 ... a_n`.
The interpreter for `a_i` is resolved at its actual structural position
`K_i`, after the earlier close actions and with captured source handlers
removed. A component's local readiness predicate `Q_i(W, K_i)` includes its
authority, dependency phase, rely conditions and required interpreter. Its
action relation is `Step_i(W, K_i, W', trace_i)`. A shared outside condition
`O(W)` describes preserved authority, lifetime and relevant invariants; it
can allow the actual shared state to change.

A sufficient, deliberately strong set of compositional assumptions is:

1. Every `Q_i(W_0, K_i)` and `O(W_0)` hold at the start of this atomic
   successful close. The `K_i` are the actual remaining stacks for the
   selected schedule, not arbitrary predicted interpreters.
2. When `Q_i(W, K_i)` holds, a permitted successful `Step_i` produces a
   trace allowed by its declared bound. For availability or progress, a
   separate premise must show that such a step exists; preservation alone
   does not supply one.
3. For each `i < j`, a successful `Step_i` taken while `Q_i(W, K_i)` and
   `Q_j(W, K_j)` hold preserves `Q_j(W', K_j)`. Each step also preserves
   `O`, allowing whatever state updates `O` admits.
4. Each action's postcondition discharges its own obligation once. A separate
   finalization law, or stability of the required earlier postconditions
   across every later action, establishes the final owner interface and
   validates all surviving result and outside dependencies. Postconditions
   established at different intermediate worlds cannot simply be conjoined
   at the final world. Effect bounds compose into the close bound admitted by
   the clause.

By induction over the supplied schedule, condition 3 preserves every future
readiness fact and `O` until its turn; condition 2 bounds each emitted trace;
the separate law in condition 4 supplies the completion interface. Pairwise stability is only a
sufficient condition. A joint witness, a staged protocol, or a contract whose
later precondition is newly established by an earlier action can support
cases this simple rule rejects. The assumptions have to be discharged for
the actual actions, descriptors and interpreter positions. They cannot be
read off from the owner order alone.

For example, an earlier action `C` can change a shared provider's state so
that a later action `B` is disabled, even though the provider remains live and
`B` still precedes the provider's close. Structural order alone therefore
does not establish `B`'s readiness; either the contract for `C` preserves
`B`'s rely condition or a joint protocol must re-establish it.

[GenericActions.lean](GenericActions.lean) proves a version of this finite
schedule argument: given initial readiness, a duplicate-free supplied schedule,
and local progress, frame, pairwise rely and event-bound laws, it constructs a
complete run whose final state satisfies the outside invariant and whose
events meet the bound. The model uses an explicit context function indexed by
the remaining schedule; its laws do not prove that the function matches actual
Ash frames. `complete_with_lifecycle` connects this same position-indexed run
to a local lifecycle law: scheduled owners are no longer live and unscheduled
owners retain their previous liveness. The result assumes the local lifecycle
law; it does not infer it from a component's name or type. That law rules out
creating owners or closing another owner as a side effect of one scheduled
action. The theorem does not itself establish that a scheduled owner was
initially live or authorized; the readiness contract must supply those facts
if the application needs them.

With a duplicate-free schedule and an additional premise that every scheduled
subject starts live, `run_live` proves that each action in the supplied run
starts with its subject live and ends with it non-live.
`complete_with_live_subjects` obtains this fact for the constructed run as
well. These are lifecycle facts in the abstract model; they do not establish
an actual release event, authority or the meaning of component completion.

The same file also proves `complete_staged_with_lifecycle`. It replaces the
requirement that every later action is initially ready with a supplied stage
invariant: the current stage establishes the next action's readiness, and the
action establishes the next stage. Thus an earlier action may enable a later
one. The theorem obtains the final `stage []` on the same run; the witness
must define that predicate and prove it entails the required final interface.
Unlike the pairwise theorem, its statement does not require distinct owners:
it can describe a repeated subject and does not establish exactly-once
discharge. A close protocol needs an appropriate distinctness, initial
liveness and completion-accounting argument. As with the pairwise theorem,
local action availability is an assumption. A non-circular application must
give a concrete state-based stage predicate and establish its local laws
without assuming the desired complete run. The local lifecycle law permits
one action to make an already-live owner ready; it does not permit creating a
previously non-live owner.

The file's finite enablement example supplies such a state-based stage
predicate and local laws: the first action changes state from `0` to `1`,
which makes the second action ready; the second changes it to `2`. Lean checks
that the second action is not initially ready and constructs the staged run.
This example exercises the staged theorem, not the owner-lifecycle or Ash
effect semantics.

## 3. Replay and clause return

The component conditions must also connect the whole suspended clause, not
only its saved capture. Replay entry reserves a use and relates the live
frame to the busy ledger; its realized branch must preserve the selected
handler certificate and the requirements of the saved clause and outside
roots. When that branch returns, its result must remain valid after branch
owners have normally closed. Settlement then restores the clause and
transports the residual support to the returned world; the derivatives of
demand and policy preserve their inclusion.

Close need not restore the captured source handlers. It must use the closing
interpreters at the actual positions and establish the promised closed-state
postcondition. Clause return checks that postcondition on the actual result
and world, then finishes the same ledger and reconnects the outside context.
The contracts may allow observable mutations of an outside shared owner;
they must preserve the outside relation and effect bounds rather than an
unchanged snapshot.

These contracts give case-specific hypotheses for a preservation proof.
They do not yet prove that arbitrary Ash components satisfy the hypotheses,
that the support producer finds all relevant references, that the suspended
context has the required typing, or that action-time interpreters exist.

## 4. Evidence and retention

The certificate experiment asks which per-claim facts survive a transfer and
whether holder rebasing also preserves authority distinctions. The schedule
experiment asks whether local readiness, interference and frame laws compose
over a finite sequence of actions. Retain these research artifacts while their
stated theorems and counterexamples pass with warnings denied; otherwise
correct or remove them. They do not implement or specify Ash.

From `docs/design/retained-control`, run:

```sh
lean -DwarningAsError=true ../effects-logic/GenericTransport.lean
lean -DwarningAsError=true ../effects-logic/GenericActions.lean
```

To check their adapter using the actual imported modules, from the same
working directory run:

```sh
ash_proof_dir=$(mktemp -d)
lean -DwarningAsError=true -R ../effects-logic -o "$ash_proof_dir/GenericTransfer.olean" ../effects-logic/GenericTransfer.lean
lean -DwarningAsError=true -R ../effects-logic -o "$ash_proof_dir/GenericTransport.olean" ../effects-logic/GenericTransport.lean
LEAN_PATH="$ash_proof_dir" lean -DwarningAsError=true -R ../effects-logic ../effects-logic/GenericIntegration.lean
```
