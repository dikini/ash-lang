# Operational bridges for continuation evidence

Related: [the bounded generic witness calculus](generic-witness-calculus.md),
[boundary and transfer contracts](boundary-transfer-contracts.md),
[component contract composition](component-contract-composition.md), and
[DN-0064: Logical account of Ash effects](../DN-0064-logical-account-of-ash-effects.md).

This note develops the connection from the abstract proof components to a
bounded operational account. It is a design investigation, not current Ash
semantics or a completed proof about Ash. The selected fragment remains
sequential, finite and normal-success; operation and resume operands are pure
atoms, and nested requests during an active clause or replay and suspending
cleanup are excluded. The existing Ash semantics is broader, including
effectful operand evaluation and outward requests from running cleanup.
The follow-on [machine invariant bridges](machine-invariant-bridges.md)
examine selection freshness, clause and ledger phases, reachable demand and
request provenance.

## 1. What selection must retain

A typed handler activation must relate the actual dynamic frame to its
admission evidence. At least the following fields and facts are needed:

- the exact effect identity and instantiated type arguments used for
  selection, together with the dynamic activation identity;
- the actual operation clause, pattern and saved lexical environment;
- the original checked handler answer, output bound and body admission;
- environment typing and the dependencies of saved values and evidence; and
- the clause's use demand and its abstract support requirements.

At a request, nearest-candidate selection chooses an actual activation in the
ordered stack. The same activation's clause and saved environment must enter
the clause configuration, and its original admission evidence must remain
with the captured handler. A pattern-binding lemma must establish that the
actual payload produces a well-typed clause environment without losing its
authority or dependencies. Freshness, support extraction and certificate
transport then relate the actual capture and the new clause capability.

This is stronger than storing an answer type and row in an unrelated
certificate. The [existing typed cut](TypedCut.lean) establishes how an
abstract typed frame path decomposes; by itself its certificate does not
name the concrete clause, payload or saved environment. Conversely, nearest
selection on a list does not prove that its selected runtime frame has a
valid typing derivation. A bridge must establish both facts for the same
activation, not merely for handlers with equal effect instances.

[GenericSelectionBridge.lean](GenericSelectionBridge.lean) connects the
existing nearest-selection, typed-cut and clause-boundary models for a
bounded activation record containing the effect key, dynamic and static
identities, clause, binder, saved environment and certificate. The checked
target contains the selected record's clause, payload-bound environment,
captured segment and outside stack. The binding lemma derives its environment
typing from the saved environment and a typed payload. A separate checked
example shows that equal old cut certificates need not identify equal
clauses. Consequently, the bridge assumes admission for the selected whole
activation, a metadata relation connecting the cut owner to the abstract
subject and support, plus signature agreement, typed-path, transfer,
expression, prefix and exit contracts. It models an already evaluated payload, one
operation per instance and source-handler candidates only. It does not prove
these premises for Ash or include native and cell candidate selection.

## 2. Replay and close use different control

Replay must relate the realized branch to the selected segment, preserving
frame order, the selected admission certificate, the reply type and the
saved clause's continuation. Its component contract must make the branch's
authority and all surviving references valid. A return must relate the
actual answer and world to the suspended clause's expected state; it cannot
assume that the answer is independent of an owner that has just closed.

[GenericReplayBridge.lean](GenericReplayBridge.lean) composes an abstract
component's supplied entry and settlement laws with the existing finite
policy ledger. Under the component's supplied frame-translation law it
relates the entire realized segment to the source order, places a selected
frame carrying a supplied expected certificate above saved clause control,
derives mode-appropriate policy entry and return, and preserves demand
coverage. It proves retained-mode compatibility after replay derivatives and
the final move residual for covered demand. A finite policy can exhaust, so
compatibility alone does not guarantee another permitted replay. The entry
and retained-settlement contracts carry the supplied certificate into pending
and residual support. The model assumes the component relations and their
laws and a completed branch at return. Its marker-pop rule gives only the
control-list shape; it does not prove that branch evaluation reaches that
marker. The component action, key and ledger are independently supplied,
and no reply or answer values are represented. Connecting them to the same
actual capture and preserving value types and dependencies remain obligations,
as do ownership and alias preservation, interpreter validity, effect trace
and Ash replay correctness. The current frame translation is pointwise and
preserves the number of frames; it is a restriction of this experiment, not
a general requirement on every possible replay implementation.

[GenericSelectionReplay.lean](GenericSelectionReplay.lean) connects the
selected activation to this replay model under an explicit support-binding
premise. A further supplied translation law preserves the selected activation,
static identity, effect and certificate stamp in the realized frame. The
theorem derives the translated order and stamp from those assumptions; exact
restoration of the saved frame and environment needs a stronger law. Its
separate key projection does not prove synchronization with a runtime ledger.
Stamp preservation is one candidate relation, not a requirement that every
future multi-shot policy reuse the same dynamic activation identity.

[GenericReplayIdentity.lean](GenericReplayIdentity.lean) addresses part of
the key-binding gap separately. An abstract subject contains one key,
capture, certificate and mode; the entry and return relations look up and
update that subject's ledger slot and preserve other slots. The model carries
a Lean-typed reply, saved clause and branch, and its settlement contract
requires the supplied dependencies of the answer to remain live. It assumes
source authenticity for the capture and keyed component laws. Its reply and
answer types are not Ash typing derivations, and dependency-list completeness,
access authority, global freshness and branch evaluation remain unproved.
The raw entry and return relations admit transitions with fewer premises than
the conditional preservation theorems. Separate certified wrappers carry the
extra premises used by those theorems; a well-formedness proof must establish
them for every reachable raw-machine use. A checked example enters through
the raw relation even with empty demand and policy, illustrating why the
extra guard is needed. The certified demand guard still states that some
supplied demand trace begins with replay; a demand-adequacy proof must relate
that language to the actual current clause and its next action. Saved clause control is supplied
to the entry relation, not authenticated against an input machine stack. The
key-indexed map establishes one slot per key within this model only. The
separate [GenericLedgerInvariant.lean](GenericLedgerInvariant.lean) defines
slot-key agreement and uniqueness of a capture across keys and proves their
preservation by replay entry and return, assuming they held beforehand. This
does not prove that selection establishes them, that capture equality denotes
the actual owned authority, or that authority outside the ledger is accounted
for. Its capture-uniqueness condition includes consumed entries, so it is a
strong sufficient invariant that may need phase-sensitive refinement for
later transfer or reuse. Under explicit entry and retained-settlement
`SegmentLaws`, the model proves that source-segment binding survives into
residual support. The entry law is a sufficient condition applying to both
modeled modes; it is not shown necessary for all move implementations. The
model does not prove that component operations satisfy those laws, preserve
every support projection, or permit another replay.

[GenericSelectedReplayIdentity.lean](GenericSelectedReplayIdentity.lean)
connects the actual selected subject to the keyed replay entry by using that
subject as the capture stored in the ledger. Under explicit support, source
and certificate projection laws, it derives a running slot containing the
same subject, key, mode, reply and realized branch, together with translated
frame order and the selected activation stamp. It does not construct the
support or prove that the supplied projections and keyed component operations
describe Ash execution. The selected clause's typing is proved separately
under its own admission premises, not imported into this keyed-entry result.
Under the separate segment laws, `selected_retained_source_survives` also
establishes source binding after retained settlement for that selected
subject. `selected_retained_return` additionally derives a ready ledger with
the same selected subject and key, derivative demand and policy, residual
readiness and the supplied result-dependency safety. It does not establish
another replay, preservation of all support projections, or authentication of
the saved clause prefix against an input machine stack.

Close does not restore the captured source handlers. Each owned action runs
at its actual structural closing position, with whatever action-local and
still-enclosing interpretation that position permits. The ordinary action
trace and changes to permitted outside shared state remain observable in the
chosen comparison; a row bound does not assert rollback or erase an action's
effects. The abstract finite schedule theorem requires these position and
component facts as premises, not as consequences of the list of owners.

## 3. Rows, request traces and interpreter provenance

An effect row is a static upper bound on requirements. It is not a log of
observable events, and an internal request handled by a captured handler need
not remain in the enclosing outward row. A useful operational bridge must
therefore distinguish at least:

1. the exact instance requested at the action's actual position;
2. the nearest candidate selected for that request, including whether it is
   available there;
3. effects emitted by the selected interpretation and callback; and
4. the source-facing observation chosen for the correspondence, including
   trace order and the final result.

A row-soundness result must state which requests are discharged internally
and which remain outward requirements. A trace inclusion bound alone cannot
establish that two runs have the same ordered observations or that a
particular interpreter is the one allowed at that position. An Ash
simulation must separately relate these instrumented labels and projections
to Ash's operational semantics.

For example, suppose a body performs `I.op` and the selected handler's clause
emits an external audit label before resuming. The internal request trace
contains `I`, while the chosen source-facing trace contains the audit label;
the handler's outward row can require the audit effect without containing
`I`. A condition that every raw request instance occur in that outward row
would reject this ordinary handling pattern. Conversely, bounding the audit
event alone does not identify the handler that interpreted `I` or prove that
the event was emitted in the required order.

[GenericEffectTrace.lean](GenericEffectTrace.lean) connects a supplied
position-indexed component-action run to a log pairing recorded requests with
recorded events. Under per-entry interpreter and row contracts,
`complete_staged_logged` constructs the same staged run, preserves the
supplied lifecycle equation and outside invariant, and checks each listed
event against the supplied event-to-effect mapping and row predicate. Its
small example distinguishes different output at two positions for the same
request. Per-entry checks are vacuous for an empty log, so the supplied
action semantics must separately justify that its log is complete and
faithful, including transitive interpretation effects. The theorem does not
require a distinct schedule or initially live owners and does not establish
exactly-once cleanup. The model does not identify Ash's row with a set of
runtime log events, model intermediate action states, derive actual contexts,
or prove the cleanup provenance condition below.

[GenericLogIntegrity.lean](GenericLogIntegrity.lean) adds a separate
actual-event sequence to each supplied component action. Assuming that each
action has a recorded log whose projected events equal its actual output in
order, and that each recorded entry meets its interpreter and row contract,
`account_actual_run` relates the same positioned action run to its logs and
derives a bound on that actual-event sequence. `complete_staged_actual` also
constructs such a run under the separate staged-progress and lifecycle laws.
An empty log cannot account for a nonempty output under this contract. Event equality alone still cannot
authenticate the request that produced the events; a checked example admits
a fabricated request with the same output. Another shows that omitting a
request that emits no events is invisible to event equality. This matters for
cleanup-context checking, which concerns actual transitive requests as well
as visible events. Recording availability, request-log completeness and
authenticity, event exactness and interpreter fidelity must therefore be
justified for an Ash bridge. The current contract assumes recording
availability, event exactness and per-entry interpretation; it does not yet
express or prove request-log completeness or authenticity.

Current Ash's [scoped cleanup rules](../../../spec/static-semantics.md#scoped-cleanup-actions)
add a provenance-sensitive condition. If the nearest matching candidate for
an actual transitive action request is a removed source or generated hook
handler, abandonment is rejected; an outer same-instance handler or builtin
interpreter cannot silently replace it. Action-local and eligible surviving
interpreters remain candidates in the specified order. This is stronger than
requiring that some matching handler exists outside the capture.

[GenericCleanupContext.lean](GenericCleanupContext.lean) checks that property
for a supplied finite ordered candidate list with exact effect keys. It proves
that a nearest removed candidate blocks all outer alternatives, and that a
nearer usable match takes precedence. The candidate construction, lexical
instantiation, actual callback requests and reachability are not modeled; the
result is not a proof that Ash implements or admits any particular cleanup.

## 4. Evidence and retention

The selection experiment asks whether the selected activation's actual
clause and lexical environment can be connected to the typed cut. The replay
experiment asks whether supplied component laws compose with the policy
ledger and saved control. The effect-trace and log-integrity experiments ask
whether supplied recording and position-specific contracts compose with an
action run. The cleanup-candidate experiment asks whether nearest selection
distinguishes an unavailable inner candidate from a usable same-instance
outer candidate. Retain these files as design evidence while their stated
lemmas and examples compile with warnings denied; otherwise correct or remove
them. They do not define Ash behavior.

From `docs/design/retained-control`, run:

```sh
lean -DwarningAsError=true ../effects-logic/GenericCleanupContext.lean
```

The other experiments import the earlier models. Build those modules in a
fresh temporary directory, then check the bridges:

```sh
ash_proof_dir=$(mktemp -d)
for ash_module in Selection TypedCut GenericBoundary GenericLink GenericActions; do
    lean -DwarningAsError=true -R ../effects-logic -o "$ash_proof_dir/$ash_module.olean" "../effects-logic/$ash_module.lean"
done
LEAN_PATH="$ash_proof_dir" lean -DwarningAsError=true -R ../effects-logic -o "$ash_proof_dir/GenericCutBoundary.olean" ../effects-logic/GenericCutBoundary.lean
LEAN_PATH="$ash_proof_dir" lean -DwarningAsError=true -R ../effects-logic -o "$ash_proof_dir/GenericSelectionBridge.olean" ../effects-logic/GenericSelectionBridge.lean
LEAN_PATH="$ash_proof_dir" lean -DwarningAsError=true -R ../effects-logic -o "$ash_proof_dir/GenericReplayBridge.olean" ../effects-logic/GenericReplayBridge.lean
LEAN_PATH="$ash_proof_dir" lean -DwarningAsError=true -R ../effects-logic -o "$ash_proof_dir/GenericReplayIdentity.olean" ../effects-logic/GenericReplayIdentity.lean
LEAN_PATH="$ash_proof_dir" lean -DwarningAsError=true -R ../effects-logic ../effects-logic/GenericLedgerInvariant.lean
LEAN_PATH="$ash_proof_dir" lean -DwarningAsError=true -R ../effects-logic -o "$ash_proof_dir/GenericSelectionReplay.olean" ../effects-logic/GenericSelectionReplay.lean
LEAN_PATH="$ash_proof_dir" lean -DwarningAsError=true -R ../effects-logic ../effects-logic/GenericSelectedReplayIdentity.lean
LEAN_PATH="$ash_proof_dir" lean -DwarningAsError=true -R ../effects-logic -o "$ash_proof_dir/GenericEffectTrace.olean" ../effects-logic/GenericEffectTrace.lean
LEAN_PATH="$ash_proof_dir" lean -DwarningAsError=true -R ../effects-logic ../effects-logic/GenericLogIntegrity.lean
```
