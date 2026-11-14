# Machine invariant bridges for continuation evidence

Related: [operational evidence bridges](operational-evidence-bridges.md),
[the bounded generic witness calculus](generic-witness-calculus.md), and
[DN-0064: Logical account of Ash effects](../DN-0064-logical-account-of-ash-effects.md).

The follow-on [completed product trace report](completed-product-traces.md)
connects use events, cleanup microtraces, request records and a modeled owner.

This note develops local obligations exposed by the previous bounded
proofs. It records exploratory models and their checked scope; it does not
change Ash semantics or establish a simulation of the Ash machine. The
executions are sequential and finite and retain the restrictions stated in
the bounded calculus.

## 1. Selection and global capture identity

The replay ledger's earlier invariant requires each slot key to match its
subject and forbids equal capture identities under distinct keys. Replay
entry and return preserve that invariant if it already holds. To establish
it at selection, [GenericLedgerSelection.lean](GenericLedgerSelection.lean)
proves a stronger characterization: given an already well-formed ledger and
a fresh key, inserting a ready entry preserves the all-entry invariant exactly
when its capture identity is absent from every existing entry.

That invariant reserves identities even after an entry is consumed. The same
file checks a second invariant that compares only active entries. In this
model `ready` and `running` are active and `consumed` is inactive; there is
no explicit close, finished, deletion or cleanup transition. A checked
example shows that a consumed entry can share its capture identity with a
new ready entry under the live-only invariant but not under the all-entry
invariant. This is a distinction between two bookkeeping policies, not a
proof that reusing any real resource, key or capture is safe.

The live-only model can derive freshness for the new capture from explicit
post-transfer premises: globally unique authority in its abstract authority
relation, authentication of the prior live entries, a grant to the new
holder, an injective key-to-holder mapping and a fresh key. The file also
checks that the new ledger is authenticated under the supplied authority.
Those premises describe what a concrete transfer must establish; the model
does not establish them. In particular, distinct capture names may still
refer to overlapping real owner obligations, and an old reference or frame
may remain outside the ledger.

[GenericLedgerReachability.lean](GenericLedgerReachability.lean) combines
the empty-ledger result, freshness-guarded selection and raw replay entry and
return in one finite transition relation. It proves the live-ledger invariant
for every state reachable from its empty ledger and checks an inhabited
selection–entry–return example. A modeled clause-control entry or return
projects to a transition of the same ledger and world. Selection in this
reachability model does not create a clause frame, and its world-transfer
relation is arbitrary: neither the proof nor the projection establishes real
owner transfer, authority or a complete-machine invariant.

Freshness of a continuation key and freshness of a capture identity are
separate facts. The earlier [transfer model](GenericTransfer.lean) uses its
fresh name as a capability identity; the ledger model has separate key and
capture fields. Connecting them requires a justified mapping or a fresh
capture allocation, plus actual authority and access preservation. Matching
the names of the two freshness predicates is not a proof of that bridge.

[GenericAuthorityBridge.lean](GenericAuthorityBridge.lean) joins the transfer
model's owner-to-holder map and capture registry to the separate keyed ledger.
Given authentication of existing live entries and a fresh capture identity,
the modeled transfer and insertion authenticate the resulting live entries.
An old entry is preserved only at a different key: insertion can overwrite
the new key. With a fresh key and a previously well-formed live ledger, the
result remains well formed. If old footprints exactly describe their captured
owners, transfer preserves that exactness for surviving old entries and makes
the new footprint exact in the modeled holder map. Selected owners and the
advertised owners of a prior live capture are disjoint in that map.

The registry matters even when a capture has no owners: owner disjointness
alone cannot establish identity freshness. A separate checked example shows
that authenticating only the advertised footprint can hide an actual owner.
Neither exactness in this map nor registration establishes faithful extraction
from Ash, authority outside the map, reference access, alias safety, lifetimes
or preservation through branch execution.

## 2. Clause marker and ledger phase

The earlier replay model described the return marker and saved clause control
but did not update a clause frame's state when the marker was removed. The
separate [GenericControlOwnership.lean](GenericControlOwnership.lean) model
adds explicit `ready`, `busy` and `consumed` clause markers. Its entry rule
starts from the actual clause-control list, records that prefix and outside
context in the same keyed running slot, and installs the branch above a busy
marker. Its return rule requires the return marker above that busy clause,
reads the matching running slot and changes the clause marker to `ready` for
retained use or `consumed` for move use. The checked
`step_control_synchronized` theorem relates these local source and target
shapes to the corresponding ledger phases.

This is a local control model. Its rules do not establish policy guards,
branch evaluation to the return marker, uniqueness of all clause markers,
or authentication of a complete outside stack. Its state does not contain
the active expression or returned answer, so the theorem does not prove value
delivery. The marker convention is a bounded candidate, not a claim that
current one-shot Ash uses the same intermediate phase representation.

[GenericMachineLedger.lean](GenericMachineLedger.lean) connects these local
control steps to both ledger policies above: each displayed entry or return
preserves the all-entry and live-entry ledger invariants when they hold at
the source. It does not add a selection transition or prove that unrelated
machine and branch-evaluation steps preserve those invariants.

## 3. Reachable demand and the current clause

The bounded [GenericDemandAdequacy.lean](GenericDemandAdequacy.lean)
connects the toy expression-and-saved-frame producer to the finite replay
ledger. After any modeled successful toy path, the demand computed for the
reachable control is included in the derivative of the initial demand by
the completed action prefix. It need not be equal: choosing a conditional
branch can remove traces that remain in the earlier overapproximation.

When the actual toy control is a replay expression, the stored ready ledger
contains the corresponding residual, and the mode, coverage, source and
component premises hold, `reached_ready_replay_entry` derives the replay
head and the policy-entry guard. A second lemma advances a retained keyed
return and a completed toy replay to corresponding residuals. It assumes
both transitions; it does not prove they are the same execution, establish
that component entry is available, or give an Ash demand producer. The toy
fragment has no substitution, real handler frames, effectful resume operand
or nested capture. Its checked second-replay example establishes a possible
finite path, not unrestricted multi-shot behavior for arbitrary Ash code.

[GenericDemandControl.lean](GenericDemandControl.lean) goes one step further:
it puts the toy expression and its saved stack in the same product state as
the keyed ledger and clause-control list. Its retained replay cycle shares
that state through entry, a supplied branch-completion relation and return;
the path projects to the toy control model with the same completed replay
event. Resource-free examples inhabit one cycle and a two-replay path using
the same clause boundary and key; the saved expression stack advances between
the two. Both corresponding policy-machine entry steps, demand coverage and
mode-compatibility conditions are checked. The product transition
constructors do not themselves enforce policy guards, and the branch relation
does not produce the answer supplied to settlement. The model has no close or
clause-finish transition, so it does not model a complete retained protocol.
It does permit administrative clause work after move consumption; a checked
example returns through a saved `let` while the slot remains consumed.
It does not prove branch execution, component availability, actual effect
interpretation or Ash behavior.

[GenericProductLedger.lean](GenericProductLedger.lean) connects the product
transitions to live-ledger preservation. It proves that every finite product
path preserves the invariant, and composes this with the preceding guarded
ledger reachability result when the product's starting ledger and world are
supplied as the reached ledger state. This does not construct the product
control state at selection; the ledger reachability relation also permits an
empty path and need not select the product subject. A supplied branch relation
may change the world without changing the ledger, so this does not establish
authority coherence between them. Because the product's raw replay entry
remains unguarded, ledger well-formedness here does not establish policy safety.

[GenericRegularPolicy.lean](GenericRegularPolicy.lean) addresses the finite
trace-list representation's limit for the retained policy. It defines one
four-state automaton for `R* D F` and proves that it accepts exactly the
finite completed traces from `ready` to `done` in the existing retained-mode
macro-action machine. In particular, every finite replay count is covered
without enumerating an upper bound. This is a policy-language result, not a
proof that replay or cleanup is available, that an execution terminates, or
that arbitrary automata can be inferred and checked by the compiler.

[GenericRegularCompletion.lean](GenericRegularCompletion.lean) connects this
automaton to the finite-list product. A finite policy passes the retained-mode
check exactly when each trace it lists is accepted by the automaton; this is
inclusion, not equality, and holds vacuously for an empty policy. Given initial
tracking, a completed product path and a retained-compatible finite policy,
the path's use trace is accepted by the automaton. This is conditional on the
existing path and local guards; the theorem does not require that the subject
itself have retained mode or show that a path exists.

The same file proves that every finite list of traces has a length bound and
therefore omits some accepted `Rⁿ D F` trace. A single finite-list policy
cannot represent the unbounded language, although separate finite policies
can describe traces with arbitrarily many replays. Supporting the
unbounded policy within the product needs another policy representation and
corresponding derivative and checking rules.

[GenericGuardedProduct.lean](GenericGuardedProduct.lean) tracks the actual
keyed slot's stored demand and policy as derivatives of their initial values
along every path of the replay-only toy product, including running and
consumed states. Given an initially synchronized slot, demand coverage and a
compatible fixed mode, it derives the replay-entry guard at reachable states
for both retained and move use. Consequently every such raw path can be lifted
to a relation that enforces the guard. The result does not assume a separate
mode check at each reached state. It does assume the initial conditions and
does not supply a component action or prove branch progress. A checked
counterexample starts with a replay expression and a stale, incompatible
stored demand: raw entry admits it and guarded entry rejects it. It is not a
counterexample reachable from the stated initial conditions.

[GenericProductCompletion.lean](GenericProductCompletion.lean) separately
extends the product with guarded replay, atomic close, saved administrative
work after close, and clause finish. Close updates the keyed policy to
`closed`; move consumption uses a distinct `consumed` policy state. Both use
the consumed control phase to prohibit further replay. Finish requires the
appropriate residual demand and policy and a supplied discharge predicate,
then places the entry in `done` and removes the modeled clause marker. A
finished configuration has no transition in this relation.

One checked path on a single subject performs `R R D F`, yields a close log
`[7]`, and reaches `done`; another checks a saved `let` step after close.
These examples use a unit world and support, trivial branch execution, and an
abstract close whose discharge predicate is true. The path theorem bounds
only explicit close logs by the close contract's assumed allowed-event law;
it does not account for effects of branch execution. Close is atomic and
successful when its supplied operation exists, not the suspendable,
potentially outward-requesting cleanup of the current Ash specification.
The automaton connection above checks completed traces but does not replace the
product's finite-list policy representation. No result here proves general
replay or close availability, discharge across arbitrary world changes,
returned-answer correctness, or an Ash simulation.

[GenericCompletionInvariant.lean](GenericCompletionInvariant.lean) carries
the stored-language tracking invariant through arbitrary finite paths of the
completion relation, including work after close and both finish cases. Given
an initial slot synchronized with the translated clause demand and a chosen
policy, any path that reaches `finished` has a use trace admitted by both
initial languages. This conclusion relies on the completion constructors'
local guards, including finish's demand-head and coverage premises; this lemma
alone does not derive those premises or establish progress.

For a replay-only product prefix, initial synchronization, coverage and mode
compatibility derive the stronger replay guard used by completion, and that
guard implies the earlier policy-entry guard. This connects the replay-only
prefix to the completion guard.

[GenericCompletionClause.lean](GenericCompletionClause.lean) extends the
clause projection through active completion paths, including close and saved
work after close. Given initial tracking and coverage, the current clause's
demand is included in the keyed slot's stored residual, which is included in
its stored policy. Branch selection can narrow the current demand. At a ready
replay or close, initial mode compatibility then gives the corresponding full
local guard. At a clause boundary, tracking and coverage also give the finish
head and coverage, including after close or move. A finish transition also
requires the matching consumed or closed entry, the consumed clause-control
shape, and the abstract discharge predicate.

These last results concern paths already in the guarded completion relation:
the relation's earlier steps carry their local guard premises.

[GenericRawCompletion.lean](GenericRawCompletion.lean) addresses that
dependency with a separate active-path relation. It removes the replay and
close demand and policy guards, while retaining keyed control and modeled
component-operation premises. From an initially tracked slot, initial demand
coverage and mode compatibility, it derives the replay and close guards at
the relevant raw-reachable ready states. At a raw-reachable clause boundary,
tracking and coverage also give the finish head and coverage. Under the same
initial assumptions, every finite raw active path lifts to a guarded
completion path with the same use events and some cleanup log. The raw path
relation erases cleanup logs, so the path-lifting theorem cannot compare those
logs; the step-lifting theorem preserves each step's log. The model
assumes a close or replay operation exists when that transition occurs, and it
does not establish progress.

[GenericRawFinish.lean](GenericRawFinish.lean) adds an unguarded terminal
boundary after a raw active path. Its moved and closed cases retain the keyed
entry, consumed control shape and discharge premises, but omit the finish
demand and policy guards. Initial tracking and coverage derive those guards;
with initial mode compatibility as well, the complete raw path lifts to a
guarded finished path with the same use events and an existential cleanup
log. Its completed use trace is therefore admitted by both the initial clause
demand and policy. This is a safety correspondence for supplied successful
transitions, not a proof that a component operation or discharge is available.

The distinction matters: [GenericCompletionCounterexample.lean](GenericCompletionCounterexample.lean)
checks a move-mode state whose stored demand permits replay and finish, while
the saved clause actually demands replay, close and finish. The local replay
guard passes, and a modeled replay exposes the saved close in a consumed state
with no next step. The initial state is deliberately unsynchronized; this is
not a counterexample under the synchronized initial conditions above or to
Ash. It shows that the completion constructors' local guards alone do not
establish the connection between the stored policy and the actual clause.

## 4. Silent requests and changing interpreter contexts

Event-log equality alone cannot establish request provenance: an action can
make a request that emits no source-facing event. In
[GenericRequestProvenance.lean](GenericRequestProvenance.lean), an
independently supplied microstep relation labels requests and events. Each
recorded request obtains its candidate list from the state immediately before
that request. The checked `request_exact` theorem preserves the identity,
order and multiplicity of request labels, and `recorded_step` connects every
entry to a labeled step in the supplied run. A separate local premise bounds
event labels.

The examples include a request with no emitted event whose nearest removed
candidate blocks cleanup, and two identical requests whose candidate contexts
change between steps. The latter shows why using only the initial context can
accept a later request incorrectly. The experiment's `admissible` predicate
requires every request to have a usable candidate; it excludes unresolved
outward requests and is not a complete effect interpretation model.

These results are exact relative to the supplied instrumented run. They do not
show that Ash labels every transitive request, that the state-to-candidates
function reconstructs actual lexical and resource contexts, or that the
separate action-log model is a faithful refinement of these microsteps. If an
Ash step can request and emit together, the refinement must preserve their
relative order when mapping it to this model's separate labels. The current
cleanup specification's nearest-candidate restriction remains the authority
for Ash behavior, as linked in the [operational bridge](operational-evidence-bridges.md#3-rows-request-traces-and-interpreter-provenance).

[GenericProvenanceLog.lean](GenericProvenanceLog.lean) encodes a supplied
microstep trace as request cells and event cells. Its checked projections
recover the exact position-specific request records, emitted events and
their interleaving. Event-only cells are explicitly distinguished from
requests. This gives a trace-level bridge to the existing event projection,
not a proof of the existing per-request interpretation contract or an
identification of a hidden actual microtrace with a chosen recording.

The same file checks a limitation of grouping every request with one
contiguous block of causally attributed output: a nested request may return
before its enclosing request emits again. The counterexample uses explicit
causal labels in its own toy model; those labels are not derived from Ash or
from the microstep labels above. It identifies a requirement for a richer
trace relation when the correspondence needs causal attribution.

[GenericCleanupMicrosteps.lean](GenericCleanupMicrosteps.lean) tests what an
atomic close summary leaves out. A single abstract cleanup owner moves from
armed to running, can emit effects or suspend on a request, resumes on the
matching reply, and eventually may finish. Every finite modeled path preserves
start and finish counts; on a completed path each is exactly one. After the
action starts and before it finishes, the modeled completion obligation remains
required, including while suspended. A checked example suspends without a
reply, so the model does not assume progress.

Two completed modeled runs have identical emitted-effect projections even
though one makes an outward request and the other does not. A summary of a
completed run can retain its entire ordered abstract trace, but the model does
not establish that replacing the run by an atomic step preserves interactions
with its environment. Its phase rules are stipulated for one owner; it does
not model callback evaluation, interpreter selection, other owners, movement
of the suspended state, failure or Ash reachability. In particular, its local
rule that a suspended owner resumes only on the matching reply does not rule
out other machine activity while the owner is suspended.

[GenericCleanupCloseRefinement.lean](GenericCleanupCloseRefinement.lean)
constructs an instance of the abstract close contract from a completed
permitted microstep path for one keyed owner. Its world records the key,
capture, support and action phase. Discharge follows from reaching `done`,
and the contract's observation bound follows by induction from admissibility
of each microstep. The model derives one start and one finish and retains the
completion obligation at any started but unfinished prefix of the summarized
run. Its observation log includes requests and replies as well as effects;
it is not an effect-row log. The per-step admissibility predicate is supplied,
not derived from an Ash row or interpreter context.

This is an adapter built by defining close in terms of an existing completed
micro-run. It does not refine an independently specified close implementation
or prove that an atomic step preserves interactive behavior. Multiple owners,
callback execution, movement, failure and progress remain outside the model.
[GenericCleanupProductExample.lean](GenericCleanupProductExample.lean)
checks one product execution using this adapter: the same keyed owner closes
and the clause finishes, with a trace containing an effect and a matching
request and reply. This is an inhabited single-owner example with a trivial
admissibility predicate and no replay. The product still treats close
atomically, and the example does not authenticate world identity across
replay or prove interactive scheduling.

## 5. Evidence and retention

These experiments ask whether selection can establish a ledger invariant and
preserve modeled owner footprints, whether local control and ledger phases
agree, whether reachable syntactic demand provides a replay guard, whether a
bounded product can complete a retained protocol, and whether a request
recorder preserves silent requests and their position-specific contexts. The
cleanup microstep experiment asks whether a pending action retains its
completion obligation across an abstract request and reply, and compares full
request-aware traces with emitted-effect-only projections.
Retain each artifact
only while its stated results and counterexamples compile with warnings
denied; otherwise correct it or remove it. They are not product code.

From `docs/design/retained-control`, the imported modules and bridges can be
checked in a fresh temporary directory:

```sh
set -e
ash_proof_dir=$(mktemp -d)
for ash_module in GenericDemand GenericLink GenericCleanupContext; do
    lean -DwarningAsError=true -R ../effects-logic -o "$ash_proof_dir/$ash_module.olean" "../effects-logic/$ash_module.lean"
done
for ash_module in GenericReplayBridge GenericReplayIdentity GenericLedgerInvariant GenericControlIntegration; do
    LEAN_PATH="$ash_proof_dir" lean -DwarningAsError=true -R ../effects-logic -o "$ash_proof_dir/$ash_module.olean" "../effects-logic/$ash_module.lean"
done
for ash_module in GenericLedgerSelection GenericControlOwnership GenericRequestProvenance GenericDemandAdequacy; do
    LEAN_PATH="$ash_proof_dir" lean -DwarningAsError=true -R ../effects-logic -o "$ash_proof_dir/$ash_module.olean" "../effects-logic/$ash_module.lean"
done
lean -DwarningAsError=true -R ../effects-logic -o "$ash_proof_dir/GenericActions.olean" ../effects-logic/GenericActions.lean
for ash_module in GenericEffectTrace GenericLogIntegrity; do
    LEAN_PATH="$ash_proof_dir" lean -DwarningAsError=true -R ../effects-logic -o "$ash_proof_dir/$ash_module.olean" "../effects-logic/$ash_module.lean"
done
for ash_module in GenericLedgerReachability GenericDemandControl; do
    LEAN_PATH="$ash_proof_dir" lean -DwarningAsError=true -R ../effects-logic -o "$ash_proof_dir/$ash_module.olean" "../effects-logic/$ash_module.lean"
done
for ash_module in GenericMachineLedger GenericProductLedger GenericProvenanceLog; do
    LEAN_PATH="$ash_proof_dir" lean -DwarningAsError=true -R ../effects-logic "../effects-logic/$ash_module.lean"
done
lean -DwarningAsError=true -R ../effects-logic -o "$ash_proof_dir/GenericMode.olean" ../effects-logic/GenericMode.lean
LEAN_PATH="$ash_proof_dir" lean -DwarningAsError=true -R ../effects-logic -o "$ash_proof_dir/GenericRegularPolicy.olean" ../effects-logic/GenericRegularPolicy.lean
lean -DwarningAsError=true -R ../effects-logic -o "$ash_proof_dir/GenericTransfer.olean" ../effects-logic/GenericTransfer.lean
LEAN_PATH="$ash_proof_dir" lean -DwarningAsError=true -R ../effects-logic ../effects-logic/GenericAuthorityBridge.lean
LEAN_PATH="$ash_proof_dir" lean -DwarningAsError=true -R ../effects-logic -o "$ash_proof_dir/GenericGuardedProduct.olean" ../effects-logic/GenericGuardedProduct.lean
LEAN_PATH="$ash_proof_dir" lean -DwarningAsError=true -R ../effects-logic -o "$ash_proof_dir/GenericProductCompletion.olean" ../effects-logic/GenericProductCompletion.lean
LEAN_PATH="$ash_proof_dir" lean -DwarningAsError=true -R ../effects-logic ../effects-logic/GenericCompletionCounterexample.lean
LEAN_PATH="$ash_proof_dir" lean -DwarningAsError=true -R ../effects-logic -o "$ash_proof_dir/GenericCompletionInvariant.olean" ../effects-logic/GenericCompletionInvariant.lean
LEAN_PATH="$ash_proof_dir" lean -DwarningAsError=true -R ../effects-logic -o "$ash_proof_dir/GenericCompletionClause.olean" ../effects-logic/GenericCompletionClause.lean
LEAN_PATH="$ash_proof_dir" lean -DwarningAsError=true -R ../effects-logic -o "$ash_proof_dir/GenericRawCompletion.olean" ../effects-logic/GenericRawCompletion.lean
LEAN_PATH="$ash_proof_dir" lean -DwarningAsError=true -R ../effects-logic ../effects-logic/GenericRawFinish.lean
LEAN_PATH="$ash_proof_dir" lean -DwarningAsError=true -R ../effects-logic ../effects-logic/GenericRegularCompletion.lean
lean -DwarningAsError=true -R ../effects-logic -o "$ash_proof_dir/GenericCleanupMicrosteps.olean" ../effects-logic/GenericCleanupMicrosteps.lean
LEAN_PATH="$ash_proof_dir" lean -DwarningAsError=true -R ../effects-logic -o "$ash_proof_dir/GenericCleanupCloseRefinement.olean" ../effects-logic/GenericCleanupCloseRefinement.lean
LEAN_PATH="$ash_proof_dir" lean -DwarningAsError=true -R ../effects-logic ../effects-logic/GenericCleanupProductExample.lean
```
