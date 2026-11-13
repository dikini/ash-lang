# A bounded calculus for generic continuation witnesses

Related: [DN-0064: Logical account of Ash effects](../DN-0064-logical-account-of-ash-effects.md),
[generic support composition](generic-support-composition.md),
[evidence construction](evidence-construction.md), and
[target and control rules](target-and-rules.md).

This is an exploratory reference calculus, not a proposed Ash syntax, a
compiler implementation, or a proof of full Ash. It fixes a bounded semantics
and constructs link certificates for two generic dependent components. Its
proof obligations and the scope of its executable and checked evidence are
stated below.

The follow-on [clause-boundary and capture-transfer contracts](boundary-transfer-contracts.md)
make the ownership move, promised clause exit and progress obligations more
precise. They do not discharge the component or full preservation proofs.

## 1. Boundary and observations

The subject is a sequential, finite, normal-success fragment. It has strict
values and `let`, operation requests, deep handlers, clause-local resume and
close, an external trace operation, and generic finite support descriptors.
A request or resume operand is a value or a variable looked up without effects
in this fragment. Effectful
operand evaluation, nested requests during an active clause or replay,
recursive captures, cleanup suspension, failures and concurrent branches are
excluded. A close action is modeled as a successful finite atomic component
operation. These are restrictions on the runs being modeled, not properties
proved from an effect row or totality. In particular, the full Ash semantics
allows outward requests in running cleanup and while evaluating a resume
operand.

An exact effect instance `I` contains its static effect identity and complete
instantiated arguments. The signature provides one operation `op : P -> Q`
for each instance in this bounded model. A handler has answer type `A`, a
clause for `op`, saved lexical values and instantiation, and an authenticated
admission certificate `hcert`. Distinct dynamic handler activations remain
distinct even when their source identity and effect instance match. A handler
body normally returns its `A` unchanged; clauses run outside the selected
boundary. This is a one-operation restriction for the model, not an Ash rule.

A configuration is `<e, env, K, W>`. `K` is an ordered continuation, nearest
frame first; `W` tracks live owner identities, authority, captured capability
ledgers and explicitly modeled component state. A handler frame is
`H(h, I, clause, env_h, hcert)` and a clause owner is `C(k, state)`. A captured
segment includes its selected handler frame. Source expression syntax is
schematic; neither `k` nor a context certificate is asserted to be a source
value in Ash.

The following metasyntax uses pure atomic operands for requests and resumptions.
`clause` is a finite expression using the capability owned by its nearest
clause frame. `label` is an external trace label, and `x`, `I`, `op` and `d`
are resolved identities or binders; `d` identifies a static handler
definition, while `h` below denotes one of its fresh activations:

```ebnf
expression ::= value | x | "let" x "=" expression "in" expression
             | "emit" label | "perform" I "." op atom
             | "handle" expression "with" d | "resume" atom | "close"
             | "if" atom "then" expression "else" expression
             | "add" atom atom ;
atom ::= value | x ;
```

Values are `Unit`, `Bool` or `Int` in the concrete examples; component states
and handler records are metalevel inputs. Terms and clause bodies are finite,
with no recursion. A typing environment may still hold abstract value types;
this does not add polymorphic source syntax to the calculus.

Instrumented transitions emit `select(h,k,I)`, `enter(k,q)`, `return(k,a)`,
`close(k)`, component-action events and `result(v)`, in execution order. A
source-facing observation projects away internal selection, activation,
certificate and owner identifiers, while retaining the chosen external effect
and cleanup action labels and the final answer. A component event's dynamic
owner identity is instrumented only; an explicitly emitted action label may
remain observable. In the experiment, `A` and `B` on close events are such
action labels, not exposed dynamic owner identities. A comparison may rename fresh dynamic
identities consistently; it must preserve exact static effect identity and the
order and meaning of visible actions. This observation is a comparison model,
not a claim that Ash exposes the instrumented events; an Ash relation remains a
separate obligation.

The correspondence target is a forward relation preserving typed results and
these chosen traces, up to silent steps and the permitted identity renaming.
It does not assert contextual equivalence, full abstraction, equality of two
replay policies or rollback of prior effects. A closed successful run is
assumed to have the needed external interpretations and sufficient resources.

## 2. Typed context and use interfaces

For closed finite effect rows write `epsilon` as a set of exact instances. This
is a bounded abstraction of Ash's partial row union and lacks constraints;
open rows and specialization require later rules. The existing source/Core
judgment is not replaced by this notation.

`J; O |- K : Q => A ! eta` means that the captured segment accepts a `Q`,
returns an `A`, and respects output requirement `eta` and owner interface `O`.
A request operation supplies `P` and expects `Q`; a handler clause and a
returned resumption use the handler answer `A`. Closing the capture yields
`Unit` and can have its own effect requirement `zeta`; `zeta` must be admitted
by the enclosing clause. The frame path preserves order and the selected
handler's *original* admission certificate. The residual context need not
still contain the handled effect, so it is not re-admitted as a freshly typed
source handler.

A clause has a control-demand overapproximation `U` and a permitted use policy
`P`. For the normal-success fragment use events `R` (one replay has returned),
`D` (close has completed), and `F` (clause returns). Derivative `P / a`
contains the suffixes allowed after `a`. The rule must check all possible
clause paths `U subset-of P`; a nonempty immediate derivative alone does not
prove the rest of the clause is admissible. The current bounded comparison
includes `P_once = { R F, D F }` with a move/close interpretation. A candidate
reusable interpretation has `P_many = { R^n D F | n >= 0 }`; exactly two uses
has `P_2 = { R R D F }`. `D` is explicit in this calculus. The candidate
reusable policy does not change current Ash semantics, and `P_2` is a bounded
use policy rather than unrestricted logical contraction.

The use language and operational mode must also agree. In the explicit-close
retained-template mode used for `P_many`, finishing requires the template to
be closed after its final entry. The trace `R F` in `P_once` instead requires
an interpretation that consumes or otherwise validly discharges the capture
on replay. Merely showing `U subset-of P_once` does not permit choosing the
retained-template operation and then forgetting its live template. Conversely,
the move interpretation cannot realize a demanded second replay. A different
policy may admit implicit discharge, but only with its own semantics and
witness contract.

The ledger for a capture is unique within `W`; all evidence references to
that capability refer to that same ledger. A use reserves its permission before
entering a branch and updates the residual on successful return. This bounded
model allows no re-entry while a branch is running. A model that permits
interleaving must define the intermediate state and reservation separately.
For this finite fragment, policies and demand approximations are represented
by finite automata over `R,D,F`; derivatives and language inclusion are
decidable for that representation. A sound demand producer must still show
that its automaton covers the actual clause paths, including the policy state
after a returned replay. Decidability for this representation is not a result
about all Ash clauses.

The following typing rules fix the bounded effect interface. `J(I.op)=P -> Q`
uses an exact instance, and `External(label)` is the requirement of the
bounded external trace operation. `delta` denotes clause capability
assumptions. These are candidate judgments for this calculus, not Ash source
rules.

```sequent
T-Perform :=
  J(I.op) = P -> Q
  Gamma |- a : P
  ===>
  J; Gamma; delta |- perform I.op a : Q ! {I} with outgoing delta

T-Emit :=
  ===>
  J; Gamma; delta |- emit label : Unit ! {External(label)} with outgoing delta

T-Add :=
  Gamma |- a_1 : Int
  Gamma |- a_2 : Int
  ===>
  J; Gamma; delta |- add a_1 a_2 : Int ! {} with outgoing delta

T-If :=
  Gamma |- a : Bool
  J; Gamma; delta |- e_true : A ! epsilon_true with outgoing delta_out
  J; Gamma; delta |- e_false : A ! epsilon_false with outgoing delta_out
  ===>
  J; Gamma; delta |- if a then e_true else e_false : A ! (epsilon_true union epsilon_false) with outgoing delta_out

T-Let :=
  J; Gamma; delta_0 |- e_1 : P ! epsilon_1 with outgoing delta_1
  J; Gamma, x:P; delta_1 |- e_2 : Q ! epsilon_2 with outgoing delta_2
  ===>
  J; Gamma; delta_0 |- let x = e_1 in e_2 : Q ! (epsilon_1 union epsilon_2) with outgoing delta_2

T-Handle :=
  J(I.op) = P -> Q
  d is the declared handler for I with clause and lexical environment Gamma
  J; Gamma; delta |- body : A ! epsilon_body with outgoing delta
  I is in epsilon_body
  epsilon_body without I is a subset of eta
  J; Gamma, payload:P; cap(Q,A,eta,P_use) |- clause : A ! eta with admissible completion
  clause demand U is a subset of P_use
  U covers all normal clause use traces and completes with F
  hcert records these checked premises and the abstract support requirement
  ===>
  J; Gamma; delta |- handle body with d : A ! eta with outgoing delta, producing hcert

T-Replay :=
  Gamma |- a : Q
  cap(Q,A,eta,P_use) and its support requirement admit replay with its residual
  ===>
  J; Gamma; cap(Q,A,eta,P_use) |- resume a : A ! eta with outgoing cap(Q,A,eta,P_use / R)

T-Close :=
  cap(Q,A,eta,P_use) and its support requirement admit close with effect bound zeta
  zeta is a subset of eta
  ===>
  J; Gamma; cap(Q,A,eta,P_use) |- close : Unit ! zeta with outgoing closed_cap(P_use / D)
```

In `T-Handle`, the clause is checked in the handler's lexical environment,
extended with its payload; its `cap` does not escape as a value. Closed-row
weakening is permitted when the inferred set is a subset of the expected set.
`T-Let` passes capability and residual state left to right; alternatives, if
added, must check each reachable path against the policy. `T-Replay` and
`T-Close` are rule schemas: producing their support premises and proving that
they match the transitions are the work below. Omitting those premises would
not establish safe multi-shot use. While a handler definition is checked, its
support premise can be an abstract requirement; it is not assumed that the
future capture has already been selected. `Select` later links that
requirement to its actual capture. The outgoing capability judgment records
the policy-specific owner phase: after a one-use move it is consumed even
though its residual language still admits the clause's `F`; after a reusable
entry it retains the template and its residual support. The calculus rules
admit only handler bodies that leave any enclosing capability state `delta`
unchanged; nested capture of such a capability is outside this fragment.
For readability `cap(Q,A,eta,P_use)` abbreviates a record that also retains
the current demand automaton, support certificate and owner phase. `T-Replay`
updates that demand to `U / R` and `T-Close` to `U / D`, with the residual
evidence supplied by the corresponding operational contract. The finite
typing rules require `U subset-of P_use` at each remaining clause state.
The `T-If` rule conservatively requires both alternatives to have the same
outgoing capability state. A richer path-sensitive rule could retain separate
states; this bounded rule does not claim to accept all safe programs. Integers
are mathematical in the model; it does not model Ash allocation effects.

The saved frames use a separate context judgment
`J; O |- K : (P ! r) => (Q ! s); O'`, where `O` and `O'` are owner
interfaces at the frame input and output. The `F` judgment below is for one
frame; `O` includes relevant capability phases. `hcert` retains the original
handler typing and `body_bound` even if the current residual computation no
longer requests `I`. `owner_contract` includes the normal close operation,
its effects, and evidence that the returned value will not retain an invalid
dependency on `o`.

```sequent
C-Hole :=
  ===>
  J; O |- [] : (P ! r) => (P ! r); O

C-Push :=
  J; O_0 |- F : (P ! r) => (Q ! s); O_1
  J; O_1 |- K : (Q ! s) => (A ! eta); O_2
  ===>
  J; O_0 |- F :: K : (P ! r) => (A ! eta); O_2

C-Let :=
  saved env has typing Gamma_saved
  J; Gamma_saved, x:P; delta_0 |- e : Q ! epsilon with outgoing delta_1
  O_0 and O_1 agree with delta_0 and delta_1 and the saved dependencies
  ===>
  J; O_0 |- LET(x,e,env) : (P ! r) => (Q ! (r union epsilon)); O_1

C-Handler :=
  hcert authenticates H's original body bound, answer A and output eta
  r is a subset of hcert.body_bound
  r without I is a subset of eta
  ===>
  J; O |- H(h,I,clause,env,hcert) : (A ! r) => (A ! eta); O

C-Owner :=
  owner_contract(o, O_0, O_1, A, zeta) holds
  ===>
  J; O_0 |- OWNER(o) : (A ! r) => (A ! (r union zeta)); O_1
```

These frame contracts compose the remaining strict work and normal owner
completion; they do not themselves justify `close` of an abandoned segment.
`C-Handler` uses the retained admission certificate rather than requiring `I`
to occur in `r`. The frame rules are schemas subject to the owner and
dependency contracts stated in their premises, not a proof that every runtime
frame has such a derivation.

## 3. Core control transitions

The following structural rules evaluate `let` left to right, install a fresh
handler activation, and expose only explicit external labels. `h` in
`Handle-Enter` is fresh; its static definition and `hcert` are already checked
in the lexical environment. `Done` is an outside result state. Other rules
below use the same configuration shape.

```sequent
Variable :=
  env(x) = v
  ===>
  <x, env, K, W> -> <v, env, K, W>

Let-Enter :=
  ===>
  <let x = e_1 in e_2, env, K, W> ->
    <e_1, env, LET(x, e_2, env) :: K, W>

Let-Return :=
  ===>
  <v, env_value, LET(x, e, env_saved) :: K, W> ->
    <e, env_saved[x := v], K, W>

Handle-Enter :=
  h is fresh
  definition(d) = I, clause, hcert
  H = H(h, I, clause, env, hcert)
  ===>
  <handle body with d, env, K, W> -> <body, env, H :: K, W>

Handle-Return :=
  ===>
  <v, env, H :: K, W> -> <v, env, K, W>

Owner-Return :=
  OWNER(o) is a live owner frame
  close_one(o, actual_closing_context(K), W) = W_1, trace
  effects(trace) are admitted by the component's certified effect bound
  v has no untransferred dependency on the closing owner
  ===>
  <v, env, OWNER(o) :: K, W> -[trace]-> <v, env, K, W_1>

Emit :=
  ===>
  <emit label, env, K, W> -[external(label)]-> <(), env, K, W>

If-True :=
  eval_atom(env, a) = true
  ===>
  <if a then e_1 else e_2, env, K, W> -> <e_1, env, K, W>

If-False :=
  eval_atom(env, a) = false
  ===>
  <if a then e_1 else e_2, env, K, W> -> <e_2, env, K, W>

Add :=
  eval_atom(env, a_1) = n_1
  eval_atom(env, a_2) = n_2
  ===>
  <add a_1 a_2, env, K, W> -> <n_1 + n_2, env, K, W>

Result :=
  all capture ledgers and internally owned obligations in W are completed
  ===>
  <v, env, [], W> -[result(v)]-> Done(v, W)
```

`LET` carries the original environment, so evaluation of the initializer does
not replace the environment used by the body. The explicit `emit` is the
bounded external interpreter; it is not a new Ash operation or an assertion
that effects are generally observable as log entries.
External shared owners are not owned by the completed computation and need
not be closed for `Result`. They must satisfy every outstanding lifetime and
result-dependency obligation.
`OWNER` is an internal frame supplied by the already checked support
descriptor; this fragment does not model source owner acquisition. It closes
normally at its position, under the actual remaining stack. Its finite close
operation may emit a trace but must finish successfully in this fragment. It
cannot discharge an obligation merely because a non-owning reference exists.
Its context typing contract maps `A ! epsilon` to `A ! (epsilon union zeta)`
and transforms the owner interface by discharging this owner, provided the
result has no dependency that would become invalid and the close action's
requirements are interpreted at that position. This contract must be proved
for the actual component; the frame name does not establish it.

The rules below fix the operation/handler boundary. In `Select`, `prefix`
contains no accepting handler for exact `I`; `inner` means concatenation in
original control order. `fresh(k)` means that the new capability identity is
absent from existing ledgers, owner-authority records, live frames and evidence
references reachable in the configuration, not merely absent from the ledger
map. It is not an effect identity. The handler's saved environment and
admission certificate move with the handler; pattern binding is abbreviated
to `bind`.

```sequent
Select :=
  K = prefix ++ [H(h, I, clause, env_h, hcert)] ++ outer
  no handler in prefix accepts I
  k is fresh in the whole configuration
  eval_atom(env, a) = payload
  captured = prefix ++ [H(h, I, clause, env_h, hcert)]
  env_clause = bind(env_h, payload)
  hcert supplies the rule witness, P and sound demand certificate U
  U is a subset of P
  link(k, captured, outer, env_clause, hcert, P, U, W) = S_pre
  capture_transfer(captured, env_clause, k, S_pre, W) = W_cap, S_cap
  ===>
  <perform I.op a, env, K, W> -[select(h,k,I)]->
    <clause, env_clause, C(k, live(captured)) :: outer,
      W_cap + ledger(k, ready(P, U, S_cap))>
```

The selected handler and every crossed frame move out of the clause's active
control. A same-instance request made directly by that clause can reach an
outer matching boundary, not the removed selected one. Such a nested request is
excluded from the first preservation fragment, but the selection convention is
fixed for a later extension. The `link` premise is checked against this exact
captured segment, selected handler, outside context and instantiated clause
environment, using the finite construction below. The latter includes the
bound payload; abstract values require complete dependency descriptions
rather than an assumption that all values are resource-free.
The demand certificate is bound to this instantiated clause and its possible
normal continuations. A run is in scope only when its selected capture has
such a certificate. Establishing this premise for every accepted Ash program
is a producer/coverage theorem, not a consequence of this rule.
`capture_transfer` moves the captured frames' owned obligations to the new
clause capability without copying them; it leaves outside owners and their
authority in place and preserves valid non-owning references. It preserves
the capture-ledger map, so the fresh `k` still has no ledger entry; ownership
records may refer to that fresh identity before the rule adds its entry. It
transports the pre-transfer certificate `S_pre` to `S_cap` under the changed
authority, rather than assuming authority-indexed evidence stays literally
unchanged. It is an atomic, pure operation in the bounded model. Its soundness
must follow from the descriptor and ownership contracts; writing down the
transition does not prove that arbitrary captured control satisfies them.
The future `clause_prefix` may differ from `outer`: a clause can install
additional frames before replay or close. The certificate must either cover
every clause context permitted by its demand or retain a contextual obligation
that is checked at the actual action. The branch and close validity premises
below use those actual stacks; selecting `outer` at capture alone does not
prove them.

The next rules describe only successful sequential replay and close, under an
authenticated, linked support certificate `S` and policy-specific operations.
`realize_M` either moves the capture for a one-use policy or creates a related
branch while preserving the template when its contract permits further use.
`ret(k)` marks where the branch answer returns to the clause. The selected
handler and crossed frames are reinstalled in their original order.

```sequent
Replay-Enter :=
  split_clause(K, k) = clause_prefix, C(k, live(captured)), outer
  ledger(k) = ready(P, U, S)
  U subset-of P
  demand certificate U covers the current residual clause
  exists tail such that R :: tail is in U
  eval_atom(env, a) = q
  realize_M(captured, S, W) = branch, S_pending, W_1
  branch realizes the certified rho, frame order and branch owner schedule
  branch preserves the selected handler's static identity and hcert
  replay_interpreters_valid(S_pending, branch, clause_prefix, outer, W_1)
  ===>
  <resume a, env, K, W> -[enter(k,q)]->
    <q, env, branch ++ [ret(k)] ++ clause_prefix ++ C(k, busy) :: outer,
      W_1 with ledger(k) = running(P, U, S_pending)>

Replay-Return :=
  ledger(k) = running(P, U, S_pending)
  clause_control = clause_prefix ++ C(k, busy) :: outer
  settle_M(S_pending, W) = owner_status, S_residual, W_1
  P' = P / R
  U' = U / R
  ===>
  <answer, env, ret(k) :: clause_control, W> -[return(k,answer)]->
    <answer, env, clause_prefix ++ C(k, owner_status) :: outer,
      W_1 with ledger(k) = ready(P', U', S_residual)>

Close-Capture :=
  split_clause(K, k) = clause_prefix, C(k, live(captured)), outer
  ledger(k) = ready(P, U, S)
  U subset-of P
  demand certificate U covers the current residual clause
  exists tail such that D :: tail is in U
  close_interpreters_valid(S, actual_closing_context(K), W)
  close_M(captured, S, actual_closing_context(K), W) = S_closed, W_1, trace
  close_M traverses the captured owned frames in certified structural order
  effects(trace) are admitted by the certified zeta and zeta is a subset of eta
  P' = P / D
  U' = U / D
  ===>
  <close, env, K, W> -[trace ++ close(k)]->
    <(), env, clause_prefix ++ C(k, closed) :: outer,
      W_1 with ledger(k) = ready(P', U', S_closed)>

Clause-Return :=
  ledger(k) = ready(P, U, S_final)
  [F] is in P
  [F] is in U
  owner_status is consumed or closed
  S_final has no outstanding obligations owned by k
  ===>
  <answer, env, C(k, owner_status) :: outer, W> ->
    <answer, env, outer, W with ledger(k) = finished>
```

These rules abbreviate successful finite realization, branch settlement and
owned close. Their contracts define whether a template remains, moves or is
consumed. In particular `owner_status` is `consumed` after a one-use move and
`live(captured')` when a reusable template remains. No branch or close effects
are erased: `realize_M` and `settle_M` must be pure in this bounded calculus.
Effectful preparation or settlement requires additional labeled transitions
and effect bounds. Normal branch owner actions
run through `Owner-Return` before `ret(k)` is reached; `settle_M` checks their
accounting and produces the residual support. The close rule's `trace` lists
template close actions in order. For each action, `close_M` combines the actual
outside/clause control with the still-enclosing owned component contexts at
that position; the surrounding clause control is `clause_prefix ++
C(k, closed) :: outer`, without the captured source-handler frames. It does
not restore those frames. A later model
must give intermediate states and account for failures and effectful
preparation. `Replay-Return` is reached only after the
reinstated branch returns; it does not itself run abandoned suffixes. The
clause may return only when `F` is permitted and the policy-specific obligations
have been discharged. `P / R` or `P / D` must be the nonempty residual
established by the clause-demand derivation. A pure atomic operand is assumed;
this calculus does not reproduce Ash's effectful `E-Resume-Operand`
intermediate step.
The `realize_M` contract must establish the stated relation for the
*actual returned branch*, not just for a predicted list of frames. It also
preserves dynamic activation relationships required by the selected policy.
Whether a particular runtime construction meets that contract remains a proof
obligation.

## 4. Concrete open support and certificate construction

A finite capture descriptor is an ordered list of frame fragments. Each
fragment supplies finite ports, actual-referent identities, owned obligations,
reference/access edges, and dependencies on handlers or owner lifetimes.
Multiple ports may refer to the same actual subject. Fragment extraction emits
unresolved ports; linking resolves them without assuming unknown equalities or
disequalities. This calculus takes the finite descriptor as part of the model
input. Proving extraction from an arbitrary Ash capture is separate work.

For this bounded machine, define extraction over the explicit model frames:

| Frame | Fragment emitted |
| --- | --- |
| `LET(x,e,env)` | An ordered frame node and a port for each saved environment atom; retain the remaining expression and its authenticated type/effect contract. |
| `H(h,I,clause,env,hcert)` | An ordered handler node with exact `I`, dynamic activation `h`, saved clause/environment ports and the original `hcert`. |
| `OWNER(o)` | An ordered owner node with its authenticated component contract, current phase, access ports and declared dependency edges. |

The concrete model's ordinary values are atoms. An abstract component or
opaque atom enters the machine only with a finite authenticated descriptor of
its relevant ports; treating that descriptor as complete is an explicit model
assumption. It is not a result about arbitrary Ash closure environments.
`C` and `ret` frames cannot occur inside the selected segment in this fragment
because nested capture and re-entry are excluded. Unrecognized frames or
inconsistent duplicate owner records reject rather than becoming empty
fragments.

Let `fragment(F,W)` perform the row above, producing a finite fragment or
rejecting. Define `extract([],W)=empty` and
`extract(F :: K,W)=merge(fragment(F,W),extract(K,W))`. `merge` prepends the
frame occurrence, joins authenticated equal subject identities without
duplicating their owner obligation, retains all reference occurrences and
edges, and leaves missing endpoints as open ports. Inconsistent concrete
identity or owner-phase facts reject. For finite input frames and finite
component descriptors, this procedure terminates by induction on frame-list
length and finite merging; it does not decide the truth of arbitrary component
contracts. The Python experiment below takes a manually supplied descriptor
and does not implement this extraction function.

Each authenticated component contract supplies its subject and authority,
permitted realization/close operations, preconditions and guarantees, external
requirements, and a rely condition under which its guarantees remain valid.
For the finite successful fragment, the certificates below use a small trusted
vocabulary: a fresh independent owner, an external shared owner, or a pure
frame. Their operational laws are assumptions of the model. They are not
proved merely by an interface name or a method type. A different resource may
need a joint witness and a different contract.

The finite linking construction takes the capture descriptor, complete
dependency descriptions for the instantiated clause environment and relevant
outside roots, a policy-specific proposed realization and local contracts,
and checks the following decidable *data* conditions:

1. Normalize the explicit equalities on ports; reject a required disequality
   in the same class. Distinct port names alone do not imply distinct owners.
2. For each identity class, check that all reference occurrences have the
   same required branch realization. Check any policy-required separation and
   freshness, and identify outside-shared subjects with their outside identity.
3. Account once for every owned obligation, retain non-owning references as
   accesses, and check that the actual phase and authority match the contracts.
4. Check each dependency against the proposed preparation and completion
   schedule. The branch completion schedule must equal the actual `OWNER`
   frame traversal after realization; the template close schedule must equal
   the owned-frame traversal of the capture used by `close_M`. A merely
   convenient topological ordering is not sufficient. This bounded
   constructor accepts an explicit finite acyclic ordering, with every
   dependency available at its use and close point.
   It rejects an unsupported cycle; a joint cyclic protocol is not ruled out
   by the generic witness design.
5. Check the *separate* branch and close interpreter contexts and exact
   required activation for every action. A handler restored for replay is not
   automatically present during template close.
6. Check that the contracts' declared reads/writes and outside rely conditions
   are compatible with the chosen sequential schedule. This finite vocabulary
   only admits noninterference or an explicitly modeled shared protocol; it
   does not infer arbitrary semantic laws from the descriptors.
7. Check `U subset-of P`, verify eligibility for one ledger at the actual
   fresh `k`, and bind the local evidence, realization, schedule and
   assumptions to that subject. `Select` installs the ledger after transfer.
   Check that the rule witness's operational mode can realize the admitted
   traces and discharge the obligations at `F`; demand inclusion alone is
   insufficient. The completion contract must also supply the owner interface
   required by the outside context, including valid result dependencies.

A successful `link` returns the resulting descriptor, coherent realization,
local witnesses, interpreter facts, schedule, remaining policy and explicit
assumptions. The data checks are finite for the given finite descriptor and
policy representation; this does not establish a terminating or complete
producer for arbitrary Ash, higher-order code or semantic contracts. The
initial creation of a unique ledger is authenticated by the machine; a second
certificate for `k` must reference that ledger rather than issue a new budget.
For example, `OWNER(A) :: OWNER(B) :: H` would traverse `A` before `B`.
If `B` needs `A` to remain live, proposing `[B,A]` satisfies the dependency
order but does not match that stack, so the link rejects it. The valid example
below has `B` structurally inside `A`, producing `[B,A]` in both views.

The construction is expressed by the following judgment. `rho` is the
policy's proposed realization, `Sigma` is its authenticated set of local
contracts, `A_ext` is the collection of outside assumptions, and `L` is the
checked preparation/close schedule. `U` and `P` use the finite-automaton
representation fixed above. The checks are the seven numbered conditions;
the conclusion does not erase their assumptions or prove the local contracts.

```sequent
Link-Finite :=
  extract(K, W) = chi, open_ports
  describe_dependencies(env_clause, outer) = external_roots
  check_capture_clause_and_outside_dependencies(chi, external_roots, Sigma)
  authenticate(Sigma, chi, rule_id, M)
  normalize_and_resolve(open_ports, rho, A_ext) = port_classes
  check_identity_authority_phase(chi, port_classes, rho, Sigma)
  check_dependency_schedule_interference(chi, rho, L, Sigma, A_ext)
  check_schedule_matches_realized_owner_frames(K, rho, L)
  check_interpreter_obligations(chi, rho, L, outer, Sigma, A_ext)
  hcert authenticates the selected handler and instantiated clause_control
  demand_certificate(clause_control) = U
  U covers the normal use traces of clause_control
  automaton_inclusion(U, P)
  witness_mode_realizes(P, M, Sigma) including completion obligations
  completion_contract(Sigma, rho, outer) supplies outer's owner interface
  fresh_in_entire_selection_configuration(k)
  ===>
  J; W |- link(k, K, outer, env_clause, hcert, P, U) : Support(chi, rho, L, Sigma, A_ext)
```

An open interpreter obligation may be retained in `A_ext` if later clause
control determines its actual interpreter; the action rule must discharge it
at that position. The finite checks have access only to the descriptor and the
authenticated contracts they are given. They do not establish that an opaque
closure has no omitted ports or that a claimed external-resource law holds.

## 5. One derivation, two owner policies

Use two *abstract* components. Provider `A` supplies an access port; dependent
`B` owns a close action that refers to `A`. A pending frame has port `p` and
`B` has a saved port `q`; both name the same actual provider `a`. The dependency
is `close(B)` requires `A` live, so `B` must close before an owned `A`. The
primitive `B` witness guarantees fresh branch obligations and that its saved
reference follows the chosen realization. It is an assumed contract, not an
inference from the name `B`.

- **Independent:** both `A` and `B` are captured owners. A `fresh` witness for
  `A` and the `B` witness realize branch `j >= 1` as fresh `a_j` and `b_j`.
  Link unifies `p` and `q`, then maps both to `a_j`. Prepare `A_j` before
  `B_j` when `B_j` needs its identity; close `B_j` before `A_j`. The template
  retains `a_0,b_0` and closes `b_0` before `a_0`. The names are dynamic
  activations, distinct from static type/effect identities.
- **Shared outside:** `A` is an outside owner; `B` is captured. The `A`
  witness supplies non-owning shared access, lifetime and interference
  assumptions, while the `B` witness creates each branch obligation. Link
  maps both `p` and `q` to the same outside `a`; it closes each `B` and the
  template's `B` without closing `a`. This policy shares any visible state
  unless an additional contract specifies otherwise.

Both derivations use the same extraction and `link` construction; only the
component witnesses and relation change. In either policy, a candidate that
maps `p` and `q` to different identities fails check 2 before execution.
Missing close interpreter fails check 5 even if replay has an interpreter; a
third `R` under `P_2` fails the policy check. Local witness validity alone
cannot repair an incompatible mapping or prove a shared outside rely condition.
These are reference derivations for the defined model, not proof that an Ash
resource implements either witness.

More explicitly, write `pi` for the equivalence class containing `p` and `q`,
and let `w_A`, `w_B` be authenticated contracts with the dependency above.
For the independent case, the link premises receive
`rho_j(pi)=a_j`, `L_prepare=[A_j,B_j]`, and `L_close=[B_j,A_j]`, together
with fresh `a_j,b_j` and a retained template-close schedule `[B_0,A_0]`.
For the shared case, they receive `rho_j(pi)=a`, a live outside `a`,
`L_prepare=[check-live(A),B_j]`, and `L_close=[B_j]`. In both cases the
normalizer produces the same single class `pi`; `w_B` uses `rho_j(pi)` for
its saved port. A link derivation additionally needs the respective interpreter,
interference and effect-row premises. It does not follow from these schedules
alone.

| Finite check | Independent instance | Shared instance |
| --- | --- | --- |
| Port normalization | `p=q=a_0`, one class `pi` | `p=q=a`, one class `pi` |
| Branch port targets | `p,q -> a_j` | `p,q -> a` |
| Owned branch obligations | fresh `A_j` and `B_j` | fresh `B_j`; `A` is outside access |
| Actual branch owner traversal | `B_j, A_j` | `B_j` |
| Actual template owner traversal | `B_0, A_0` | `B_0` |
| Dependency | close `B` while its corresponding `A` is live | close `B` while outside `A` is live |
| Clause demand and policy | `U_2=P_2={R R D F}` | same |

The identity, phase and freshness entries are checked against the actual
finite world and proposed branch, not inferred from the component names. The
outside lifetime and interference premise is part of the shared contract;
the table cannot prove it merely by inspecting a port.

The following two rule instances expose those remaining premises. `I_ok`
states that the action's required interpreter is selected at its actual
branch and close positions; `R_ok` is the respective interference and
lifetime contract. `typed_hcert` contains the original handler, the clause
and its sound exact-two demand. `fresh_j` supplies fresh branch identities,
and `live(a)` is the outside provider assumption. `roots_ok` describes and
checks the clause and outside roots, including any references to the provider.
For each case `K` is the
actual selected segment, with `OWNER(B) :: OWNER(A)` in the independent case
and `OWNER(B)` plus open provider port `a` in the shared case.

```sequent
Derive-Independent :=
  extract(K_ind, W_ind) = chi_ind, ports(p,q)
  p and q authenticate as references to the same a_0
  w_A:FreshOwner(a_0) and w_B:DependentOwner(b_0,a_0)
  fresh_j and I_ok_ind and R_ok_ind and typed_hcert and roots_ok
  rho_ind, L_ind satisfy all Link-Finite checks for chi_ind
  ===>
  J; W_ind |- link(k,K_ind,outer,env_clause,hcert,P_2,U_2) : Support(chi_ind,rho_ind,L_ind,{w_A,w_B})

Derive-Shared :=
  extract(K_shared, W_shared) = chi_shared, ports(p,q)
  p and q authenticate as references to the same outside a
  w_A:SharedAccess(a) and w_B:DependentOwner(b_0,a)
  live(a) and I_ok_shared and R_ok_shared and typed_hcert and roots_ok
  rho_shared, L_shared satisfy all Link-Finite checks for chi_shared
  ===>
  J; W_shared |- link(k,K_shared,outer,env_clause,hcert,P_2,U_2) : Support(chi_shared,rho_shared,L_shared,{w_A,w_B})
```

Here `U_2=P_2={R R D F}` and the rule instances are applications of the same
`Link-Finite`, with the concrete schedules and realization above. The
finite equality, phase, port, schedule and demand checks can be evaluated
from the given descriptors. `I_ok`, `R_ok`, the fresh-owner semantics and
the dependent-owner semantics are separate contractual premises; neither
the finite check nor these derivations independently proves them. A split
target for `p,q`, or a close order that differs from the actual frame order,
cannot satisfy `Link-Finite` even if all local witnesses are valid.

With an exact-two demand and successful component operations, the symbolic
normal trace contains branch `B_1` then `A_1`, branch `B_2` then `A_2`, and
finally template `B_0` then `A_0` for independent owners. For the shared
policy it contains `B_1, B_2, B_0`; outside `A` remains live. These are the
instrumented completion orders, assuming the component close actions emit
those labels. Their effects must fit the appropriate branch and template
rows, and any preceding external branch events remain ordered before them.

## 6. Evidence experiment and retention

Question: can the bounded selection and certificate construction above be
exercised without relying on a resource-specific typing rule? A retained
experiment must check ordered nearest handler selection and deep restoration,
construct links for both dependent-component policies from the same validation
procedure, reject a split alias and an absent close interpreter before use,
track the residual `P_2` ledger including evidence aliases, and compare the
observable answer and ordered trace for two normal branches and close. A
deliberately shallow restoration or incoherent map must be discriminated by a
negative check. A finite executable model is evidence only for its cases; a
Lean result is claimed only for its exact proved definitions. Retain any
experimental file only if its named checks pass. No experiment here is product
code or establishes Ash-to-model simulation.

[generic_witness_calculus_experiment.py](generic_witness_calculus_experiment.py)
passes the stated positive and negative comparisons. It checks nearest exact
handler selection and restoration order, then uses the same finite link
function for independent and shared outside owners. Both runs produce the
expected example answer `3` and their respective ordered component traces;
split alias, missing or wrong interpreter, incorrect close order, wrong capture
and exhausted residual are rejected. A shallow certificate alias shares the
same ledger. The experiment treats the host-supplied answer as its example
result; it does not evaluate this note's expression language. It uses one
supplied singleton demand trace, not a demand producer or general automaton
inclusion. It derives the owner schedule from the supplied capture and checks
the branch interpreter against the stack outside each owner frame. Its
template close uses the supplied outside stack, and owner returns are
abstracted in one sequential helper; it is not a general evaluator of
`Owner-Return` or of changes to the closing context while an action runs.
Component laws and fresh
allocation are trusted, and Python objects are not an unforgeable authority
boundary. Therefore its result is a finite design check, not an execution of
the full displayed machine or a validation of all seven link conditions.

[GenericLink.lean](GenericLink.lean) proves `check_iff_coherent` for every
finite supplied list of ports over arbitrary decidable source and target
identities. It also proves `derivative_mono` and
`derivative_nonempty_of_demand` for arbitrary finite trace lists, extends
coverage to every finite event prefix with `residual_mono`, and checks the
exact-two derivatives and both consistent and split alias examples. These
are proofs of the two sublemmas below for their specific representations;
they are not proofs of arbitrary finite-automaton language inclusion, component
contracts, machine preservation or Ash extraction.

[GenericSchedule.lean](GenericSchedule.lean) proves `check_iff_valid` for
arbitrary finite supplied frame, schedule and dependency lists. Its validity
predicate requires the schedule to equal actual owner-frame traversal, contain
no duplicate owner, and place both endpoints of every strict dependency in
the required order. Checked examples reject a mismatch between proposed and
actual order, a dependency violation, a missing or duplicate owner, and a
cycle. This proves properties of the supplied lists, not that Ash extraction
supplied all owners or that their component contracts are valid. The cycle
rejection is a limit of this strict-order fragment, not a rejection of every
possible joint cyclic protocol.

`GenericLink.lean` also defines a policy-only transition relation with ready,
running, move-running, consumed, closed and done phases. It proves
`policy_step_preserves_coverage` and
`policy_path_preserves_coverage` from an incoming demand-inclusion invariant,
and constructs `exact_two_policy_path`, `one_shot_move_path` and
`one_shot_close_path`. The move case requires every demanded replay suffix to
be `[F]`. No transition has inclusion as a postcondition assumption: replay
return and close compute both derivatives. The file also proves
`done_has_no_policy_step` and that a consumed policy state can only finish.
This does not establish actual owner consumption or discharge, arbitrary
automata, progress or transitions of the complete calculus.

The policy-only relation deliberately permits a retained entry without checking
the realization mode. `one_shot_retained_path` and
`one_shot_retained_ready_stuck` show that choosing that entry for `P_once`
can reach a state demanding only `F` with no available transition. Demand
coverage is preserved in that stuck state. This is not a counterexample to the
candidate `Link-Finite`, whose mode premise is intended to exclude it; it is
evidence that coverage and the policy invariant alone do not establish
progress or the missing mode-link property.

The file also checks a finite supplied policy against the candidate mode
grammars: move permits `RF` or `DF`, while retained permits `R^n DF` for any
finite `n`. `check_mode_correct` proves the checker accepts exactly when
every supplied trace has the corresponding shape. It accepts the empty
policy vacuously, so it must be combined with a separate demand obligation.
For finite supplied languages, `move_compatibility_supplies_guard` uses mode
acceptance and demand inclusion to establish the suffix guard of the existing
move-entry rule; `move_compatible_policy_entry` constructs that policy step
when replay is demanded. The retained-mode lemmas show that replay preserves
the retained trace shape and that `RF` cannot be demanded. The permissive
retained-entry rule in this experiment is still unguarded, so its earlier
counterexample remains. These results do not establish the component's
realization contract or preservation and progress of the complete machine.

Reproduce these checks with:

```sh
python3 docs/design/effects-logic/generic_witness_calculus_experiment.py
cd docs/design/retained-control
lean -DwarningAsError=true ../effects-logic/GenericLink.lean
lean -DwarningAsError=true ../effects-logic/GenericSchedule.lean
```

## 7. Preservation obligations

For the bounded machine, a useful configuration invariant requires: typed
control and ordered handler frames; original handler admission retained in
each capture; one authoritative ledger per capability; support and realization
linked to the actual subject; valid component authority, phases, dependencies
and interpreter contexts; and policy demand contained in the remaining use
language. The transition proof must establish the invariant after each
successful `Select`, replay entry, replay return and close, including all
modeled component effects. The clause-demand and component-contract
assumptions must be preserved rather than merely reasserted.

Subject to those premises, a one-step preservation result would give finite
run preservation by induction. A correspondence with current Ash additionally
requires an extraction and simulation proof for its admitted states. Neither
the above rule shapes nor a passing finite experiment establishes either
result by itself. Failure, re-entry, unknown aliasing, generic substitutions,
open rows, separately checked callers and component-contract validity are
outside this first transition theorem and require explicit extensions.

### Established sublemmas

The residual part has a small general proof. Given `U subset-of P`, for every
event `a`, `U / a subset-of P / a`: take a suffix `t` in `U / a`; by
definition `a :: t` is in `U`, and hence in `P`, so `t` is in `P / a`.
If the actual next event is represented by `a :: t` in `U`, this also proves
that `P / a` is nonempty. This does not establish that `U` covers a particular
clause; that remains the demand producer's obligation. Nor does it imply
termination or safety of the component operation.

The earlier [Selection.lean](Selection.lean) proves soundness, completeness
and uniqueness of nearest selection for a supplied finite list and acceptance
predicate. [TypedCut.lean](TypedCut.lean) proves that a typed abstract frame
path can be split at a handler and reconstructed with its retained certificate
under its stated validity and weakening assumptions. These results support
parts of `Select` and restoration, but neither has yet been connected to the
new support graph or proved to describe every bounded Ash configuration.

For the finite independent-realization link check, if every pair of supplied
ports with equal source identity has equal target identity, no such pair can
be split between two branch targets. Conversely, if a finite check compares
every pair and each comparison passes exactly when equal sources have equal
targets, the check accepts exactly the coherent supplied lists. This property
does not validate omitted ports, required disequalities, owner authority or a
shared/reconstruction relation with different observational laws.

For the finite strict-order fragment, the schedule checker also establishes
that every declared dependency is ordered in the *actual supplied frame
traversal*. It first requires the proposed schedule to equal that traversal,
requires distinct owner identities, and then checks both endpoints and their
positions. This justifies that one part of `Link-Finite` for the supplied
descriptor; it does not justify arbitrary cyclic protocols or interpreter and
resource laws.

### Conditional selection case

The following argument identifies what a preservation proof for `Select`
must supply. It is conditional: the complete configuration judgment and the
new boundary and transfer lemmas have not been formalized.

Assume a well-typed preconfiguration satisfying the invariant above, with a
request and stack decomposed as in `Select`. Also assume:

1. Atom evaluation produces a payload of the operation's declared type.
   The saved handler environment is well typed, and binding the payload
   preserves its typing, authority and lifetime requirements after transfer.
2. The actual typed frame path can be cut at the selected handler. Its inner
   segment accepts a reply of type `Q` and delivers the handler body's
   `A`-typed answer within the retained `hcert` bound; the selected handler
   delivers `A ! eta` to the typed outside path. The operation-to-reply
   bridge and any row weakening needed to insert a pure reply are valid.
3. `link` authenticates this exact capture, handler, clause and outside
   context. Its demand certificate is sound and included in `P`; its
   completion contract supplies the owner interface required by the outside
   path. Open action-time obligations remain recorded.
4. `capture_transfer` moves each captured obligation once, preserves owner
   identities, phases and aliases, and leaves outside authority and the
   ledger map intact. It transports the linked certificate to the new
   authority, and preserves the validity of non-owning references and all
   dependencies needed by the clause environment and payload. It preserves
   the fragment's exclusion of nested live clauses.
5. A clause-boundary typing rule can consume the checked clause's `A ! eta`
   result and connect it to the outside path. Its premises bind the fresh
   capability to the ready ledger and support, require admissible clause
   completion, and guarantee the outside owner interface and valid result
   dependencies at clause return.

Given these premises, the frame cut identifies the exact captured
reply-to-answer context and the outside continuation. The retained `hcert`
types the selected clause in its saved environment; typed binding supplies
the payload. The transfer law reassigns the captured obligations without
invalidating the outside context. Freshness and preservation of the ledger map
allow the rule to introduce exactly one ready ledger for `k`. Finally, the
clause-boundary rule connects the typed clause and its linked capability to
the typed outside continuation, establishing the postconfiguration invariant
for this case. Selection emits no external action; the instrumented `select`
label records the boundary for the comparison defined above.

This argument does not prove that `link` can be constructed for every
well-typed request, that transfer satisfies its law, or that the required
clause-boundary rule is sound. `Selection.lean` and `TypedCut.lean` establish
the finite selection and abstract cut facts under their own assumptions;
they do not yet establish the environment, operation-to-reply, ownership or
configuration premises used here. In particular, the captured handler's
original admission certificate is retained; no fresh source-handler
admission is inferred from the residual computation.

### Ledger preservation, conditional on component framing

The calculus also admits the following paper argument for the bounded
fragment. Assume (1) the initial world has one map entry and at most one
  active clause-owner frame per `k`; (2) `fresh(k)` rejects existing identities
  in the whole configuration;
(3) the authenticated component operations do not create, copy or remove
clause frames or mutate the capture-ledger map; and (4) captured segments do
not contain a live nested clause, as required by the fragment boundary.
Then each displayed transition preserves uniqueness of the ledger and active
clause owner. `Select` introduces one fresh pair; replay changes that one
owner from live to busy and then to its policy-specific residual phase;
close changes it to closed; clause return removes it and marks the ledger
finished. Ordinary, owner and handler transitions leave the capability frames
and ledger untouched by assumption. Aliases to evidence can reference the
same ledger but cannot create another independently spendable entry under
these transition rules.

This is conditional preservation of a structural invariant, not a theorem
that component operations really satisfy the frame law or that the proposed
machine preserves all typing and support. In particular, admitting nested
clause captures, effectful preparation, re-entry or failure requires new cases
and potentially different ownership conditions.
