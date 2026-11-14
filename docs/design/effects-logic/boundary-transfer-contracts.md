# Clause-boundary and capture-transfer contracts

Related: [the bounded generic witness calculus](generic-witness-calculus.md),
[target and control rules](target-and-rules.md), and
[DN-0064: Logical account of Ash effects](../DN-0064-logical-account-of-ash-effects.md).

This note develops the missing contracts in the bounded calculus. The rules
are research assumptions and proof obligations, not current Ash rules. In
particular, current Ash's operation-operand dependency restrictions already
reject some crossings used below as diagnostic examples; see
[static semantics](../../../spec/static-semantics.md#scoped-cells-and-resource-dependencies).
This note does not claim that those examples are accepted Ash programs.

The bounded subject remains sequential, finite and normal-success. A clause
does not make a nested request, a replay does not re-enter its clause, and
preparation and settlement are pure. The source of an owner and the semantic
validity of a component witness are not derived here. The purpose is to
identify contracts that can be checked or proved separately, and to expose
where the first selection argument depends on them.

The follow-on [component contract composition](component-contract-composition.md)
examines authority transport, interference and finite action schedules.

## 1. Transfer and the captured subject

Let the actual selected stack have the segment `captured` followed by
`outer`. The descriptor `chi` enumerates the owners in `captured`, their
references and dependencies, and the appropriate outside roots. The
instantiated clause environment includes the operation payload and the
handler's saved values. A complete description must cover their dependencies,
including any hidden in abstract values and evidence. A finite descriptor is
not complete merely because its known entries are internally consistent.

For a first concrete model, associate every live owned identity `o` with one
authority locus `loc(o)`. Capture transfer changes the locus of exactly each
owner owned by `captured` to the fresh capability `k`; it leaves other loci,
owner identities, component state, lifecycle phases, dependency edges and
the ledger map unchanged. `k` is absent from the whole reachable
configuration, including existing owner loci and evidence references. It is
not enough that the ledger has no entry for `k`.

The component contracts must additionally establish:

1. The descriptor is complete for the actual frames, and every owner has
   exactly one transferable authority. Non-owning occurrences do not add
   authority.
2. Every live reference used by the clause environment, payload, captured
   control or outside control remains authorized after the move, for the
   duration of its permitted uses. Alias identity alone does not establish
   that permission.
3. A certificate `S_pre` authenticating facts in the original world can be
   transported to a certificate `S_cap` authenticating the corresponding
   facts in the post-transfer world. Authority-indexed facts must be
   re-established at their new locus.
4. External owner authority, identity, relevant lifetimes and declared
   invariants remain valid. The pure transfer itself does not mutate their
   state. Later replay or close may change shared state when its component
   contract permits it; the whole-run relation does not require rollback or
   equality of outside state.

The first two paragraphs describe a concrete candidate transfer. The numbered
conditions are separate obligations, not consequences of assigning a new
locus. [GenericTransfer.lean](GenericTransfer.lean) checks a finite functional
model of that reassignment and shows a case where owner identity and reference
liveness survive but old authority does not. Its stale-evidence example uses
a world with a dangling reference: it does not establish that such a world is
reachable. Strong freshness can instead follow from a proved world invariant
that excludes dangling references. The model does not prove descriptor
completeness, access safety, absence of duplicate authority tokens, or
transport of an actual witness.

The post-transfer condition must cover the clause environment as well as the
captured stack. For example, suppose an abstract payload refers to a captured
owner and the clause closes the capture before returning that payload. Even if
the close is structurally ordered and the use language is `DF`, the result can
depend on a closed owner. The candidate link must reject this case or provide
a contract that makes the surviving result valid. Current Ash's restrictions
may reject the crossing earlier; this is a check on the proposed general
model, not a counterexample to Ash type safety.

## 2. A boundary typed against the promised exit

The clause frame is a delimiter with an outstanding owner obligation. It
cannot be typed as a plain identity frame. Let `delta` be the current
capability state, containing the same `k`, phase, policy and demand as its
world ledger and linked support. Let `Phi` be a predicate on the world and
live references; an output predicate additionally relates the actual result
to its world. The active expression composed with all frames in
`clause_prefix` has a judgment of the following shape, promising a clause
answer of type `A` and an exit state `delta_f`:

```sequent
Clause-Control :=
  J; Gamma; delta; Phi |- expression : B ! epsilon with outgoing delta_1; Phi_1
  J |- clause_prefix : (B ! epsilon, delta_1, Phi_1) => (A ! eta, delta_f, Phi_f)
  ===>
  J; Gamma |- expression with clause_prefix : A ! eta from (delta, Phi) to (delta_f, Phi_f)
```

`Phi_f(v, W)` is a promised postcondition for each actual admitted normal
return of a result `v : A` in world `W`, not a predicate assumed for arbitrary
values or a fact inferred just from the desired conclusion. The intermediate
`Phi_1` similarly relates the expression's result and world. Saved `LET` frames and any
other permitted clause-local context contribute to the prefix judgment. The
actual definitions and preservation proof of these state-indexed expression
and context judgments remain to be supplied.

Define `Exit_k(delta_f, Phi_f, Phi_outer)` as a relational contract. For
every result `v : A` and world `W` satisfying `Phi_f(v, W)`, the ledger for `k` has matching
final phase and residual policy and demand; both admit `F`; its capture is
consumed or closed with no remaining owned obligation; and finishing the ledger
yields `Phi_outer(v, W_finished)`. That outer predicate must validate `v` and all
references reachable from future outside control after discharge. It may
describe a changed shared component state. Dead clause bindings need not
remain usable after the clause has returned.

The candidate boundary composition is:

```sequent
C-Clause :=
  J; Gamma |- expression with clause_prefix : A ! eta from (delta, Phi) to (delta_f, Phi_f)
  the active C(k) frame, delta, ledger and support agree in Phi
  Exit_k(delta_f, Phi_f, Phi_outer)
  J; Phi_outer |- outer accepts A ! eta and yields the enclosing judgment
  ===>
  J |- expression under clause_prefix ++ C(k) ++ outer has the enclosing judgment
```

The boundary is therefore checked against the *promised* exit state, while
the current invariant records the active clause's actual state. A running
branch suspends that clause and needs a separate busy invariant and `ret(k)`
typing. `Exit_k` cannot be
assumed merely because the current state has a well-formed certificate; the
clause and each action must establish the promised postcondition. The actual
`Clause-Return` step must show that its concrete result and world satisfy it.

## 3. Selection and action obligations

Under the typed-frame cut, the selected `hcert` types the clause and the
outside path accepts its answer. Typed payload binding, the linked support,
the transfer contract and `C-Clause` then give the conditional selection
case in the [calculus](generic-witness-calculus.md#conditional-selection-case).
The transfer must produce `S_cap`, and the new ready ledger and live frame
must refer to the same fresh `k`. This is a conditional proof argument, not a
complete machine preservation theorem.

[GenericBoundary.lean](GenericBoundary.lean) checks a relational composition
of this case. A transfer law and environment-safety premise establish the
ready ledger and agreement with an abstract frame record; this is not a
construction of a frame in a machine stack. Separate expression, saved-prefix and
result-indexed exit contracts establish the finished ledger and outside
relation for an actual supplied execution. Its concrete nonempty example
allows an abstract expression to change shared state before exit. The example
stipulates that expression's relation; it does not implement replay or close.
The model does not derive the handler cut, construct the contracts or prove
selection preservation for Ash.

[GenericCutBoundary.lean](GenericCutBoundary.lean) connects that boundary
model to the existing closed-row typed-cut theorem. The integrated theorem
uses the same abstract handler certificate for the cut's answer and output
row and the boundary's result and outside relation. It assumes separate
bridges relating the cut owner and certificate to the boundary's abstract
subject and support, and relating certificate validity to the exit contract.
Its checked example supplies those bridges for an abstract path and a changing
store, but the example's answer and outside predicates ignore the certificate
indices. The abstract certificate does not record the actual clause or
environment; the integration does not prove their selection, an interpretation
of the answer and row indices, effect-trace bounds, or the required bridges for
Ash.

Preserving the boundary invariant after that selection requires separate
operation contracts:

| Transition | Required establishment |
| --- | --- |
| Replay entry | Reserve the use, relate busy frame and running ledger, realize a typed reply-to-answer branch with the retained handler certificate, and preserve mode-specific authority and the saved clause continuation. |
| Replay return | Show normal branch owners have completed, the returned answer's dependencies are valid, settlement yields the correct owner phase and support, and residual demand remains included in residual policy. |
| Close | Close each actual owned frame at its certified position and interpreter, respect the close effect bound, preserve permitted outside dependencies, and produce the promised closed state. |
| Clause return | Establish `Exit_k` for the concrete result and world, finish the unique ledger, and reconnect to the outside context. |

The finite [GenericMode.lean](GenericMode.lean) model enforces a fixed mode on
completed use actions. It proves both directions of the trace characterization
for successful complete runs: move admits `RF` or `DF`; retained admits
`R^n DF` for every finite `n`. It abstracts each completed replay into one
step and assumes that the underlying action succeeds. It does not prove owner
operations, entry/return preservation, interpreter availability or progress
of the full machine. These two modes are examples for the candidate contracts,
not an exhaustive classification of continuation multiplicity or a proposed
closed enumeration for the language.

## 4. Demand and progress

The existing successful-step argument assumes that `U` covers normal
successful use traces. That is insufficient for progress: if the next close
cannot find an interpreter, there may be no successful trace, and `U = {}`
vacuously covers the successful traces. Policy inclusion then says nothing
about the stuck action.

A candidate stronger producer for this nonrecursive fragment computes a
control language independently of component success. Map a value, variable,
`emit` or arithmetic expression to `{epsilon}`; `resume` to `{R}`; `close`
to `{D}`; `let` to concatenation; and `if` to the union of both branches.
For a permitted handler with no nested clause request, its body's clause-use
language passes through the handler. Append `{F}` to a whole clause. This is
a conservative language, not a proof that the component actions succeed.

At a runtime clause position compute the residual from the active expression
*and the saved clause-prefix frames*. For example, after entering
`let x = resume q in close`, the active expression is `resume q`, but its
saved `LET` contributes `D`, so the remaining language is `{RDF}`. While a
branch is running, record the reserved `R` separately until successful
return. A candidate invariant for ready states is:

```text
control_language(active, clause_prefix) . {F} subset-of U subset-of P
```

A producer proof must show that ordinary steps preserve or narrow this
language, and that completed actions justify the corresponding derivatives.
In the smaller [GenericDemand.lean](GenericDemand.lean) fragment, the
compositional producer includes saved `let` bodies, and checked lemmas show
that let entry and return preserve demand, branches narrow it, and a completed
action has the expected derivative. `path_preserves_demand_under_prefix`
extends the prefix property over any finite path of its modeled steps, and
a checked replay-then-close example has exactly `{RDF}` as its demand.
`covered_action_has_head` establishes a represented head independently of
action success; another checked example has such a head even though the
action cannot take a step. A finite-list enumerator is proved to agree with
that predicate language for this toy syntax. Enumerating branch paths can
grow exponentially, and it is not an automaton producer for Ash.
[GenericControlIntegration.lean](GenericControlIntegration.lean)
connects this producer to the existing finite policy model: it proves the
event translation and inclusion check correct, relates completed-action
derivatives, and derives the move-entry guard from checked demand and mode.
The included replay-then-close example is admitted by its retained policy
grammar and rejected by the move grammar. Its initial policy entry uses the
separate unindexed policy relation; the adapter does not connect that
relation to the mode-indexed machine or enforce the mode on later steps.
[GenericModeIntegration.lean](GenericModeIntegration.lean) connects the mode
checker directly to the separate fixed-mode macro-action machine instead:
for either modeled mode, it proves that a finite trace passes the checker if
and only if its translation has a complete run. This applies to each trace
in a supplied finite policy, including retained traces with any finite number
of replays. `checked_syntactic_demand_run` composes this with the actual toy
producer and inclusion checker. Its policy is a finite list: it does not
represent the infinite `P_many` language itself. The mode check alone accepts
an empty policy vacuously; coverage of this producer's nonempty demand rules
that out in the integrated use. The theorem does not synchronize a concrete
toy execution path with the macro run, connect the unindexed policy-step
relation to that machine, or establish that an actual replay action can execute.
`progress_from_coverage_and_availability` then proves a one-step
progress result for the toy control machine when every action with a permitted
policy head is available. Availability is a premise, not a consequence of
coverage. The model omits substitution, actual handler frames, replay entry
and return, owners and Ash syntax, and its success premise has no world state.
These are not yet producer or progress theorems for the calculus above. Such
progress would still require a valid link for every admitted selection, the actual
action-time interpreter and rely conditions, and successful component
operations. If those premises are checked only when an action is attempted,
the bounded machine may get stuck; a successful-step preservation result
does not rule that out. Current Ash selects without the candidate link, so an
Ash-to-model simulation also needs a separate link-coverage argument.

## 5. Evidence and retention

The transfer experiment asks whether finite pointwise reassignment establishes
the ownership framing properties without assuming access preservation. The
mode experiment asks whether the proposed explicit-close trace grammars agree
with a fixed-mode completion machine. The demand experiment asks whether a
syntax-derived head and saved continuation can be accounted for without
assuming action success. The boundary experiment asks whether separately
stated selection and result-indexed exit contracts compose. Retain each
standalone Lean file as
design evidence only while its stated theorems and counterexamples compile
with warnings denied; otherwise correct it or remove it. None is an Ash
implementation or source of language semantics.

From `docs/design/retained-control`, check the current experiments with:

```sh
lean -DwarningAsError=true ../effects-logic/GenericTransfer.lean
lean -DwarningAsError=true ../effects-logic/GenericMode.lean
lean -DwarningAsError=true ../effects-logic/GenericDemand.lean
lean -DwarningAsError=true ../effects-logic/GenericBoundary.lean
```

To check the producer-policy adapter, build its actual imported modules in a
fresh temporary directory, from the same working directory:

```sh
ash_proof_dir=$(mktemp -d)
lean -DwarningAsError=true -R ../effects-logic -o "$ash_proof_dir/GenericDemand.olean" ../effects-logic/GenericDemand.lean
lean -DwarningAsError=true -R ../effects-logic -o "$ash_proof_dir/GenericLink.olean" ../effects-logic/GenericLink.lean
LEAN_PATH="$ash_proof_dir" lean -DwarningAsError=true -R ../effects-logic -o "$ash_proof_dir/GenericControlIntegration.olean" ../effects-logic/GenericControlIntegration.lean
lean -DwarningAsError=true -R ../effects-logic -o "$ash_proof_dir/GenericMode.olean" ../effects-logic/GenericMode.lean
LEAN_PATH="$ash_proof_dir" lean -DwarningAsError=true -R ../effects-logic ../effects-logic/GenericModeIntegration.lean
```

The typed-cut and boundary adapter can be checked in the same way:

```sh
ash_proof_dir=$(mktemp -d)
lean -DwarningAsError=true -R ../effects-logic -o "$ash_proof_dir/TypedCut.olean" ../effects-logic/TypedCut.lean
lean -DwarningAsError=true -R ../effects-logic -o "$ash_proof_dir/GenericBoundary.olean" ../effects-logic/GenericBoundary.lean
LEAN_PATH="$ash_proof_dir" lean -DwarningAsError=true -R ../effects-logic ../effects-logic/GenericCutBoundary.lean
```
