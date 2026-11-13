# Captured support, replay and close

Related: [DN-0064: Logical account of Ash effects](../DN-0064-logical-account-of-ash-effects.md),
[structural witnesses](multishot-structural-witnesses.md), and
[guarded use](guarded-use-derivation.md).

This is a design derivation, not current Ash semantics or an accepted change.
It answers the missing captured-context premise in the earlier witness rule.
The rules below describe a candidate reference model and the obligations of an
implementation; they do not establish that current Ash can derive its premises.

## 1. Separate evidence, one guarded rule

Yes: evidence can come separately from the continuation and its captured
context. Let `C = Cont(Q, A, eta)` describe the reply, answer and outward
requirements, and let `K` be the actual captured segment. The following are
separate inputs:

- `w_k` witnesses the structural rule for the continuation subject and usage
  policy. In particular it says what contraction or weakening is permitted to
  mean for this kind of continuation.
- `w_chi` witnesses that the actual capture's support `chi` permits the
  demanded operation under a specified ownership and interpreter semantics.
  It may itself combine evidence for values, owners, frames and interpreters.
- `link` relates both witnesses to the *same* capture, usage policy and
  execution mode. It includes their dependencies on each other. For example,
  an owner clone must rebind a saved reference to that owner's new identity.

The continuation witness need not carry all context witnesses as its fields.
A compiler could construct the combination at capture, selection or another
checked boundary. These are logical evidence sources; this note does not
require first-class source continuations or a particular evidence representation.

The schematic contraction judgment is:

```sequent
Context-Guarded-Contraction :=
  J; Gamma |- K : Cont(Q, A, eta)
  J; Gamma |- w_k : Witness(contraction, Cont(Q, A, eta), P)
  J; I |- K derives chi with w_chi : Supports(chi, P, M)
  J; I |- link(K, w_k, w_chi, P, M)
  J; Gamma; Delta, k_1 : C, k_2 : C |- e : B ! epsilon
  epsilon and realization_effects(M) admitted by epsilon'
  ===>
  J; Gamma; Delta, k : C |- e[k_1,k_2 := uses(k)] : B ! epsilon'
```

Here `C` abbreviates the continuation subject above; `P` admits the uses in
`e`; `M` defines those uses; and `epsilon'` admits any effects of realizing
them as well as `epsilon`. `uses(k)` is metanotation for capabilities governed
by `M`, not an implicit source duplication. The actual rule would need the
usual context-splitting, evaluation-order and substitution premises. In
particular, repeating binary contraction requires the *resulting* capabilities
and context evidence to remain valid. A witness for two uses is not
necessarily one for arbitrarily many.

For weakening, substitute `Witness(weakening, C, P)` and a support witness for
close. Its conclusion sequences `close(k)` before the remaining expression,
with a row admitting the close requirements. Only when close is proved pure
and unobservable can that conclusion be identified with erasing an unused
assumption. Neither contraction nor weakening by itself specifies a resource
policy.

## 2. What the support describes

Take a concrete runtime cut `K = F_1 :: ... :: F_n`, inner frame first,
including the selected handler. `I_out` is the actual control and interpreter
context outside the selected boundary. Define `chi(K; I_out)` as an ordered,
finite support graph, rooted in this cut. It records:

1. Each frame's kind, saved values and environments, pending control, lexical
   type instantiation, and exact effect instances relevant to future execution.
2. Transitive dependencies of saved values and pending control, including
   captured closure environments and references to owners outside the cut.
3. Owned scopes, identity, phase and completion obligations, with ownership
   edges. A contained live clause recursively contributes its own captured
   support; an already consumed clause has no live nested capture to close.
4. Handler and native/cell boundaries in lexical order, plus the saved
   identities and substitutions used to select them. Their availability for
   replay and their availability at each close position are distinct facts.
5. Close actions, their saved environments and required effect instances,
   enclosing owner dependencies, and any requirements on the actual interpreter
   and lifetime at the point each action runs.
6. References to relevant outside owners and interpreter assumptions. These
   are dependencies, not owners of `K`; closing the cut does not close them.

This is a reference descriptor, not a proposal to materialize the full graph
in every source type. It preserves order and identity; set union of value types
or an effect row loses essential information. The graph is finite for a finite
runtime cut, although cyclic heap references require identities/back-edges
rather than recursive unfolding. A static representation may use sound
abstraction, recursive summaries, or linked reconstruction. Its adequacy is a
separate obligation.

## 3. Compositional derivation

Write `J; I |- K => (chi, w)` for derivation of a support descriptor and
its evidence under assumptions `J` and outside context `I`. It is indexed by a
specified policy and semantics `(P, M)`, suppressed below. The base describes
the empty segment and its outside dependencies. For a frame, first derive the
outer tail, then extend it with the frame's local descriptor and evidence:

```sequent
Support-Empty :=
  J; I |- outside(I) : valid_for(P, M)
  ===>
  J; I |- [] => (empty(I), empty_witness(I))

Support-Frame :=
  J; I |- K => (chi_tail, w_tail)
  J; I, chi_tail |- F => (chi_F, w_F)
  J; I |- compatible(F, chi_F, w_F, chi_tail, w_tail, P, M)
  ===>
  J; I |- F :: K => (compose(chi_F, chi_tail), combine(w_F, w_tail))
```

The frame judgment examines the saved frame, its actual environment and its
local owner obligations. `compatible` preserves shared identities and
ownership edges across the boundary, checks exact handler selection and
interpreter availability at each execution/close point, and relates the chosen
strategies. It also accounts for cycles and shared references without treating
one owner as two. Composition is therefore not merely a conjunction of
individually valid interface instances. `combine` is sound only if each frame
witness satisfies its contract and compatibility is preserved by composition.
The derivation is a structural induction over finite control frames and owned
nested captures; graph references to already visited identities are recorded
rather than followed indefinitely.

This fold is schematic: resolving all cross-frame references during the fold
is not justified. The [generic composition derivation](generic-support-composition.md)
refines it with open ports, jointly linked dependencies and explicit
interference conditions. In particular, graph cycles may require a joint
contract or staged construction.

For replay, `w_F` describes how to realize the frame in a branch while keeping
all future permitted uses valid. For close, it describes the owned obligations
and their close position. The relevant ingredients include:

| Frame or dependency | Contribution and required evidence |
| --- | --- |
| Strict `let`, argument, match or pending construction | Saved environments and pending control. Evidence covers the actual values and transitive dependencies, initialization phase and any not-yet-published storage; completed prefix effects are not rerun. |
| Saved value or closure | A value witness such as `Duplicable<T>` may supply a valid copy or sharing strategy, but captured closure dependencies and aliases must also satisfy that strategy. Ordinary arrow type alone does not establish them. |
| Handler or interpretation boundary | Save the exact effect instance, lexical environment and nesting; replay reinstalls the branch's boundaries in order. Close uses the actual surviving interpreter context under the close rules, not the replay stack. |
| Cleanup owner | Save its phase, evaluated action, lexical environment and owner dependencies. Supply a policy-specific owner witness and a close witness for each created obligation. The action's effect requirements must be admitted where it runs. |
| Live nested clause or Store-owned capture | Include the recursively owned capture and its phase; evidence must preserve unique ownership, retained slots, recursive close order and dependencies. A non-owning reference does not create a second close obligation. |
| Outside owner or interpreter | Supply a lifetime and access assumption for every branch and close that depends on it. Do not clone or close it merely because it is referenced by the cut. |
| Running cleanup or unfinished close | Record its progress and mandatory completion. Current rules do not permit abandoning it; any reusable semantics must explicitly justify every additional operation on that progress. |

A frame-specific witness can itself be assembled from generic relations, such
as a value's duplication witness, an owner replay witness and an interpreter
availability witness. This gives a small *rule shape*, while each owner kind
still needs truthful operational contracts. A witness for one `T` does not
certify unrelated saved values or owner state. Nor must every valid strategy
copy every value: immutable sharing, reconstruction, or an owner-specific
interpretation can satisfy the same support judgment under different `M`.

For parametric code, retain assumptions for unknown `T` and unknown effect
instances; specialize the witnesses and graph together. Equality of instances
must be established under the saved substitutions; unknown equality is not
inequality. Open-row union must respect existing lacks facts. At a call, the
saved context may extend into the caller, so a callee-local witness is
insufficient without an abstract caller obligation, a compositional summary,
or reconstruction at a suitable linked boundary. An imported implementation
must be validated against the same contract. The present derivation does not
choose among those boundaries or provide a complete inference algorithm.

## 4. One explicit replay semantics: independent owned branches

To make the obligations testable, choose a sequential **clone-owned** model.
This is a candidate, not a decision that all multi-shot continuations clone
resources. `K0` is a retained template; `Omega` is the owner graph and its
phases. An owner-specific `prepare` is partial and may itself have effects.
For well-supported `K0`, one branch is specified as follows:

1. `prepare(w_chi, K0, Omega)` either fails before transfer according to its
   stated contract, or returns a branch `Ki`, updated `Omega`, and the still
   usable `K0`. Each cloned owned obligation has a fresh dynamic identity;
   all references to that obligation in `Ki` are consistently remapped. The
   template's owners remain owned by the template. References to shared outside
   owners continue to refer to those owners. Already performed computation and
   observable prefix effects are not repeated by copying the control graph.
2. Enter `Ki` with a well-typed reply. Restore the selected handler and crossed
   boundaries in the saved order, under the branch's rebinding, above the clause
   continuation. Evaluate the resumed suffix; its actual operations and writes
   occur for this entry. Return the handler answer to the clause under the
   preserved answer and effect contracts.
3. Ordinary completion, checked abandonment, or another allowed transfer
   discharges or transfers each *branch* owner according to its own semantics.
   Completion of a branch does not close `K0` or shared outside owners. If a
   branch transfers an obligation elsewhere, its new owner must remain live;
   a result may not escape with an invalid dependency.
4. The context witness remains valid for another `prepare` only if its contract
   guarantees that after this branch's actual effects and transfers. A two-use
   contract may instead be consumed. Arbitrary finite reuse requires an
   invariant for every finite permitted prefix, not just a successful first
   clone.

The successful sequential case can be written as the following abstract
transition, where labels are ordered observable traces and `T` retains the
template and its support evidence:

```sequent
Replay-Branch :=
  prepare(T, Omega) -[p]-> (T, K_i, Omega_1)
  run(K_i, q, Omega_1) -[r]*-> (a, Omega_2)
  settle_branch(K_i, Omega_2) -[s]-> Omega_3
  invariant(T, Omega_3, remaining_policy)
  ===>
  (T, Omega) -[p ++ r ++ s]-> (T, a, Omega_3)
```

`settle_branch` only discharges obligations due at that point; the premise may
instead retain a valid transfer, accounted for by `invariant`. The relation
abstracts the internal steps of `prepare`, execution and settlement. It is not
an atomicity guarantee and does not specify their failure transitions. The
premises must be established by the frame and owner contracts, not postulated
by a user annotation.

`prepare` is an abstract operation, not byte-copying an arbitrary runtime
stack. For a unique file or external registration, creating an independent
owner may require a legitimate resource-specific operation or may be
impossible. Preparation effects and failures belong in the model and row; a
`Duplicable<T>` annotation cannot manufacture a second external resource.
This candidate leaves concurrency, branch interleaving and arbitrary control
capture during preparation open. It also gives no automatic rollback of shared
state. Backtracking with isolated state needs an additional state strategy and
proof.

## 5. Close semantics and cleanup

When no active branch or transferred obligation still requires `K0`, close the
template once. The candidate `close(K0, I_close, Omega)` first checks and
prepares the owned close against the *actual* surviving context; after a
successful initial preflight it consumes the template capability and traverses
owned obligations in structural innermost-to-outermost order. A live nested
clause contributes its capture at its position. An owner may release storage,
remove a registration, or invoke an armed cleanup action according to its own
contract. Non-owning references and outside owners do not add close actions.

For an armed cleanup, the owner changes from armed to running; invoke its
once-evaluated action with its saved lexical environment. The running action
and the enclosing unfinished close remain required control. When the action
finishes, mark that owner complete and proceed to the next obligation. The
close effect row includes action effects and any other effectful owner
operations; their union with the clause remainder must be defined and admitted.
The precise required interpreter must survive at the point of invocation:
captured source handlers are not restored just to run cleanup, and a different
outer handler is not automatically a replacement for a missing required
lexical interpreter. Still-enclosing built-in owners remain available until
their actual close positions. Already-run close effects are not rolled back if
a later action or internal step fails.

The following abstract rules fix the successful close sequence. `O` is the
ordered list of still-owned obligations obtained from the graph, with nested
captures expanded at their positions. `I_j` denotes the *actual* environment
when the next owner is closed; it can change as enclosing built-in owners are
removed.

```sequent
Close-Begin :=
  no_active_branch_requires(T, Omega)
  preflight(T, I_close, Omega) = O, Omega_1
  ===>
  (T, I_close, Omega) -> (closing(O), I_close, Omega_1)

Close-Next :=
  close_owner(o, I_j, Omega) -[t]*-> (I_next, Omega_next)
  ===>
  (closing(o :: O), I_j, Omega) -[t]*-> (closing(O), I_next, Omega_next)

Close-Done :=
  ===>
  (closing([]), I, Omega) -> (closed, I, Omega)
```

Successful preflight consumes the template capability at the transition to
`closing`; initial failure leaves it available under the stated preflight
contract. `close_owner` invokes an armed cleanup at most once and returns only
after that action completes. Other owner obligations can transfer only under
their own contracts and while preserving the remaining close dependencies. Its
trace includes the action's effects. A suspended or failing action cannot be
silently skipped by `Close-Next`. These rules are a contract for successful close, not a proof that
preflight or a particular `close_owner` implementation exists.

This follows the *shape* of current [discard](../../../spec/dynamic-semantics.md#effect-handlers-and-completion)
and [cleanup](../../../spec/dynamic-semantics.md#scoped-cleanup-actions)
for each owned segment. It extends the story with independently created branch
owners and a retained template, neither provided by that specification.
Whether template close should invoke an original cleanup, transfer it to a
branch, or use a different release is fixed by the selected owner witness; it
cannot be inferred merely from the number of resumptions. In the particular
clone-owned model above, a successful clone creates its own completion
obligation and leaves the original template's obligation to be closed once.
The branch closes exactly the obligations it owns, at their proper boundaries;
not every call to resume automatically means one immediate cleanup.

As an alternative, an owner may remain outside the cut and be shared while its
lifetime covers all branches. Then no per-branch clone or close follows from
sharing, and mutations are shared unless a separate state interpretation says
otherwise. A move-only owner inside the cut may support a single move and
close, yet lack the independent-owner witness needed for this clone-owned
policy. Those outcomes can use the same generic support rule with different
premises and contracts.

## 6. Two captures with the same visible interface

Let both captures have `Cont(Bool, Int, eta)`. The saved remainder of each
uses an immutable `x : T`. Assume `w_T : Duplicable<T>` has the necessary
value contract, and a common `w_k` admits two sequential entries.

- `K_pure` has only supported frames and `x`. Compose `w_T`, frame and
  interpreter evidence into `w_pure`; if compatibility holds, contraction
  admits both uses.
- `K_owned` has the same visible interface and additionally contains an armed
  owner `o`. Its support contains `o` and its close dependencies. The same
  `w_T` and `w_k` do not establish `w_owned`: the selected policy also needs
  a suitable replay witness for `o`, a close witness for every resulting
  owner, and evidence for their interpreters and aliases. If those exist and
  compose, this capture can also be replayed; if they do not, this policy is
  unproved. A one-use owner is not declared inherently incompatible with
  every possible reusable interpretation.

Thus evidence from the continuation and evidence about the actual context
work together. The distinction discriminates the captures without introducing
a separate logical contraction rule for every resource type.

### Worked cleanup derivation

Consider the candidate cut, written inner to outer, `K = F_x :: O_o :: H`.
`F_x` is a pending frame retaining immutable `x : T`; `O_o` is an armed
cleanup owner with saved action `a`; `H` is the selected handler. The action
performs audit effect `E`, interpreted by a surviving outside handler in
`I_out`. Assume the original action and its environment depend on no other
owners, and the resumed suffix completes normally in each branch.

The support fold yields `chi_H = compose(desc(H), empty(I_out))`,
`chi_o = compose(desc(O_o, a, E, armed), chi_H)`, and
`chi_K = compose(desc(F_x, x), chi_o)`. Its witnesses are constructed in
the same order:

1. `w_H` preserves `H`'s exact identity and reinstatement order and records
   the outside interpreter dependency.
2. `w_o` supplies a *legitimate* operation for creating a fresh armed owner
   with its own action obligation, plus a close contract. It proves `E` is
   interpreted at each actual close point. Combining it with `w_H` requires
   the owner and handler environments to agree on identities and lifetimes.
3. `w_x` supplies the permitted strategy for `x`. Combining it with the
   previous evidence checks that all saved references still point to the
   correct branch or outside owners. For this example `x` has no such owner
   references.
4. `w_k` and the resulting `w_chi` satisfy `link` for two sequential uses,
   including evidence that the first use leaves the template reusable.

The resulting replay creates `o_1` and `o_2`, with fresh, distinct owner
identities. Each branch runs to its cleanup boundary and invokes its own
action once. Closing the retained template subsequently invokes the original
owner `o` once. If each action appends `cleanup` to an outside audit log and
there are no other audit events, its observed suffix is
`[cleanup, cleanup, cleanup]`. These three events follow from this explicitly
chosen owner-creation policy, not from contraction alone. Copying the saved
callable without acquiring two new invocation obligations would not justify
the result.

If `E` instead requires a captured source handler that is removed during
template close and has no valid surviving interpreter, `w_o` cannot discharge
the template-close premise. Replaying the branches under restored `H` would
not repair that missing close premise. A different owner policy may be
possible, but needs its own contract and evidence.

## 7. What the derivation establishes

The support judgment gives a reference decomposition and states concrete
contracts for replay and close. It does **not** yet prove support construction
for all reachable Ash states, source-level inference, validity of any
implementation witness, a full simulation, or preservation of the proposed
multi-shot machine. To establish those claims one must define each actual
frame and owner contract, interpreter and ownership compatibility, prove the
fold sound including nested captures and aliases, and prove preservation and
simulation for branch preparation, execution and close. Separate proofs must
cover polymorphic substitution, linked code, partial initialization, running
cleanup, and the effects and failure behavior of cloning. The current
assumed-total fragment does not prove those premises or imply termination of
arbitrary Ash programs.

## 8. Bounded ownership experiment

Question: does retaining a template and separately closing each successfully
created branch support any finite number of sequential entries followed by one
template close, without closing the same template twice? A tiny Lean ledger
will model one atomic successful clone/run/branch-close step and a final
close. It must prove that property for every natural number of entries and
reject a second template close, with no proof holes or custom axioms. Retain it
only if those claims check. The ledger assumes the owner-specific clone and
branch close are valid; it does not model actual Ash frames, distinct owner
identities, interpreters, cleanup actions, failures or aliasing.

[ReplayClose.lean](ReplayClose.lean) proves `sequential_branches` and
`branches_then_close` for every natural number of entries, plus `close_twice`
and `no_branch_after_close`. The results use the standard `propext` axiom and
contain no proof holes. Reproduce the file check with:

```sh
cd docs/design/retained-control
lean -DwarningAsError=true ../effects-logic/ReplayClose.lean
```

The subsequent [single-cleanup preservation derivation](single-cleanup-preservation.md)
refines this ledger with owner identities, a saved owner reference, separate
cleanup phases and interpreter selection.
