# Generic composition of captured support

Related: [DN-0064: Logical account of Ash effects](../DN-0064-logical-account-of-ash-effects.md),
[captured support, replay and close](context-support-and-close.md), and
[single-cleanup preservation](single-cleanup-preservation.md).

This note develops the composition judgment before choosing a resource kind or
replay strategy. It is a conditional design derivation, not current Ash
semantics or a verified implementation. The single-cleanup model supplies one
instance; it does not prove the generic construction.

## 1. Question and boundary

Can evidence for a continuation and evidence for its captured context combine
through one rule, even when the context contains several owners and references
between them? The issue is not merely whether each component has a replay or
close witness. Components can share authority, depend on one another, and alter
state that another witness assumes remains unchanged.

Current Ash supplies concrete constraints that an instance must respect:
[selection and discard](../../../spec/dynamic-semantics.md#effect-handlers-and-completion)
retain ordered control and recursively owned close obligations, and
[cleanup](../../../spec/dynamic-semantics.md#scoped-cleanup-actions) can
request an outward effect while its completion remains required. The
[resource rules](../../../spec/static-semantics.md#scoped-cells-and-resource-dependencies) distinguish
a non-owning access from an owned release obligation. These facts constrain an
Ash interpretation; they do not provide a general multi-shot witness.

This derivation keeps separate:

- a continuation usage policy `P` and its structural witness `w_k`;
- component witnesses for the actual saved context;
- a linked support witness, including their shared dependencies;
- the operational interpretation `M` that determines what each use does.

A policy may permit zero, one, bounded or arbitrary finite uses, but does not
by itself dictate cloning, sharing, ownership transfer, rollback, or cleanup.
Neither `Duplicable<T>` nor an interface declaration automatically proves the
contract of an external owner.

For the logical correspondence, `w_k` identifies a structural permission on
the continuation assumption, while the linked context evidence discharges the
rule's side conditions for this capture. In the close case the eliminated
assumption may require an effectful completion, so its effect and ordering
remain in the conclusion. An effect row records requirements, but neither
selects the owner policy nor by itself establishes a particular modal logic.
The work below therefore refines the structural side conditions of the
effect-handler correspondence without asserting an additional modal axiom.

## 2. Support as an open ordered graph

For a concrete capture `K` and outside world `Omega`, use the metalevel
descriptor

`chi = (F, V, O, H, D, P_ext, order, phase)`.

`F` is the ordered sequence of saved frame occurrences, including the
selected delimiter. `V` contains relevant saved values, aliases, closures and
other references. `O` contains actual completion obligations and their owners;
references to an owner do not create new obligations. `H` records handler and
interpreter boundaries and their lexical instantiations. `D` is a finite set
of labeled dependency edges among these nodes. An edge can record access,
ownership, a retained value, a required interpreter, or a completion
precedence. `P_ext` contains open ports for dependencies whose other end is not
currently described. `order` retains control nesting and applicable completion
order; it is not the unordered effect row. `phase` records each obligation's
state, including an armed action versus an unfinished running action.

A graph identity names an actual referent or obligation, not just a type.
Multiple reference occurrences can point to the same identity. A node or port
also records exact static effect identity and type instantiation where needed;
a fresh dynamic activation must not be confused with changing that static
identity. A world relates these descriptors to actual live owners, authority,
stored state, outside dependencies and observable traces. The graph is a
reference meaning: a compiler may use a sound abstraction rather than
materialize it in a source type.

For a finite concrete cut, extract a fragment `g_F` for each frame, with local
nodes and ports for every cross-fragment reference. Compose fragments by:

1. concatenating frame occurrences in the original control order;
2. resolving ports known to denote the same actual subject, retaining all
   occurrences and dependency edges;
3. recording unbound ports as assumptions instead of dropping them;
4. recursively including owned live nested captures at their structural
   positions, while recording non-owning references as edges.

This refines the earlier [frame fold](context-support-and-close.md#3-compositional-derivation).
The fold cannot in general discharge all dependencies while visiting a frame:
a reference may point to another fragment not yet visited or back into a
cycle. Finite graph identities and ports make that situation representable;
they do not prove that a compiler can reconstruct all the needed edges. Cyclic
links require a joint contract or a justified staged construction, not
unbounded recursive unfolding or an assumed topological ordering.

## 3. Component contracts

Let `W` be a world satisfying a well-formedness relation for `chi`: owned
obligations have their actual owners and phases, required references and
interpreters are live, and the permitted control is well formed. Write
`R(W, chi, P, M)` for the global invariant, including the remaining policy.
It is indexed by the actual world and history, rather than determined solely
by a reply/answer type or effect row.

For each fragment, a component contract has the following inputs and outputs:

- its subject and boundary ports, with required identity and alias relations;
- its owned obligations and the access it requires to internal and outside
  subjects, including phases and lifetimes;
- a set of permitted operations, their preconditions and possible successful,
  suspended and failed transitions in `M`;
- their effect/trace requirements and their postconditions, including newly
  created, transferred, shared, discharged or still-running obligations;
- the resources and facts the operation may inspect or change, and a
  frame/interference law for facts it must preserve;
- residual evidence after each permitted result, when another use is allowed.

This contract is a semantic obligation on a witness implementation or trusted
primitive. The notation does not prescribe whether witnesses are source
values, compiler certificates, interface implementations or reconstructed
facts. A component can be represented by a contract for several mutually
related nodes if no sound per-node decomposition exists.

The global realization for one use relates source occurrences, worlds and
branch occurrences. It specifies how each port is interpreted. For an
independent-copy strategy this may be a branch-wide renaming function on
cloned identities, with fresh targets; equal source references resolve to the
same target, and distinct identities remain distinct where the contract
requires it. For a shared strategy, it can retain the same target and must
supply the required shared access and lifetime. Other strategies, including
splitting or transfer, need their own relation; a single injective renaming is
not imposed on every policy. In every case the relation must preserve the
observational alias and authority properties promised by that policy, including
references hidden in actions, evidence and saved environments.

## 4. Linking judgment and conditions

Write the following candidate judgment for composing independently obtained
evidence:

```sequent
Link-Support :=
  J; Gamma |- w_k : Witness(rule, C, P)
  J; Omega |- K extracts open graph chi
  J; Omega |- each component g_i of chi has contract w_i for (P, M)
  J; Omega |- ports, identities and authority of chi link under realization relation rho
  J; Omega |- local contracts satisfy coordination conditions L for (chi, rho, P, M)
  J; Omega |- unresolved ports are satisfied by explicit outside assumptions A
  J; Omega |- w_k, {w_i}, rho, L agree on the same capture and policy
  ===>
  J; Omega |- combine(w_k, {w_i}, rho, L, A) : Support(K, chi, P, M)
```

The conclusion is a candidate certificate, not a theorem that arbitrary
interface instances are sound. Its premises must be checked or justified at an
appropriate trusted boundary. `rho` may describe a relation rather than a
function; the collective conditions below say what it must preserve for the
chosen policy. The important conditions in `L` are:

1. **Identity and alias coherence.** Every occurrence is linked to the
   intended actual referent. Required equalities, inequalities, access modes
   and edge meanings hold across *all* relevant fragments, including closure
   environments. Freshness and identity separation apply where the selected
   strategy requires them. A policy that intentionally changes sharing must
   specify and justify its observation relation.
2. **Ownership and permissions.** Every completion obligation has an admitted
   authority and lifecycle. An access alias does not become an extra owner.
   Exclusive, shared, transferred or split authority must be compatible with
   every simultaneous reference and with the permitted branch schedule.
3. **Lifetime and escape.** Each dependency remains usable through all
   operations that require it. Returned values, retained callbacks and
   transferred captures must not outlive required owners unless ownership or
   a sufficient lifetime is explicitly transferred. A closed owner cannot
   remain the sole support for an escaping value.
4. **Interference and future validity.** Each operation preserves the
   preconditions and residual guarantees of every other relevant contract,
   or their contracts explicitly account for the changes. This includes
   effects on shared outside state and intermediate states. Support for
   arbitrary finite use must remain valid after *every* permitted prefix,
   reply, effect and continuing failure—not just after one selected success.
5. **Control and interpreter identity.** Each operation observes the
   appropriate selected and crossed boundaries and exact instantiated effect
   identities. Replay and close check their actual contexts separately;
   removed source handlers are not restored merely to close. Saved lexical
   identity, dynamic activation and authority must be related consistently.
6. **Completion protocol and order.** Every created or transferred obligation
   is accounted for. Its action is invoked at the permitted position, with
   required enclosing owners and interpreters still live. Existing structural
   order is preserved where applicable; a different order or joint cyclic
   protocol needs its own justification. An already running action or
   unfinished close remains required unless a separate valid transfer rule
   accounts for it.
7. **Effects, failure and accounting.** Preparation, branch execution,
   cleanup and failure have explicit requirements and ordered observations.
   Initial failure and later failure need separate contracts; partial
   acquisition cannot silently lose obligations. No rollback or atomicity is
   assumed. Resource and capacity requirements must be justified wherever the
   chosen model exposes them.
8. **Open and polymorphic boundaries.** Unresolved ports are carried as
   assumptions or conservatively rejected; they are not treated as absent.
   Substitution specializes the saved identities, equality constraints,
   access dependencies and witnesses together. Open-row lacks facts are not
   invented. Recursive or imported summaries need a sound contract for the
   actual caller remainder and independent validation.

Several of these are global relations, not predicates on a single `T`. A
replay witness for an owner and a contraction witness for a continuation can
both be genuine while their particular combination fails `L`.

To make the shape of the joint invariant more explicit, let `omega_i` be a
local view for component `i`, and let `Join(W; omega_1, ..., omega_n)` mean
that the local views describe the actual world with the specified authority
and sharing agreements. `Inv_i(omega_i, rho_i)` is the component's local
invariant; `Links_chi(rho)` expresses cross-component port and dependency
relations; and `Schedule_chi` captures the applicable control, interpreter
and completion constraints. A candidate global invariant is:

`exists rho, omega_1, ..., omega_n. Join(W; omega_1, ..., omega_n) /\`
`(forall i. Inv_i(omega_i, rho_i)) /\ Links_chi(rho) /\ Schedule_chi`.

`Join` is parameterized by the resource model; it need not require disjoint
read-only views, and it cannot grant exclusive authority to two owners by
merely duplicating an access. The formula is a proof interface, not a claim
that Ash already has a suitable world algebra.

## 5. Conditional composition and preservation

The useful proof principle is sequential composition of *local transition
contracts under a shared invariant*, with an explicit interface for the next
component. It is not valid to infer a global contract from an unordered set of
individual `safe` assertions.

For one model transition, choose a set `S` of participating components. It
may contain several owners when an operation or cyclic protocol is joint.
Starting from the displayed invariant, require the following concrete proof
obligations:

- the participating contracts establish their updated local invariants and
  the declared port/authority changes for every permitted result;
- the frame or rely conditions preserve the invariants of nonparticipants
  under the actual component and outside interference;
- the updated views satisfy `Join`, every changed port and cross-edge still
  satisfies `Links_chi`, and the resulting phase and control state satisfies
  `Schedule_chi`;
- the resulting policy and outside assumptions cover any allowed next step.

Given these premises, **one-step preservation** follows by unpacking the old
invariant, applying the participating contracts and rely conditions, then
repacking the updated views and realization relation. The substantive work is
proving the four obligations, especially that local updates preserve the
cross-component links. They are not automatic properties of interface
resolution or the individual local invariants. The same reasoning covers an
interleaving only if the selected `M` and rely conditions actually describe
it; this note does not assume sequential execution globally.

Fix a finite realization schedule `s_1, ..., s_n` for one permitted operation.
The schedule is part of `M`; dependencies may force a joint component or a
staged allocation-and-linking step. For each boundary `i`, let `B_i` describe
all already-established port bindings, live obligations and retained outside
facts, as well as the preconditions of the unexecuted components. `B_0` is
established by the linked support and actual world. A local contract for
`s_i` must provide this Hoare-style condition for **every** world satisfying
`B_(i-1)`:

`{ B_(i-1) } s_i { B_i }`.

Here a postcondition covers every outcome that the surrounding policy permits
to continue. It includes the trace and remaining usage evidence. A step that
can suspend retains a state and an obligation whose later continuation is
covered by the appropriate boundary condition. A terminal outcome is instead
accounted for by its specified terminal contract; it is not silently counted as
a successful replay. In particular, the concrete preconditions for the local
triple include compatible authority, bound inputs, the component's own
precondition, and its frame/interference guarantee for all obligations in
`B_(i-1)` that must survive. Shared or mutually modifying components need a
joint guarantee strong enough to establish `B_i`; disjoint footprints alone
are a sufficient special case only when their external dependencies are also
stable.

**Finite schedule lemma.** If `B_0` holds, every permitted continuing result
of `s_i` satisfies `B_i`, and every scheduled step has the corresponding
contract, then every permitted continuing result of the whole schedule
satisfies `B_n`. Its trace is the ordered concatenation of the local traces,
including intermediate effects. Proof: induction on `i`; apply the `i`th
triple to the world established by the previous step. The proof uses no claim
that all components commute, all preparation is atomic, or the same witness
subject implies equivalent worlds. The linking work is to construct and
validate the boundary assertions and triples; the lemma does not supply them.

The final boundary `B_n` must entail the desired global invariant, including
coherent ports, well-formed ownership and phase, interpreter requirements at
future action points, and the residual policy. If the policy allows another
use, the final boundary must be an admissible `B_0` for that use. Induction
on permitted finite transitions then gives conditional preservation of the
global invariant for every finite history. This conclusion requires the
contracts for *all* transitions in the selected model, including any allowed
suspension and recovery; proving only the success schedule proves only that
case. Progress, termination, resource acquisition and equivalence with Ash
execution are separate theorems, not consequences of the composition lemma.

The following special case explains the benefit of the coherent realization
premise. If an independent-copy policy uses one function `rho` and two
captured occurrences `x` and `y` refer to the same source owner `o`, then both
are linked to `rho(o)`. If separate component-local renamings send `o` to
`o_1` and `o_2` with `o_1 != o_2`, no such single coherent `rho` exists. The
local witnesses can each be valid, but they cannot establish this policy's
preservation of that alias. This is a mathematical consequence of the chosen
policy, not a universal ban on representations that intentionally split or
share authority under different contracts.

## 6. Counterexamples that determine the premises

**Alias mismatch.** Two separately valid component preparations encounter the
same original subject. One realizes a saved frame reference as `a`, the other
realizes a saved cleanup reference as `b`. If the selected policy promises
that both still denote one branch subject and `a != b`, local validity does
not imply their conjunction is a valid realization. A branch-wide link or an
equivalent relation is required.

**Shared outside interference.** Component `A` and component `B` each have a
contract valid when outside token `t` is live and unchanged. `A`'s preparation
consumes or changes `t`; `B` then runs. Each may be replayable in isolation,
but their sequence lacks `B`'s precondition. Port equality alone does not
restore it. A frame/interference condition, a stronger joint contract, or a
different schedule is needed.

**Close versus replay.** A dependency can be interpreted under the restored
replay stack but lack its required interpreter after captured source handlers
are removed for close. Conversely a restored inner handler can intercept a
replay while the outside close context is valid. The checked
[single-cleanup model](single-cleanup-preservation.md) exhibits both failures.

**Cycles and partial preparation.** Two owners can each refer to the other;
choosing either as the first fully constructed node may fail. Reserving
identities and wiring them jointly is a possible strategy, subject to its own
contract. If preparation creates the first obligation and then fails before
the second, a success-only proof says nothing about who owns the first or
what effects remain. The failure contract must say so; universal rollback is
not assumed.

## 7. Resource instance: cell and cleanup

As one instance, take a pending frame, a cleanup owner whose action retains a
handle to an enclosing cell owner, and a selected handler. The existing
[cell specification](../../../spec/dynamic-semantics.md#scoped-cell-execution)
says that a handle is non-owning access to an activation, not the slot or its
release obligation. The cleanup action depends on that owner and must run
before the enclosing cell is released.

For a candidate branch-local policy, the graph contains one cell owner, the
cleanup obligation and every retained handle occurrence. A successful
realization must create a justified branch cell and cleanup obligation, map
all relevant branch occurrences to the branch activation, preserve the exact
provider and lexical-instantiation relationship, and close the cleanup before
the branch cell. The template retains its own obligations under the specific
candidate policy. Merely copying the handle or callable supplies none of those
owner-creation facts. Conversely, a policy that keeps the cell outside and
shares its live access can be valid under a different relation and
interference contract; it shares mutations unless further semantics say
otherwise. The generic derivation selects neither policy.

## 8. What is established and what remains

The open-graph decomposition, port-linking conditions, local contract shape
and finite schedule lemma give a generic *conditional* route from witnesses to
preservation. The lemma's proof is an ordinary induction; its premises remain
substantive obligations. In particular, this note has not proved a generic Ash
support extractor, local owner contracts, port-linking decidability, an
implementation of the witness mechanism, preservation of all reachable Ash
states, or an Ash-to-multi-shot simulation.

The next useful verification is to instantiate the same contracts for at
least one concrete owner combination and check that the interfaces and
boundary conditions are constructible—not to change the generic theorem to
mention that owner kind. The previous [single-cleanup Lean proof](SingleCleanup.lean)
checks one sequential case under stronger assumptions; it does not establish
the generic schedule lemma or the new global linking conditions.

The [evidence construction investigation](evidence-construction.md) examines
how such certificates could be produced, specialized and validated.
