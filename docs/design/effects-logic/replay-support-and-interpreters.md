# Replay support, witnesses and interpreter contexts

Related: [DN-0064: Logical account of Ash effects](../DN-0064-logical-account-of-ash-effects.md),
[captured support through replay](generic-replay-lifecycle.md),
[witness obligations](lifecycle-witness-obligations.md), and
[completed product traces](completed-product-traces.md).

This note develops candidate judgments to inform Ash language decisions. It
does not change the specification or implement a type-system extension. Its
question is whether the same continuation-use rules can admit move, retained
replay and close by requiring evidence for the actual captured support, while
preserving owner, reference and interpreter obligations. The comparison is
generic first; checked examples below have narrower stated scopes.
The [speculative interface examples](interface-witness-examples.md) show how
one such rule could accept or reject uses at source level.

Current Ash's [resume and discard rules](../../../spec/static-semantics.md#effects)
use a structural one-shot capability. Its [dynamic rules](../../../spec/dynamic-semantics.md#effect-handlers-and-completion)
move and restore captured control, and its
[cleanup rules](../../../spec/static-semantics.md#scoped-cleanup-actions)
permit running cleanup to suspend on outward requests. Those are current
semantics; retained multi-shot replay and the witness judgments here are
design candidates. Totality of an operation, where used, is a premise about
the selected program and environment, not a consequence of the type system.

## 1. Replay changes the support state

The [lifecycle derivation](generic-replay-lifecycle.md) separates the capture
identity `c` from its actual support `χ`. It uses `Enter` to relate the
pre-entry world to a fresh branch occurrence `b`, a residual template support
`χt`, a branch support `χb`, and a relation `ρ` between their identities,
references and permissions. A separate branch execution yields an outcome and
observations. `Return` then relates that outcome to a residual template `χ'`
and any support `χout` transferred to the result or caller.

This separates *authority to request another use* from the authority and
obligations currently held by an executing branch. A retained template may be
suspended while an exclusive owner is lent to a branch; successful settlement
can restore it. An independent branch instead needs a justified realization
of the support graph and its aliases. Sharing needs a compatible access and
interference protocol. These are possible instances of the relation, not
consequences of a retained policy. In particular, repeated use with shared
state does not by itself provide backtracking or rollback.

The checked [exclusive-holder experiment](GenericReplayLifecycle.lean)
compares two owners moved from capture to branch, then returned to the capture
or transferred outside. It also tracks two aliases and an outside owner. Its
weak liveness property only says that a referenced owner has some holder; it
does not prove that a particular principal has permission to access it or that
its lifetime is long enough. It does not establish an Ash simulation.

[GenericLifecycleTransferLaws.lean](GenericLifecycleTransferLaws.lean) also
checks this exclusive-holder relocation for arbitrary owner and reference
types, assuming a branch preserves reference liveness, the reference map and
outside-held owners. Tracking every initially captured owner through return
and close needs an additional premise that the branch still holds each one.
Without it, the liveness condition alone permits an unreferenced owner to
disappear. These premises do not frame owners in other captures or account for
owners acquired during the branch. The arbitrary-typed law and the concrete
product example are separate results; they do not prove a general product
preservation theorem.

## 2. What the witnesses must establish

The [witness derivation](lifecycle-witness-obligations.md) distinguishes a
keyed continuation-use witness `K(c, P)` from linked support evidence
`S(c, χ, P, M; A)` for the actual capture and a realization `M`, under outside
assumptions `A`. Both refer to the same authoritative use state. The rule for
entry also requires the dynamic invariant relating `χ` to the current world,
the policy and clause-demand guard, and an admitted transition satisfying the
selected contract. Return must establish the residual invariant and account
for returned values and escaped dependencies before the next use is permitted.

The evidence may be built compositionally, but component facts alone are not
enough. Linking must preserve alias equalities, authority and lifetimes, and
must account for dependencies and interference across components. A joint
contract is needed where those properties cannot be derived independently.
The witness note states a conditional composition argument and a close-order
counterexample; it does not prove a general composition theorem for Ash.

These judgments are a candidate logical account: a rule application has
explicit premises and evidence, while the world relation states what that
evidence must guarantee operationally. Neither an effect row nor an interface
implementation automatically proves an ownership law. Whether evidence is
checked, trusted, inferred, or passed as a requirement remains a language
design decision. A safety contract about admitted transitions is separate from
availability, termination and a claim that a compiler can infer the contract.

The current [subject-indexed proposition direction](../DN-0059-compositional-contracts-and-evidence.md#subject-indexed-proposition-facts)
represents a simple source witness as `P(subject) = true`, with stable static
subjects and no methods or runtime payload. The evidence names in the models
above do not require runtime witness objects. The compiler owns the contracts
that consume the facts; operational use state and the invariant for actual
captured support still need their own realization. Metadata is intended to
erase by default, but these model results do not establish such erasure or a
source fact-validation mechanism.

Keep three checks separate: the compiler derives the body's demand bound `U`,
checks it against the operation's permission policy `P`, and establishes
support for the actual capture. The earlier conservative guarded contract
requires support for all traces in `P`, even if `U` is narrower. Permission
for repeated use does not prove support or require two uses; an at-most-once
restriction is not a negative physical fact about the capture. The
[updated interface examples](interface-witness-examples.md) show both policy
failure and missing support. Retained use there requires preservation after
each settled replay and explicit final close.

## 3. Completed traces and references

The [completed-path work](completed-product-traces.md) joins a finite product
use trace, a one-owner close, and request observations on the same modeled
path, subject to supplied replay-frame and cleanup contracts. Its owner
invariant requires the owner to remain in the capture at each stage. A
separate [product example](GenericLifecycleProductExample.lean) does move two
modeled owners from capture to branch on replay and back on settlement, then
transfers them outside on close while preserving weak reference liveness. It
is one inhabited path with permissive component contracts, an opaque close
log, and no proof that the outside recipient accepts authority. Its product
capture field is unit-valued, while its holder transfers hard-code capture `5`;
the example does not authenticate that identity relationship.
[GenericLifecycleAuthenticatedExample.lean](GenericLifecycleAuthenticatedExample.lean)
strengthens this case: the product subject carries capture `5`, and entry,
settlement and close all use and check that identity. It also rejects a
different capture at those operations. This establishes agreement in that
instance, not authentication by a runtime capture registry. The branch
identity is fixed at `7` without a freshness check: a checked counterexample
shows settlement moving an unrelated owner already held by that branch. Neither
example derives a product-selection transition or proves general owner
preservation across arbitrary branches.

[GenericCleanupReferenceSafety.lean](GenericCleanupReferenceSafety.lean)
isolates a close obligation in that holder-map model. If every recorded
reference initially points to a live owner, simply removing an owner's holder
preserves that property **exactly when** no recorded reference points to the
removed owner. A candidate operation that also invalidates all references to
the owner restores this weak property and preserves references to other
owners. This does not show that invalidation is permitted: it may change an
observable outside value or break a result. A real close or return must instead
establish an appropriate scope/lifetime fact, transfer or preserve authority,
or justify invalidation under its own contract. The property is about the
model's entire reference map and is weaker than access or alias safety.

## 4. Interpreter contexts during cleanup

An effect row bounds which effects are required; it does not identify the
nearest interpreter for an individual request. To connect the close trace to
the current cleanup rule, the microstate must include the actual ordered
candidate context at the action's closing position. Each request must be
resolved against that pre-step context, including action-local handlers,
still-enclosing candidates and surviving outer context. If the nearest
matching candidate is removed, an outer matching candidate cannot stand in
for it. A suspended action retains its completion obligation and must continue
under a justified resumed context.

[GenericCleanupControl.lean](GenericCleanupControl.lean) derives the ordered
candidate list from each state of a bounded cleanup-control model. A local
push and pop can change the answer to a later identical request; a checked
example selects a local candidate for one request, resumes on a supplied reply,
and then exposes a removed nearest candidate that blocks the next request.
Unresolved requests can suspend for an outward reply. On a supplied product
path using the model's contextual close contract, the recorded cleanup requests are
derived from those modeled pre-step contexts and none resolves to a removed
candidate. A separate close-and-finish product example inhabits that contract
with a local request and supplied reply; it has no replay or owner transfer.

The closing-boundary and outer lists are supplied, rather than derived from
Ash control. Request keys are natural numbers; operation payloads, actual
handler bodies and interleaving with other computations are absent. A supplied
reply does not establish an external interpreter or progress. The product
still summarizes each completed close atomically, this contextual world is
separate from the owner-removal product world, and its observation predicate
is always true rather than an effect-row bound. The result is not an Ash
interpreter simulation. The modeled finish may retain a nonempty local-handler
list; it does not prove restoration of the surrounding interpreter stack.

[GenericOwnedContextProduct.lean](GenericOwnedContextProduct.lean) supplies a
conditional bridge between those worlds. Its close contract requires both the
one-owner close and the contextual cleanup run to use the same key, capture,
support and complete observation log. A supplied paired product path then has
the contextual request records, and each paired close has the modeled owner
accounting. Agreement of the two runs is a premise: equal logs alone do not
prove that one run is the causal projection of the other. The contract does
not establish selection, replay framing, reference safety or interpreter
extraction from Ash. An inhabited paired close-and-finish path records request
`7`, resolves a supplied local candidate and removes the modeled owner's
holder; it does not replay. A separate negative case blocks a removed nearest
candidate.

[GenericLifecycleContextProduct.lean](GenericLifecycleContextProduct.lean)
checks a different paired-world example through one complete
`replay → close → finish` product path. Its two owners move into a branch and
back, then move outside on close; the same path's supplied cleanup run emits
an effect, resolves request `7` to a modeled local candidate, and accepts a
supplied reply. It retains weak reference liveness. The holder relocation and
the contextual cleanup run are separate premises of close: the relocation
produces no observation log, and the model does not derive a causal relation
between the two. Entry and settlement check capture `5` but ignore the key; branch
freshness, outside acceptance, access safety and Ash correspondence remain
unproved. The identity branch has no observation trace in the model.

## Implication for a small core

A candidate core can express a use as one generic judgment over the subject's
residual policy and linked support evidence. Its compiler-defined contracts
cover entry, branch/return and close; proposition facts do not supply those
operations. The checker verifies that the relevant contract and its relies
are available at the use. The same rule schema can
therefore name move, lending or a retained realization without a separate
typing rule for each owner type. This is a design hypothesis: no current Ash
elaboration or inference algorithm implements it.

The common rule does not eliminate the need to represent subject identity,
use state, captured-support relationships and control phases. Nor can an
arbitrary interface declaration prove its own semantic law. A candidate design
must choose how such contracts are authenticated and how the compiler verifies
their composition. Runtime operations must realize the same contracts; a
component witness cannot manufacture a valid copy or transfer merely because
the policy permits another use. Effect-row checking remains separate from
choosing an interpreter and from checking authority.

## Design decisions exposed

| Question | Evidence needed before an Ash decision |
| --- | --- |
| Replay realization | Contracts for move, lending, independent branches or sharing, including alias, lifetime and interference behavior. A policy permitting `R` is insufficient. |
| Witness authority | A rule for issuing and linking subject and capture-specific evidence, including trusted or verified laws and parametric specialization. |
| Escaped dependencies | A result-support judgment and an ownership/lifetime account that makes later template close safe. |
| Effect interpretation | Request-position contexts and a simulation or refinement connecting recorded requests to actual handler selection and suspension. |
| Use-language representation | A representation and checking account for unbounded finite use traces; the existing finite-list product does not represent `R* D F` as one policy. |

These are design questions, not selected syntax or compiler tasks. Retain the
experiments only while their stated examples and theorems check with warnings
denied; the individual notes record their build commands and exclusions. From
`docs/design/retained-control`, run the evidence blocks in
[machine invariant bridges](machine-invariant-bridges.md#5-evidence-and-retention)
and [completed product traces](completed-product-traces.md#evidence-and-retention)
in the same shell, then check these additional modules:

```sh
lean -DwarningAsError=true -R ../effects-logic -o "$ash_proof_dir/GenericReplayLifecycle.olean" ../effects-logic/GenericReplayLifecycle.lean
LEAN_PATH="$ash_proof_dir" lean -DwarningAsError=true -R ../effects-logic ../effects-logic/GenericLifecycleTransferLaws.lean
LEAN_PATH="$ash_proof_dir" lean -DwarningAsError=true -R ../effects-logic ../effects-logic/GenericLifecycleProductExample.lean
LEAN_PATH="$ash_proof_dir" lean -DwarningAsError=true -R ../effects-logic -o "$ash_proof_dir/GenericLifecycleAuthenticatedExample.olean" ../effects-logic/GenericLifecycleAuthenticatedExample.lean
LEAN_PATH="$ash_proof_dir" lean -DwarningAsError=true -R ../effects-logic ../effects-logic/GenericCleanupReferenceSafety.lean
LEAN_PATH="$ash_proof_dir" lean -DwarningAsError=true -R ../effects-logic -o "$ash_proof_dir/GenericCleanupControl.olean" ../effects-logic/GenericCleanupControl.lean
LEAN_PATH="$ash_proof_dir" lean -DwarningAsError=true -R ../effects-logic -o "$ash_proof_dir/GenericOwnedContextProduct.olean" ../effects-logic/GenericOwnedContextProduct.lean
LEAN_PATH="$ash_proof_dir" lean -DwarningAsError=true -R ../effects-logic ../effects-logic/GenericLifecycleContextProduct.lean
```
