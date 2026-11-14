# Witness obligations for a replay lifecycle

Related: [generic composition of captured support](generic-support-composition.md),
[the bounded generic witness calculus](generic-witness-calculus.md), and
[completed product traces and cleanup evidence](completed-product-traces.md).

This note derives candidate premises for replay and close from the generic
capture lifecycle. It is a design argument, not a checked proof or a proposed
source syntax. The lifecycle and these witnesses are not current Ash semantics.
The goal is to separate permission to use a continuation from evidence that
an actual captured context can support that use. The rules must work for
one-shot transfer and repeated retained use without deciding in advance whether
a particular owner is copied, lent, shared, or otherwise realized.

Current Ash gives a clause a structural, nonescaping, once-consumed capability;
its discard checks the owned closure, outside completion and surviving
interpreter contexts. Effect rows are computation requirements and do not
select interface evidence. See the current [handler rules](../../../spec/static-semantics.md#effects)
and [effect-row rules](../../../spec/static-semantics.md#computation-types-and-effect-rows).
The contracts here are additional hypothetical machinery, not a consequence of
those interfaces or the existing effect-row judgment.

## Subjects and judgments

A capture has an authenticated identity `c`, a continuation-use policy `P`,
and an actual support descriptor `χ`. The descriptor identifies relevant
frame occurrences, completion owners, references and aliases, lifetimes,
interpreter dependencies, and open external ports. Its meaning is related to a
world `W` by `Inv(c, χ, W)`. This relation must account for actual obligations
and accessible references, not merely their types. In particular it must say
when a reference can be used and what supports its lifetime. A compiler may
represent `χ` abstractly, provided the abstraction soundly covers the actual
capture and its open dependencies.

Two kinds of evidence play different roles:

- `K(c, P)` authenticates one continuation subject and its residual use
  policy. It gives authority to request a use admitted by the policy; it is not
  evidence that a captured owner can be duplicated or safely closed.
- `S(c, χ, P, M; A)` links the contracts for the actual support under a
  realization strategy `M`, with explicit outside assumptions `A`. It records
  the actual identities and relationships the contracts cover. It is not a
  second independent budget for `c`.

A linked witness is indexed by `c` and `χ`, not only by the reply and answer
interface. An interface-level witness may describe a family of possible
captures if its contract holds for every capture in that family; otherwise
selection must provide additional capture-specific evidence. Multiple handles
or evidence values referring to `c` must consult the same authoritative use
state. Copying evidence does not create another use allowance.

`S` may be built from witnesses for components and from a joint protocol for
components that cannot be separated. Linking must check alias and identity
coherence, authority, access permissions, lifetimes, completion order,
interference, relevant interpreter identities, and outstanding external
assumptions. Component contracts do not imply these cross-component facts.
Open ports remain explicit requirements; unknown dependencies cannot be
silently treated as absent. In particular, distinct type variables or port
names need not denote distinct runtime subjects.

## Entry, branch and settlement

Use the generic relation
`Enter_M(c, χ, W; b, χt, χb, ρ, W1)` for an actual successful entry. Here
`b` is a fresh branch occurrence; `χt` describes the template's current
support, `χb` describes the branch's support, and `ρ` relates source and
branch occurrences, references and authorities. `χt` can describe a suspended,
inaccessible template while authority is lent to the branch. It need not
remain unchanged, and `ρ` is not required to be an injective copy map for
every strategy. The entry contract establishes the joint invariant for these
supports and their relationship to the outside world.

At an entry, the generic rule needs all of the following:

1. The actual keyed continuation is in an entry-eligible phase, its current
   clause demand is covered by the residual policy, and both permit replay.
2. `K` and `S` refer to that same continuation, support, policy and current
   world. The linked support's rely conditions and the actual entry context
   hold, including applicable interpreter and lifetime conditions.
3. The actual `Enter_M` step satisfies the contract for the selected strategy:
   it produces a fresh branch identity, an accounted authority arrangement,
   a coherent relation `ρ`, and the joint template/branch invariant. It also
   accounts for any preparation observations and residual obligations.

These are rule premises. A permission alone does not create a branch, and an
actual arbitrary world transition is not automatically an admissible replay.
A relational *safety* witness says that every admitted transition satisfying
its preconditions meets its guarantees. A separate availability contract may
assert that some admitted step exists for each covered world. Totality of an
operation, fairness and availability of external interpreters are still
separate claims; a safety witness or an existential step is not a progress
proof.

The branch may execute effects and produce a result, updated support, newly
created obligations, and references that escape in the result. Its execution
must preserve the joint invariant subject to the stated rely and guarantee.
A branch completion is not inferred from entry. On an actual return, a
`Return_M` contract settles the branch, accounts for the result and any
escaping or transferred support `χout`, and either restores a template with
residual support `χ'` or consumes the template. It must preserve aliases and
lifetimes promised to the caller. It may discharge, transfer, or retain branch
obligations only according to the linked protocol; it must not silently erase
one. The continuation policy and current clause demand are both advanced by
one replay event, and the returned evidence refers to those same residuals.

For a retained policy, the residual support certificate must be valid for
**every** reachable settled result admitted by the contract, not merely for a
chosen successful branch. If arbitrarily many finite replays are allowed, this
is a preservation condition after each admitted prefix. It does not assert that
all those replays are available or that an infinite execution terminates.
If branches may overlap or a continuation may be re-entered, the contract
must also account for all simultaneously live branches and their interference;
the present sequential product does not establish that case.

## Instances of the same obligations

| Strategy | Entry and return obligations | Remaining continuation |
| --- | --- | --- |
| Move | Transfer the captured authority to the branch; the template has no live replay authority while that branch runs. Return accounts for the branch result and its remaining owners without recreating the consumed template. | Consumed for replay; the residual clause may still finish if its policy permits it. |
| Retained, lending | Suspend template access while transferring exclusive authority to the branch. Settlement restores an admissible template support `χ'` and accounts for branch outputs and escaped dependencies. | Replay authority returns only after successful settlement with valid residual evidence. |
| Retained, independent realization | Preserve the template and create fresh branch authorities under `ρ`. Preserve required alias equalities, freshness and lifecycle obligations; settle the branch's owners and outputs. | A valid residual template remains, subject to policy and reliance conditions. |
| Retained, shared realization | Relate both uses to shared authority and state under an explicit access and interference protocol; account for the permitted schedule and lifetime of shared dependencies. | A valid residual template remains only while the shared protocol's rely holds. |

These are possible contracts, not claims that every resource can implement
them. Lending is not copying, and repeated execution with shared state is not
backtracking: rollback or snapshot isolation requires an additional observable
state contract. The continuation policy constrains permitted uses; it does not
choose any of these realizations.

## Close and finish

A close requires a currently owned, close-eligible template and both policy and
demand permission for close. It uses the *current* linked support, not the
support as it existed at selection before any replays. The close contract
accounts for each owned completion obligation in permitted structural order,
including running or suspended work; effects and outward requests are recorded
at their actual positions. External dependencies and interpreters must be
available in the actual closing context. Close produces a closed residual
state and establishes that no obligation owned by the discarded template is
lost. Any result or outside reference that depended on that support must have
been invalidated, proven unusable, kept live by another owner, or transferred
under an explicit lifetime contract.

If cleanup can suspend, its intermediate states retain the remaining completion
obligation and any authority required to finish; a close witness that describes
only successful atomic cleanup cannot justify those states. Failure or partial
preparation likewise needs an explicit residual obligation and observation
contract if admitted. Clause finish is separate: it requires a policy-permitted
finish and a proof that the subject's remaining obligations are discharged or
validly transferred. Closing the template does not establish that all escaped
branch owners have already completed; their ownership must be accounted for in
`χout` and the caller's invariant.

## Why the premises are needed

- Two captures with the same reply and answer types can contain, respectively,
  a freely reproducible owner and an exclusive external handle. A policy
  witness keyed only by that interface cannot establish both are replayable
  unless it genuinely guarantees replay for both. Capture-specific linked
  evidence can instead accept one and reject the other.
- A saved frame and a cleanup action may both reference one owner. Giving them
  separate locally valid fresh-copy witnesses can map those references to
  different owners. Linking must preserve their required alias relation across
  the whole branch, including references hidden in saved environments.
- An owner can remain live while the template and branch both hold an exclusive
  permission to mutate it. Liveness or equal owner identity alone does not
  establish valid authority; lending must suspend one use, while sharing needs
  an admitted permission and interference protocol.
- A branch can return a reference into its own support. Settling that support
  and retaining only a live template may leave the result dangling. Settlement
  must transfer sufficient ownership or prove another valid lifetime relation.
- A finite trace permission can admit two replays while a one-shot realization
  provides no residual support after the first. Policy inclusion alone is not
  a realization witness. Conversely, a reusable support contract does not
  authorize a replay forbidden by the subject's current policy.

## Conditional composition judgment

The following is a proof schema for linking component contracts. It is not a
proved law of Ash or of the existing Lean product. Let a finite support `χ`
be covered by local views `v₁, …, vₙ`, possibly overlapping where permissions
allow. `Join_χ(W; v₁, …, vₙ; ρ)` relates those views to the *same* world and
realization, including the equalities and permissions of every shared alias.
For component `i`, let `Iᵢ(vᵢ)` be its invariant, `Tᵢ(a, vᵢ, vᵢ')` its
relation for action `a`, and `Cᵢ` its assumed transition contract. A component
may itself be a joint contract for a mutually dependent group. Let `J` carry
cross-component lifetimes, authority, alias links and interpreter requirements,
and let `A` retain the external assumptions. At stable boundaries define

`G(W, χ, ρ) ≜ ∃ v₁ … vₙ. Join_χ(W; v₁ … vₙ; ρ) ∧ J ∧ A ∧ ∧ᵢ Iᵢ(vᵢ)`.

For each permitted lifecycle action `a`—entry, branch settlement or close—
assume the following laws for **all** worlds and intermediate states covered
by the contracts, rather than for one selected example:

1. **Coverage and subject.** `χ` covers the actual relevant support, and all
   local contracts, policy evidence, views and transitions refer to the same
   authenticated subject and current policy. Unresolved outside dependencies
   occur in `A`. Every concrete action transition to which the resulting
   contract applies has a finite decomposition into the stated local or joint
   transitions; intermediate states are covered by the stage invariant below.
2. **Local preservation.** Each `Cᵢ`, under its stated rely and the stage
   invariant, establishes its postcondition for every admitted `Tᵢ` transition.
   Its outcome includes its actual changed authority, references, obligations
   and observations. No local law assumes that another component is unchanged
   unless that assumption is explicitly checked.
3. **Joint and interference preservation.** A supplied joint witness proves
   that the transition schedule makes each local rely true at its use, and
   that each intermediate step preserves the other components' required
   invariants, alias relations and lifetimes or updates them according to a
   shared protocol. It also establishes the appropriate stage invariant between
   steps and reconstructs `Join`, `J` and the residual external assumptions
   `A'` at the stable boundary. This includes a valid owner-completion order;
   if no such sequential decomposition is valid, a joint transition contract
   is needed instead.
4. **Lifecycle and observations.** The combined action's stage and final
   relations establish the entry, return or close obligations above, including
   `χt`, `χb` and `ρ` at entry and `χ'` and `χout` at settlement. The ordered
   observations of local and joint transitions account for the actual action's
   observations, including effects and requests. Residual witnesses and
   policy state refer to those same outputs, and the unchanged outside frame is
   limited to the authority and references the contract actually protects.

Under these assumptions, define the candidate composite contract `Cχ` to admit
exactly the action transitions covered by the decomposition. For any covered
`W` satisfying `G`, each admitted transition satisfies its action-specific
postcondition and produces the residual invariant required by `Cχ` and the
residual policy. The derivation is induction over the *given finite
composition*: apply the local law at each stage, use the joint witness to
establish the next stage's relies and links, then use the final reconstruction
law. For a finite execution of such actions, a second induction threads the
residual contract and policy through each actual transition. If a supplied
execution reaches finish and the initial policy and demand tracking establish
that its use trace is accepted, the same trace is accepted for this composite
contract. Neither induction supplies an entry, a return, a close, or a finished
execution; those are separately admitted actual transitions.

The joint premise cannot be replaced by the collection of local laws. For
example, an owner `B` may have a locally valid close action whose rely requires
owner `A` to be live; `A` can have a locally valid close action with no knowledge
of `B`. Both local witnesses hold in isolation. A schedule closing `A` before
`B` violates `B`'s rely and cannot be linked merely because both witnesses
exist. A suitable order can repair this particular case, but only when it
matches the actual structural close order and preserves every other dependency.
Cycles or incompatible orders require a genuine joint protocol or rejection.

## Parametric and trusted boundaries

At generic definition time a rule may retain `S` as a requirement; it need not
know the later concrete capture. At instantiation or selection, specialization
must substitute types, identities, alias constraints, effect instances, open
ports and witnesses consistently. No separation fact may be inferred merely
because two parameters have different names. An unknown higher-order callee,
open dependency or imported summary needs a sound contract or an explicit
remaining obligation. Failing to prove such a premise may reject a safe program;
it does not establish that the program is unsafe.

An interface implementation could carry or name evidence, but a declaration
alone does not establish a semantic law about arbitrary code or external
resources. The design still needs a language-owned judgment, an authenticated
contract or trusted primitive, and a sound method to compose and apply it to
actual captures. Whether contracts are syntactic, verified, trusted, or a
mixture is an unresolved design choice. This note provides the obligations
against which those choices can be evaluated; it proves no compiler algorithm,
Ash-machine simulation, or general witness soundness theorem.
