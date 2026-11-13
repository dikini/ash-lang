# Captured support through replay

Related: [completed product traces](completed-product-traces.md), the
[replay witness obligations](lifecycle-witness-obligations.md), the
[generic witness calculus](generic-witness-calculus.md), and
[DN-0064: Logical account of Ash effects](../DN-0064-logical-account-of-ash-effects.md).

This is an exploratory lifecycle for the proposed continuation model, not a
rule of current Ash. Current Ash checks a structural resume capability as a
one-shot resource; see the [current handler and resume rules](../../../spec/static-semantics.md#effects).
The question is whether a single account of captured support can describe both
a move and retained replay, including an owner temporarily transferred to the
running branch. Compare the cases by authority, reference validity, branch
freshness, return and outside-frame obligations, not merely by equality of a
holder map.

## Support and worlds

Let a world `W` include live authority, the ownership and access relations for
resources, references and their validity, interpreter context, and control
identities. A captured support `χ` describes all obligations needed to run and
close the captured continuation in that world. It can contain resources, access
rights, cleanup actions and references between them, including references to
outside resources. It must account for aliases and the scope and lifetime of
each permission. It is a description indexed by its actual world, not a claim
that an interface type alone determines the captured resources. `Valid(W, χ)`
means the chosen representation satisfies these obligations; its concrete
definition is a model obligation.

A support is not necessarily a list of independent owners. For example, two
references may alias one owner, a resource may depend on another for cleanup,
and a resource can be reachable from both captured and outside code. Replay
must preserve the corresponding access and lifetime rules. A copying instance
needs a correspondence from source identities and references to the fresh
branch graph, preserving internal aliasing; copying each occurrence separately
would not suffice. A sharing instance needs a coherent nonexclusive access
protocol. A single exclusive-holder map cannot represent that protocol.

The recorded support and the authoritative runtime state must agree. Captures
and branches require fresh control identities even if their supports are empty.
Fresh branch identities alone do not imply fresh owners, references or access
permissions; those are separate obligations when an operation allocates them.
A capture must not be retired while live aliases can still use its authority.

## Entry, execution and return

Write an abstract admitted entry as

```
Enter_m(c, χ, W; b, χt, χb, ρ, W1)
```

where `m` is a use mode, `c` is the capture, `b` is a fresh running branch,
`χt` describes any residual template support, `χb` describes branch support,
and `ρ` relates their identities and permissions to the original support. The
relation is not defined by the spelling of `m`: a model must supply its actual
transition and prove it meets the contract. It does not assert that an entry
is available or that the branch can finish.

For a **move**, entry consumes the replay authority of `c` and moves or
otherwise accounts for the required support in the branch. There is no
replayable residual template. A completed branch may return authority to the
caller or transfer it into its result; these outcomes must be accounted for
by output support `χout` rather than silently discarded. The saved clause can
still have administrative work after the capability has been consumed.

For **retained** replay, entry reserves the capability for a later use. One
valid sequential instance temporarily moves the original exclusive authority
into the branch: while it runs the template is suspended and cannot be replayed
again. On return, settlement restores a valid template. A different instance
may create a fresh independent branch while keeping a usable template; this
requires an operation and proof for the actual captured resources and their
aliases. Yet another instance may share resources under an access protocol.
Retained replay alone does not imply copying, rollback, concurrent entry, or
unchanged owner state.

Represent a completed branch and settlement as a relation

```
Return_m(c, b, χt, χb, ρ, W2; χ', χout, W3)
```

with explicit branch outcome and observations in the instantiated relation.
For a retained return, the residual invariant and witnesses for `χ'` must
justify each subsequently admitted use or close, if any, under the residual
policy; this does not require `χ'` to be identical to `χ` or prove that an
operation is available. A finish-only residual must separately account for
any remaining obligations.
For a moved return, there is no restored replayable template. In both cases
`χout` accounts for obligations and references transferred to the result or
caller. If returned references still depend on template resources, either their
lifetimes and access remain valid through later close or the return/close must
be rejected, delay retirement, or transfer sufficient authority. Merely keeping
the owner identity live at the instant of return is not enough.

Branch evaluation is a separate relation between `W1` and `W2`, with its own
outcome and ordered effects. Entry and return safety do not imply that this
relation terminates, delivers an answer, or preserves support. A proof of a
completed path must supply the branch run and show that it maintains the rely
conditions needed by settlement. A witness that establishes safety for every
admitted transition is different from one that establishes the existence of a
transition for each world satisfying its rely.

## Frame and close

Each operation must state a footprint or a protected frame relation, and
preserve unrelated authority, identities and references. That frame does not
require every external state component to be unchanged: an authorized branch or
cleanup can perform observable effects on outside state. Its effect permission,
interpreter context and ordered observations need their own accounting.
Conversely, framing an outside owner does not make an outside alias safe if
its target was moved or retired. Access and lifetime conditions cover that
boundary.

After a retained return, `Close(c, χ', W3; W4, log)` consumes or transfers the
remaining obligations according to the close contract, records cleanup
observations and leaves no unjustified authority or live dangling reference.
Close may have multiple microsteps, suspend, and resume. A path that only
summarizes an admitted completed micro-run atomically is not a proof of that
interactive behavior. A close contract must identify how outputs and aliases
are handled, how the cleanup interpreter is selected at each request, and how
failure or noncompletion affects obligations. No universal automatic close
operation is assumed.

## Checked transfer instance

[GenericReplayLifecycle.lean](GenericReplayLifecycle.lean) instantiates just an
exclusive-holder fragment. Its world has two owners in capture `5`, an outside
owner, and two aliases of the first captured owner. Entry transfers both owners
to branch `7`; retained return transfers them back, whereas moved return
transfers them outside. Both preserve the outside owner's holder and the weak
property that every reference points to some live owner. General lemmas show
that uniform holder relocation preserves this weak liveness property and frames
every owner not held by its source. A separate checked toy access predicate
requires that the referenced owner be held by the template; it holds initially
and fails during lending even though reference liveness still holds.

This comparison demonstrates temporary owner movement and two different return
outcomes without duplicating an owner. It does not implement the abstract
relations above, establish branch freshness, enforce capability consumption,
model actual result transfer, or prove access or lifetime safety. It also does
not exercise copying or sharing. In particular, preserving a reference's target
and live owner does not establish permission to use that reference while the
owner is in another principal. The generic obligations above remain requirements
for a richer model, not consequences of this small instance.

[GenericLifecycleTransferLaws.lean](GenericLifecycleTransferLaws.lean) proves
the corresponding conditional law for arbitrary owner and reference types:
if the initial references are live, and a branch preserves that property,
the reference map, and all initially outside-held owners, then a return to the
capture followed by transfer outside keeps those properties. A partial
function gives each owner at most one holder by construction. This is a law
of the exclusive-holder instance, not a proof of the branch premises, fresh
identities, sharing, or access and lifetime safety. A further theorem tracks
every initially captured owner to the outside holder if the branch returns
each one still branch-held. Without that premise, weak reference liveness
does not prevent an unreferenced captured owner from disappearing.

[GenericLifecycleProductExample.lean](GenericLifecycleProductExample.lean)
constructs a guarded product path that enters the same two-owner branch,
returns, closes and finishes. The close transfers the owners to the outside
holder and establishes that no owner remains held by the capture. The result
keeps the other owner's holder and the weak reference-liveness condition. Its
branch is an identity step, its effect log is one opaque event, and the
outside holder has no modeled identity or acceptance obligation. It does not
authenticate capture identity: the product subject's capture is unit-valued,
while the holder transition hard-codes capture `5`. It does not prove cleanup
completion or safe reference access. The general transfer law
and this concrete product path are separate results; neither establishes
generic phase-indexed product preservation.

Retain the example while it compiles with warnings denied and distinguishes
these two return outcomes. From `docs/design/retained-control`:

```sh
lean -DwarningAsError=true -R ../effects-logic ../effects-logic/GenericReplayLifecycle.lean
```

For the dependent experiments, first compile the shared modules using the
[machine invariant evidence block](machine-invariant-bridges.md#5-evidence-and-retention)
in the same shell, and then run:

```sh
LEAN_PATH="$ash_proof_dir" lean -DwarningAsError=true -R ../effects-logic -o "$ash_proof_dir/GenericReplayLifecycle.olean" ../effects-logic/GenericReplayLifecycle.lean
for ash_module in GenericLifecycleTransferLaws GenericLifecycleProductExample; do
    LEAN_PATH="$ash_proof_dir" lean -DwarningAsError=true -R ../effects-logic "../effects-logic/$ash_module.lean"
done
```
