# Speculative effect interfaces and continuation witnesses

Related: [DN-0064: Logical account of Ash effects](../DN-0064-logical-account-of-ash-effects.md),
[DN-0059: subject-indexed proposition facts](../DN-0059-compositional-contracts-and-evidence.md#subject-indexed-proposition-facts),
[continuation multiplicity](multiplicity-and-witnesses.md),
[replay support and interpreter contexts](replay-support-and-interpreters.md), and
the [effect-interface elaboration exploration](../effects-resources/effect-interface-elaboration-proposal.md).

These are hypothetical Ash-shaped examples, not complete programs accepted by
current Ash. Current Ash declares effects separately from interfaces and gives
an ordinary handler a structural, nonescaping, once-consumed continuation
capability. The current compiler rejects a second `resume` for that capability.
Subject-indexed facts, the explicit continuation type and primitives, and
retained multi-shot use below are exploratory. The examples expose checking
obligations without selecting fact-registration syntax or a compiler design.

## Facts and the subject of an interface

The current direction treats a witness as a proposition fact about an
identified compiler-known subject, as described in
[DN-0059](../DN-0059-compositional-contracts-and-evidence.md#subject-indexed-proposition-facts).
A fact such as `P(subject) = true` carries no methods or runtime payload. Its
meaning and the contracts used by a compiler rule belong to the compiler.
How a user establishes an admissible fact remains open; a declaration cannot
certify its own law. The compiler may derive facts under defined rules.

An effect interface is a subject-indexed evidence requirement. For a
hypothetical `Ask<E>` with `E` as its effect subject, an additional proposed
effect contract could require every implementation realizing that effect to
satisfy `Ask<E>` and its stated facts and requirements. That requirement does
not follow from declaring the interface or from reversing its witness
implication. A parameterless `interface Ask { ask : Unit -> Int }`
does not identify such a subject. Its ordinary method type contributes a
function implication; it does not itself denote an effect, delimit a
continuation or select an implementing handler. Handler operations must come
from the effect interface under an explicit control and selection rule.

The worked example uses another possible indexing: `Choose<H>`, where `H`
is the implementation-object type. Both implementations serve one fixed exact
effect identity `E`; choosing a handler value does not create a different
effect. The association of `E` with a selected implementation and its operation
is an explicit assumption of this sketch. Whether the eventual interface
should be indexed by the effect, the implementation object, or both remains
open. Neither ordinary interface resolution nor the operation's bare function
type supplies that association or the control behavior.

## Assumptions of the sketch

The hypothetical checker understands a nonescaping capability
`Continuation<Q, A>`, with reply type `Q` and handler answer type `A`. It is
an explicit compiler-controlled capability, not an ordinary duplicable arrow.
Each capture has an authenticated subject identity and one authoritative use
state. If aliases are admitted, they share that state and budget. Its type
arguments alone do not describe the actual captured support.

Fix the compiler-known effect subject `E` with operation
`E.pick : Unit -> Bool`. For this sketch, the compiler-defined proposition
`core.implements_choice(H, E)` states that `H` is an admitted
implementation-object type for that effect API. Use the following hypothetical
interface witness, fixing the answer to `Int`:

```ash
interface Choose<H>
    witnesses core.implements_choice(H, E) is true {
    choose : (H, Unit, Continuation<Bool, Int>) -> Int
}
```

`H` is the proposition's subject; `E` is its fixed effect parameter. Once the
applicable `Choose<OnceChoice>` or `Choose<ManyChoice>` implementation evidence
and any prerequisites are established, the interface implication yields
`core.implements_choice(OnceChoice, E) = true` or
`core.implements_choice(ManyChoice, E) = true`, respectively. The converse
does not hold. The example assumes acceptance of both monomorphic
implementations below; their fact validity is still conditional on a future
validation rule, not proved by the annotations.

The first method argument is a runtime object of type `H`. Assume this
additional compiler mapping: a request for fixed `E.pick` selects a handler
object `h : H` and applicable `Choose<H>` evidence, delimits the `Bool`-reply,
`Int`-answer continuation `k`, and invokes that implementation's
`choose(h, (), k)`. Its result is the handler's `Int` answer; the stated
capability contracts govern `k`. The common fact is a required static premise
for this mapping, not an algorithm for dynamically selecting `h`. The mapping
is proposed,
not a consequence of the bare method type or ordinary interface resolution.
This fixed-answer sketch does not solve source answer polymorphism.

A type-level fact would apply to a runtime object only under a defined
propagation rule. Here the use policies are attached directly to distinct
operation subjects `op_once` and `op_many`. These schematic names refer to
compiler-assigned identities of the corresponding `choose` bodies below,
not runtime variables. The hypothetical implementation witness clauses below
illustrate one way to supply the separate facts; the table records their
consequences rather than additional fact-registration syntax:

| Operation subject | Proposition fact | Permitted traces `P` |
| --- | --- | --- |
| `op_once` | `core.at_most_once(op_once) = true` | `RF` or `DF` |
| `op_many` | `core.sequential_retained(op_many) = true` | `R^n D F` |

`R` is one completed resumption, `D` explicitly closes the live capture, and
`F` finishes the clause; `n` is any finite nonnegative count. In the once
policy, `R` transfers and consumes the capture; `D` closes it without resuming.
At most one resumption includes zero, but zero does not waive completion:
this example requires `D` on that path.
In the retained policy, each `R` returns with the template available, and a
final `D` consumes it. These completion choices are explicit assumptions,
not consequences of a missing witness or defaults selected for Ash.

The checker derives an upper bound `U` on the body's actual use traces and
checks `U subset-of P`. It also checks support for the actual capture. Use
the earlier conservative guarded contract here: support must cover every
trace permitted by `P`, not only the traces exercised by this example. A
future rule could investigate a narrower demand-based contract, but must state
that change. Permission alone proves neither the body's demand nor support;
a policy allowing many resumptions does not require a body to resume twice.

The retained contract covers entry, branch execution and settlement, and
re-establishes the linked replay-and-close obligations for the actual residual
support after each successful replay. Final close consumes the retained
template and its completion obligation. This permits induction over finite
successful sequential replays under those premises. It does not establish
termination, overlapping branches, rollback, or automatic copying of resources.
Closing can have effects and is not automatically logical weakening.

For the positive examples, assume only an immutable integer and the required
control and handler frames are captured, with no live user resource, escaped
reference or additional modeled effect. Assume the checker can establish the
complete capture's support for the selected policy, preserve the applicable
nearest-handler and deep-resumption behavior, and admit all construction and
cleanup. As in the earlier sketch, allocation and internal capacity are
abstracted from rather than proved absent. Current source arrows include the
default allocation requirement even with an empty written row.

## Two implementations for the same effect

The following distinct nominal implementation-object types avoid overlapping
implementations of one complete interface application:

```ash
newtype OnceChoice = OnceChoice(Unit)
newtype ManyChoice = ManyChoice(Unit)

impl Choose<OnceChoice>
    witnesses core.at_most_once(op_once) is true {
    choose (handler, ignored, k) = core.resume_once(k, true)
}

impl Choose<ManyChoice>
    witnesses core.sequential_retained(op_many) is true {
    choose (handler, ignored, k) = {
        let yes = core.resume_retained(k, true)
        let no = core.resume_retained(k, false)
        let _ = core.close_capture(k)
        yes + no
    }
}
```

The first `choose` body supplies `op_once`; the second supplies `op_many`.
The `core` operations are hypothetical compiler primitives with the capability
contracts above. They are not methods carried by a witness and cannot be
implemented by arbitrary ordinary calls. No hook mechanism is used here.

At one delimited request for `E`, let the saved remainder have the following
shape; this is a control sketch, not an ordinary function representation:

```text
prefix: n := 10
request E.pick(())
remainder(reply): if reply then n else n + 1
```

A separately supplied value fact could contribute one support premise:

```text
witness core.immutable_value(n) is true
```

This illustrative declaration requires admissible justification for every
runtime instance admitted for the static binding `n`. Under a compiler rule
that uses this predicate, it establishes only that component's immutability.
Storage and lifetime, other captured values, control frames, replay
preservation and close still need their own premises. It does not establish
that every capture supports replay.

With a `OnceChoice` object selected for that request, the operation resumes
once with `true`, obtains `10`, and returns it. Its demand is `U = {RF}`,
which fits the stated once policy. With a `ManyChoice` object selected for the
same effect, the two replays return `10` and `11`, close consumes the retained
template, and the operation returns `21`. Its demand is `U = {RRDF}`, which
fits the retained policy. Both demands must be checked from the bodies, not
accepted from a user-written claim about them.

These operation facts concern different subjects. The common `Choose<H>`
declaration above imposes no uniform multiplicity fact. If it also witnessed
a multiplicity property `P(H) = true`, every accepted implementation would
have to satisfy that statement for its `H`; a conflicting
`P(ManyChoice) = false` could not
override it. A fact about `op_many` is about another subject and can affect
that requirement only through a defined relationship. A fact about a static
handler parameter must hold for all runtime objects admitted for it, not just
the object chosen on one execution.

This conditional acceptance establishes neither a general handler-installation
rule nor support for every capture. Separate checking still needs a way to
propagate capture requirements and discharge them at actual requests.

## Rejection: contradictory facts for the same subject

Once the `Choose<ManyChoice>` evidence is established, the common interface
witness implies `core.implements_choice(ManyChoice, E) = true`. If a separate
source supplies `core.implements_choice(ManyChoice, E) = false`, the compiler
rejects the disagreement on the same subject and instantiated property. The
direct fact cannot override the interface consequence. The different
`op_once` and `op_many` policy subjects above create no such contradiction.

## Rejection: two resumes under an at-most-once policy

Replace only the `OnceChoice` body with:

```ash
impl Choose<OnceChoice>
    witnesses core.at_most_once(op_once) is true {
    choose (handler, ignored, k) = {
        let yes = core.resume_once(k, true)
        let no = core.resume_once(k, false)  // reject: k was consumed
        yes + no
    }
}
```

The demand contains two sequential resumptions and fails the once policy;
the first call has also consumed the capability. This is a policy and usage
failure even if the captured data could physically support replay. Support
evidence cannot override the selected operation's restriction. The candidate
is a replacement in a separate program, not an overlapping implementation.

## Rejection: permitted replay with unsupported capture

Suppose an external primitive gives `UniquePermit` an irreversible,
single-consumption contract. The permit cannot be copied, recreated, rolled
back or returned live after consumption. Select the `ManyChoice` operation
for this request instead:

```text
prefix: permit := acquire_unique_permit()
request E.pick(())
remainder(reply): consume_once(permit, reply); return 0
```

The permit is live in the captured remainder. After the first replay returns,
its contract supplies no permit for a second replay. The operation's retained
policy and a body satisfying `U subset-of P` do not establish support for
this capture. Under the conservative compiler check assumed here, admission
fails when that support cannot be established. Unknown support is not a
proof that the capture is intrinsically unreplayable; it is an undischarged
requirement.

The permit operations also need admitted effect and lifetime contracts. Even
if their rows fit, that alone does not restore a consumed permit. A different
exclusive resource with an established lending or restoration contract might
support sequential replay. Merely writing a positive witness for a wrapper
around this unsupported capture does not establish that relationship.

## Bounded Lean audit

[SubjectFactAudit.lean](SubjectFactAudit.lean) checks a small subject-indexed
fact model. It proves soundness of its derivations assuming valid input facts
and rules, and gives countermodels for an unmet generic prerequisite, the
converse from a property to interface evidence, and replay permission without
capture support. Its canonical identity resolution is assumed. Its retained
replay model checks a fixed reply and initial world; close is pure, total and
world-preserving.

[WorkedChoiceExample.lean](WorkedChoiceExample.lean) separately checks the
`true` and `false` replies, results `10` and `11`, result `21`, and rejection
of finish without close in a resource-free interpreter. It does not prove that
Ash elaborates the example to that interpreter. Neither model establishes a
compiler admission algorithm, fact validation, general cleanup, metadata
erasure, or an Ash simulation.

To check the two modules with the pinned Lean toolchain, from
`docs/design/retained-control` run:

```sh
set -e
ash_audit_dir=$(mktemp -d)
LEAN_PATH="$ash_audit_dir" lean -DwarningAsError=true -R ../effects-logic \
    -o "$ash_audit_dir/GenericMode.olean" ../effects-logic/GenericMode.lean
LEAN_PATH="$ash_audit_dir" lean -DwarningAsError=true -R ../effects-logic \
    -o "$ash_audit_dir/GenericRegularPolicy.olean" \
    ../effects-logic/GenericRegularPolicy.lean
LEAN_PATH="$ash_audit_dir" lean -DwarningAsError=true -R ../effects-logic \
    -o "$ash_audit_dir/MultiShotWitness.olean" \
    ../effects-logic/MultiShotWitness.lean
LEAN_PATH="$ash_audit_dir" lean -DwarningAsError=true -R ../effects-logic \
    ../effects-logic/SubjectFactAudit.lean
LEAN_PATH="$ash_audit_dir" lean -DwarningAsError=true -R ../effects-logic \
    ../effects-logic/WorkedChoiceExample.lean
```

## Earlier alternative and remaining questions

The earlier version packaged replay and close as methods of `ReplayClose`
and split caller-facing `Choose` from `HandleChoose` using `handles`
metadata. That was a method-bearing witness alternative, not current Ash.
The current direction separates proposition facts from operations and takes
handler operations from the effect interface; it does not retain those extra
interfaces as required machinery. The older
[manual CPS exploration](../effects-resources/effect-interface-elaboration-proposal.md)
remains bounded composition evidence for its ordinary function examples.

Stable static subjects and proposition metadata are intended to erase by
default, without runtime witness tables. The runtime must still implement
selection, captured control, use state, replay, settlement and close; erasing
metadata does not erase those operations. Actual erasure, fact validity and
registration, generic capture requirements, effect/handler association,
answer polymorphism, and general effectful replay remain open. These examples
are conditional design cases, not a soundness or completeness proof, an Ash
implementation, or evidence that arbitrary user assertions are verified.
