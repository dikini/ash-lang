# Explicit linear access tokens: evaluation and implementation boundary

This experiment belongs to [DN-0063](../DN-0063-resources-through-typed-capabilities-and-handlers.md)
and the [common typing investigation](common-typing-judgments.md#explicit-token-comparison).
The user requested Lean evaluation and step 4 implementation on 2026-11-12.
The [initial CP-0032 slice](../../proposals/CP-0032-row-indexed-handler-contexts.md#authorized-initial-nominal-usage-slice)
bounds product work. Neither this record nor the experiment defines current Ash.

## Question and comparison

Can ordinary nonduplicable state values express sequential access, early close,
pending completion and repeated entry without an ambient phase transformer or
a compiler-recognized token/resource family?

Compare bare linear state threading with a protocol whose ready-to-close state
accounts for completion. Success means deriving no duplicated authority,
no access after close, no stranded completion and admitted one-shot/discard/
finite repeated-entry paths from concrete transitions. A close rule that simply
assumes a safe outside frame would not answer the question.

Retain the models as evidence for this bounded protocol and the demand algebra
used by the initial implementation. Do not promote them into a whole-language
calculus or silently extend their primitive contracts to arbitrary FFI. Discard
or revise the encoding if its pending-state invariant cannot be realized by
the chosen general types and checked library operations.

## What the protocol establishes

[ExplicitTokenProtocol](ExplicitTokenProtocol.lean) represents Owner and Access
as successive states of one authority. An outstanding completion changes the
pending index. Arming produces the obligation and increments that index;
settling consumes the obligation and restores the preceding state. Close
consumes only zero-pending Owner. It does not scan the outside frame or ask a
Boolean close-safety oracle.

`step_preserves` and `trace_preserves` derive authority/completion accounting
from the actual transitions. `ready_has_no_stranded_completion` and
`close_frame_settled` then derive that a ready owner has no outstanding
completion even in the remaining frame. `stale_read_rejected` derives failure
to read from absence of Access, rather than consulting retirement history at
the operation. An inert independently stored View can remain after close.

That last policy differs from the common Psi candidate's stronger prohibition
on moving stale values. The model proves no authorized referent access, not
equivalence of the two policies. Real closure invocation/projection may itself
need live backing and is not covered by an inert View representation.

## Agreement with the usage implementation

[ExplicitTokenDemand](ExplicitTokenDemand.lean) formalizes the same bounded
demand algebra selected for the product checker. Sequence adds demands;
alternative branches take minimum/maximum demands. Counts saturate at two,
since linear/affine checks distinguish zero, one and more-than-one uses.
`check_exact` proves acceptance exactly when every normal syntactic path obeys
the selected linear, affine or unrestricted permission. Its endpoint proof
also shows that the bounds are realized by paths, rather than assumed sound.

`FieldSafe` checks that declared permissions are supported by retained fields.
`checked_field_demands` and `checked_token_packet_used_once` connect that check
to actual path demand. This matches the initial product's fixed declaration
contract: an unrestricted nominal wrapping a linear field rejects. It does
not silently infer a different nominal qualifier. Structural product values
derive their permissions from their fields.

The protocol's finite packet rules also reject restricted capture into a
reusable closure. The initial product follows that conservative policy; it
does not infer a restricted closure type. Function argument usage remains
independent of code-value usage.

This establishes the intended algebraic agreement. It is not a verified
extraction of the Rust checker, a proof of its complete Core traversal or a
source-to-Core simulation. Connected tests and independent validation must
check those implementation consumers.

## Ordinary type representation

The protocol suggests ordinary opaque nominal states with schematic signatures
like these. `S` is a scope identity; `P` is an unrestricted type-level pending
index; `Ready` and `Pending<P>` are index types. This table describes a candidate
library contract, not executable source or an implemented fresh-scope binder.

| Transition | Candidate value type |
| --- | --- |
| Lend | `Owner<S,P> -> Access<S,P>` |
| Read | `(View<S>, Access<S,P>) -> (Access<S,P>, Data)` |
| Recover | `Access<S,P> -> Owner<S,P>` |
| Arm | `Owner<S,P> -> (Owner<S,Pending<P>>, Completion<S>)` |
| Settle | `(Owner<S,Pending<P>>, Completion<S>) -> Owner<S,P>` |
| Close | `Owner<S,Ready> -> Unit` |

Owner, Access and Completion values are linear; View is unrestricted. The
unary pending count constrains readiness without making the state values
themselves type arguments. Same-scope Completion values are fungible in this
model: it proves no action identity or LIFO discharge requirement. The model
records a read event without a result payload; the candidate `Data` output's
value and support contract are outside this proof.

The initial nominal-use implementation can check consuming use
and explicit successor flow with concrete states. It does not establish fresh
scope identity or prove that an implementation of these signatures realizes
the model transitions. The abstract representation and primitive contracts
must supply that bridge. This leaves type-level state indices distinct from
value lifetime validity, which still needs its lexical-scope foundation.

## One-shot, discard and repeated entry

[ExplicitTokenControl](ExplicitTokenControl.lean) projects concrete token traces
into the existing [GenericMode](GenericMode.lean) model, reusing its completed
trace shapes. `one_shot_reads_then_closes` and `discard_without_resume` give
inhabited move/close paths. `retained_reads_then_closes` covers every finite
number of sequential read/recover cycles followed by settlement; the receiver
returns ready authority after each cycle. `moved_receiver_cannot_replay` and
`outstanding_completion_cannot_finish` provide negative cases.

This is consuming state succession, not owning stack duplication, rollback,
concurrent replay or automatic lending for every resource. A replay branch
transferring authority to its answer must declare a different residual state
unless its implementation can restore the original contract.

## Realization and remaining work

The model operations are ideal successful sequential primitives. Their token
constructors, pending index and representation invariant are not obtained just
by declaring an Ash nominal with a suggestive name. A linear wrapper around
unrestricted Address proves use of the wrapper; it does not prove unique native
ownership, acquisition freshness, release isolation or the pending invariant.
Those require checked producers or explicit primitive assumptions.

The product [callback fixture](../../../tests/fixtures/value-usage/state.ash)
stores an ordinary `Bool -> Int` function in opaque linear state. It invokes
that function through an interface operation, returns the successor state and
runs method work after the callback returns. The
[source checks](../../../tests/value_usage.rs) separately exercise ordinary
Owner/Access succession. These establish the admitted use-typing path, not
freshness, the pending-completion protocol or native resource ownership.

The first product slice therefore establishes general nominal use restrictions
and explicit successor flow, not full native resource soundness. General lexical
support, qualified captures, suspended/failed completion and compiler/runtime
correspondence remain open. Existing implicit capture/custom providers must be
excluded from its supported boundary until general rules justify them.

Verification receipts and independent-review findings belong in
[TASK-0065](../../tasks/TASK-0065-effects-through-ordinary-interface-composition.md).
