# DN-0086: Methodless interfaces

- ID: `DN-0086`
- Status: exploring
- Related: [DN-0069](DN-0069-interface-level-prerequisites.md),
  [DN-0074](DN-0074-algebraic-indices-laws-and-program-calculation.md),
  [DN-0081](DN-0081-stage-0-laws-and-contracts.md),
  [DN-0085](DN-0085-standard-library-abstractions.md)

> This design note is informative. The specification defines current Ash.

## Question

Can an interface contribute a constraint or law guarantee without contributing
any methods? Which rules prevent a methodless interface from establishing
itself, turning a marker into a proof, or applying a law to the wrong operation?

## Context

Current Ash requires at least one method per interface. Evidence selection
already works on complete interface applications with their own identities,
prerequisites, and determination rules. Core lowering then flattens the
methods of the selected requirements into runtime arguments. The minimum
method count makes these two stages coincide for an isolated requirement
today. Allowing zero methods makes the distinction visible.
[Interface checking](../../spec/static-semantics.md#interfaces-and-constrained-schemes) ·
[Evidence selection](../../spec/static-semantics.md#constraint-satisfaction-and-checked-evidence) ·
[Evidence lowering](../../spec/elaboration.md#interface-evidence-lowering)

Two library uses motivate the change. A marker can express explicit opt-in
membership in a relation. An abelian-group interface can require a law about
the operation already supplied by a group interface. In the second case the
law concerns the actual selected group operation. DN-0081 describes the law
work separately from the evidence rules for ordinary interfaces.
[DN-0081](DN-0081-stage-0-laws-and-contracts.md#function-and-interface-obligations)

## Constraints

- Select each complete requirement and discharge its prerequisites before
  admitting a call. A zero-method requirement supplies zero runtime method
  arguments. Methods from its implied interfaces keep their ordinary
  positions.
- Apply kind, ownership, coherence, determination, and scope rules to
  methodless evidence. Value construction, conversion, and lexical support
  continue to follow their own judgments.
- Require independent justification for each law guarantee. Bind the
  justification to the exact operation, instantiation, and prerequisite
  evidence on which it depends. Preserve checked or assumed status through
  publication and verified reuse.
  [DN-0074](DN-0074-algebraic-indices-laws-and-program-calculation.md#laws-and-observations) ·
  [Assumptions and publication](DN-0081-stage-0-laws-and-contracts.md#assumptions-and-publication)

## Candidate directions

### Ordinary methodless interfaces

Allow an interface to declare zero methods. Check an implementation against
the complete interface declaration, including implied applications. An empty
`impl` can establish the marker when the other admission rules hold. A call
requiring the marker must select an abstract, scoped, or concrete witness
under the ordinary rules. A methodless interface remains nominal even when
two such interfaces have identical implications. Its type parameters can
participate in determination using the same fixed snapshot, complete
application, and conflict rules as any other interface.

The soundness argument is about derivations. Treat each marker application as
a named goal. An explicit premise or a selected implementation with
established prerequisites can discharge that goal. The cardinality of the
method list is irrelevant to that judgment. Keep the existing acyclic
implication graph, decreasing generic prerequisites, and active-goal cycle
check for recursive selection. For example, an implementation of `A<Bool>`
that implies `B<Bool>` cannot be admitted using a `B<Bool>` implementation
whose only path requires the pending `A<Bool>`.
[DN-0069](DN-0069-interface-level-prerequisites.md#cycle-rule) ·
[Implementation admission](../../spec/static-semantics.md#implementations)

A methodless `with` can supply marker evidence if it satisfies the existing
active local nominal rule and checks its implied applications before opening
the scope. It grants the marker only within that lexical evidence scope. Keep
the existing rules for which facts can survive in checked closures and
summaries. In particular, keep the capture and support of any selected
implied methods even when the marker's own method sequence is empty. Require
at least one operation-bearing method of an interface used to back an effect.
The semantics of an effect with no operations are a separate design question.
[Scoped exact evidence](../../spec/static-semantics.md#scoped-exact-evidence) ·
[Interface-backed effects](../../spec/static-semantics.md#local-interface-backed-requests-and-handlers)

A separate declaration for marker predicates would duplicate selection and
import rules unless markers need a different source of authority. An
implication bundle could abbreviate requirements, but a bundle alone lacks
the explicit membership decision of a nominal marker. The examples here
favor extending the existing interface judgment.

### Law-only interfaces

An abelian-group interface can imply `Group<A>` and require commutativity of
that group's `combine`. This needs a way to name the implied method in a law
and to carry its guarantee with the evidence. A plain marker with the same
name supplies only the named constraint and the independently checked group
requirement. Its name gives the checker no proposition about `combine`.

Current Ash may select an implied witness in the caller's scope. A law
proved against the witness visible when an implementation was checked can
be false for the witness a caller later selects. A law about a generic method
has the same dependency if a change in its selected prerequisites changes
the operation. Matching the interface and type arguments alone is
insufficient. Equally spelled methods, separate implementations, and
different prerequisite selections need independent correspondence with the
checked guarantee.
[Scope and implied evidence](DN-0069-interface-level-prerequisites.md#checking-and-evidence) ·
[Exact law specialization](DN-0081-stage-0-laws-and-contracts.md#logic-and-total-operations)

Prefer resolving each law operand to a complete slot in the deduplicated
requirement product, together with the method identity and its type arguments.
At a concrete use, check that the proved operation matches the selected
witness, instantiation, and ordered prerequisite evidence for that slot.
At an abstract use, the guarantee refers to the same abstract slot that
supplies the operation. Forwarding a constrained call must preserve that
mapping, including when a direct requirement and several implications reach
one slot. Check the guarantee after ordinary selection. A mismatch rejects the
call without a retry with different evidence. Apply the same check in each
nested implementation prerequisite product. A selected implementation can
consume the law of a prerequisite even when the caller's written requirements
mention only the outer interface.

Compare a second design that carries the proved witness and uses it for
every matching requirement in the product. Direct and implied paths would
have to agree on that witness, with disagreement rejected deterministically.
Any change to ordinary visibility or coherence would need its own rule.

Exclude the pending guarantee and claims derived from it from the premises
used to establish it. Follow proof dependencies through specialized
contracts and named proofs as well as direct law uses. For example, a helper
whose postcondition relies on an abstract guarantee cannot discharge that
guarantee by instantiating the helper with the pending evidence. A checked
operation's definition can be available to the proof independently of the
operation's pending law. When a generic derivation uses a law from a formal
requirement, specialization inherits the actual premises' assumption
identities and trust status transitively. A checked derivation under an
assumption keeps that assumption after forwarding.
[Interface obligations](DN-0081-stage-0-laws-and-contracts.md#function-and-interface-obligations) ·
[Publication and erasure](DN-0081-stage-0-laws-and-contracts.md#assumptions-and-publication)

Start with module-level law guarantees over the admitted logical sorts and
total operations. The scoped replacement experiment below uses a local
newtype and establishes how selection can change. It falls outside the
module-level law profile here. A scoped law extension would need to prove the
law uniformly over admissible captures or bind the proof to the actual
captured values and dependencies. A lexical declaration identity can be shared
by executions with different captures. The scoped proof would also need an
escape rule.
[Logical sorts](DN-0081-stage-0-laws-and-contracts.md#logic-and-total-operations)

### Representation consequences

Let requirements own their complete applications through lowering and
verified publication. The parser and source projection need to admit zero
methods. Summary authentication should check that the implementation method
list matches the interface method list, including two empty lists. The
lowered requirement must keep its application even when the runtime method
sequence is empty.

Current lowering looks up the application through the first method, and the
private module container encodes the application on each method entry. A
requirement-level representation removes this dependency and avoids repeating
the application for each method. Validate dependencies and selections before
erasing methodless evidence from executable terms. A well-typed executable
can have the same term structure after a zero-method obligation is omitted.
Authenticate the complete requirement and each source occurrence's selection
against the producer's checking basis, including its scope, authorization
route, and dependencies. Public facts retain consumer-visible constraints,
proof dependencies, and effective trust status. Program admission still needs
the producer's complete assumption inventory, including assumptions used only
in a private body. The evaluator can continue to execute ordinary functions.
[Evidence lowering](../../spec/elaboration.md#interface-evidence-lowering) ·
[AD-0019](../decisions/AD-0019-verified-core-modules-and-incremental-cache.md) ·
[Publication and erasure](DN-0081-stage-0-laws-and-contracts.md#assumptions-and-publication)

## Evidence and experiments

Three disposable source comparisons ran against `main` at `2b6a97dc`. Each
used a method returning `Unit` as a stand-in for an empty method list.

| Comparison | Observation |
| --- | --- |
| A ground implication whose only prerequisite route returned to the pending goal. | Rejected with `constraint.cycle`. |
| A determined interface whose dependent parameter appeared in no method signature. | The matching use returned `42 : Int`. A dependent argument fixed as `Bool` failed with `constraint.determination-conflict`. |
| One marker implementation and two calls, with a scoped replacement for the implied operation at the second call. | The returned pair was `(true, false) : (Bool, Bool)`. The marker identity alone could not establish a property of the implied operation. |

These comparisons exercise current evidence behavior. A later proposal
should require the following end-to-end comparisons before claiming support
for methodless interfaces.

1. Define, implement, re-export, and use a methodless interface across
   modules. Compare a cold build with verified cache reuse. Remove the
   implementation import and require the call to fail on both paths. A
   structurally identical marker cannot satisfy it. Check that a mixed
   requirement with an implied method still passes that method in normal
   order without adding a marker argument.
2. Exercise an implication cycle, overlap, an out-of-scope marker, a valid
   determination, and a conflicting determination. Repeat the relevant
   checks for scoped evidence. Two admissible ground implementations can
   each require the other's goal. A concrete call must reject the circular
   path, while a check with an independent available premise can terminate.
   Reject a methodless backing interface for an effect.
3. Check a law for one total implementation of an implied method on an
   admitted module-level carrier. A two-parameter `Op<A, B>` can use
   `Op<Box<Bool>, B>` in the owner of `Box` and `Op<A, Tag<B>>` in the owner of
   `Tag`. For `Op<Box<Bool>, Tag<Bool>>`, prove commutativity for an operation
   that always returns the same value. In a separate caller select only the
   implementation that returns its left operand. Require the proof use to
   fail even though each module sees a coherent implementation environment.
   As a control, the second operation can satisfy an ordinary marker
   requirement and fail a separate commutativity obligation.
4. Forward a guarantee through a constrained function and exercise a direct
   requirement and two implication paths to the same slot. Compare an
   identity-preserving re-export with the same outer implementation selected
   with different prerequisite evidence. Only the matching selection can use
   the original guarantee. Repeat the replacement where the law is used only
   in a selected implementation's nested prerequisite product. Check direct
   self-use, mutual proof dependencies, and a dependency through a function
   contract, with an independent proof as a positive case.
5. Reject a cached producer with a removed or replaced zero-method
   requirement or selection, substituted prerequisite evidence with the same
   runtime shape, or forged or omitted proof status. Forward an assumed law
   through a checked conditional derivation and a re-export. Check that warm
   reuse preserves the assumption and strict admission rejects it after an
   earlier build allowed assumptions.

## Open questions

- How should a law declaration refer to an implied method when several
  requirement paths expose that method?
- Which symbolic evidence identities suffice for a generic law proof, and
  which premise changes must invalidate a caller's verification?
- Should scoped law-bearing declarations wait for a proof form that tracks
  their lexical support and publication rules?
