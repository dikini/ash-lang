# Handler certificates and the simulation proof

This investigation develops the certificate and proof obligations in
[Target judgment and control rules](target-and-rules.md). It is exploratory
and does not define Ash semantics. The current
[typing](../../../spec/static-semantics.md#effects),
[execution](../../../spec/dynamic-semantics.md#effect-handlers-and-completion)
and [Core validation](../../../spec/elaboration.md#validation-boundary)
specifications remain authoritative.

## Result

The original handler admission can be represented as ghost evidence attached
to each runtime handler occurrence. Given the evidence at handler entry, the
specified selection and resume steps move it with the handler; they do not
need to recheck the residual as a new source handler. A typed context can be
split at the selected handler, yielding the selected clause's reply port, the
handler answer port and the outside continuation. The control-transition
cases below give a conditional forward simulation.

This does **not** yet prove the requested theorem for every reachable Ash
configuration. The proof needs a source/Core-to-runtime typing invariant and
the actual generated allocation transitions, neither of which follows just
from the displayed handler rules. It also needs a proof that the resource-free
close abstraction matches the specified recursive close. These are premises
of the conditional theorems below, not conclusions. The existing one-shot
formalization proves stronger results for its own annotated calculus, but
[does not prove general Core correspondence](../direct-effects/one-shot/KERNEL.md#current-core-correspondence-status).

## The evidence to retain

Let a checked handler occurrence have source or validated Core derivation `D`.
At entry, let `theta` be its saved lexical type/row instantiation and `env_h`
its saved value environment. For a dynamic activation occurrence `h`, define
its ghost certificate as

```text
Cert(h) = (D, theta, env_h, I, A, sigma, eta)
```

`D` identifies the original body and clauses, original type and row binders,
the authenticated effect and operations, and the derivation of the original
handler rule. `theta` instantiates those binders; `env_h` realizes the
original lexical value assumptions. `I`, `A`, `sigma`, and `eta` are the
instantiated instance, handler answer type, original body bound and original
handler output bound. The certificate is metatheoretic evidence. It does not
assert that the evaluator stores a typing derivation in a runtime value or
that `h` is source observable.

A **valid** certificate requires all of the following:

1. `D` is the derivation for this actual handler node in the validated linked
   program, including all clause patterns, operation signatures, shared answer
   and output row, capability-use checks and applicable admission checks.
2. `theta` respects kinds, row-tail identity, existing lacks facts and all
   other substitution conditions. The exact identity in the frame is the
   instantiation of the handler's authenticated identity and arguments.
3. `env_h` realizes the value assumptions of `D` after `theta`, including the
   relevant callable, heap and lexical-instantiation relations.
4. The instantiated original derivation supplies its body and clause
   contracts as **admissible bounds**. The certificate records the original
   least-row derivation; it does not assert that its instantiated row is the
   least row that fresh source inference would synthesize.
5. The activation occurrence and the certificate follow the same frame when
   it is on the active stack or inside an owned capture. Different recursive
   entries of the same handler node have distinct ghost occurrence identities.

Points 1 and 2 use the facts retained by [Effect Core
lowering](../../../spec/elaboration.md#effect-core-lowering). Point 3 is a
runtime logical relation that still has to be defined and proved. The
certificate does not contain a claimed exact description of every future
capture. The actual captured prefix and its compatibility with the clause
are additional, occurrence-specific evidence.

### Why the instantiated bound need not be least

This complete program is accepted and returns `() : Unit`:

```ash
effect E<T> {
    ask : Unit -> Unit
}

route<T, U> : (T, U) -> Unit ! {E<T>}
route ignored = handle {
    let first = perform E<U>.ask ()
    perform E<T>.ask ()
} with E<U> {
    ask ignored => resume ()
}

main : Unit -> Unit
main () = handle (route ((), ())) with E<Unit> {
    ask ignored => resume ()
}
```

Before instantiation, the original inner handler's body has requirements
`E<U>`, `E<T>` and `delta`. Its generic output retains `E<T>` and `delta`.
At this call, both type arguments are `Unit`: the two exact instances coincide
and the inner handler accepts both requests. The retained instantiated
contract still permits `E<Unit>`. In this fresh monomorphic program, both
requests name `E<Unit>` and the handler's result needs only the allocation
requirement. This program is also accepted and returns `() : Unit`:

```ash
effect E<T> {
    ask : Unit -> Unit
}

route : (Unit, Unit) -> Unit
route ignored = handle {
    let first = perform E<Unit>.ask ()
    perform E<Unit>.ask ()
} with E<Unit> {
    ask ignored => resume ()
}

main : Unit -> Unit
main () = route ((), ())
```

Thus original least-row evidence cannot be carried across specialization by
asserting that the instantiated output remains least. Retain the original
derivation and admissible bound, and prove the relevant substitution and
checking lemmas. This example does not prove those lemmas for arbitrary open
rows.

## Certificate derivation at a selection

Write `Certs(K)` when every ordinary handler occurrence in continuation `K`
and in each recursively owned live capture carries its valid certificate.
A consumed clause carries no owned capture. The invariant is about a finite
owned forest; unique ownership and absence of cycles are separate premises.
Internal root and native interpretation boundaries are not ordinary source
handler certificates.

At a source-handler selection, the specified `select_nearest` returns an
actual split `K = inner ++ [H] ++ outer`. Given `Certs(K)`, the selected
`H` occurs in that forest, so it has its `Cert(h)`. The selected operation
has exact identity `I.op` after substituting the *request's* saved lexical
instantiation. Matching `H` compares that instance with the instance
instantiated in `H`'s *own* saved context. Exact equality and the authenticated
operation registry then identify the corresponding checked clause in `D`.
Its irrefutable pattern supplies bindings, and the clause runs in `env_h`
extended by those bindings. The actual payload must be related to the
operation domain; the value/heap and pattern-substitution lemmas supply that
fact, not the identity comparison alone.

This argument derives the selected certificate **from `Certs(K)`**. To derive
`Certs(K)` at every reachable selection, the induction must establish entry
and transport, as follows:

- Initially, the empty source-handler stack satisfies `Certs`. Every generated
  ordinary handler, if any, also needs checked entry evidence.
- At handler entry, invert the derivation of the actual validated handler node,
  instantiate it with its current lexical `theta`, and use the environment
  realization invariant to build `Cert(h)`. Assign a fresh ghost occurrence.
- At ordinary return, remove that handler and its ghost certificate.
- At selection, move `inner ++ [H]`, with every certificate it contains,
  into the fresh clause owner. Keep `outer` active. The selected certificate
  is the one on the moved occurrence.
- At resume, restore the same captured frames and certificates ahead of the
  waiting clause continuation. Consume that clause owner; do not create a
  new certificate for the restored handler.
- At discard, recursively close and forget certificates belonging only to the
  owned abandoned closure. Preserve the certificates and owners outside it.
- At every other in-scope step, preserve the certificates already in active
  and captured frames. A newly entered handler still uses the entry case.

These cases prove certificate *transport* by induction on a finite run,
conditional on the entry, environment, substitution, owner-forest and
close-preservation facts. They do not prove those facts by restating the
induction. In particular, the specification records handler code and saved
lexical environments at runtime; it does not provide a proved mapping from
all reachable runtime environments back to validated derivations.

## Typed cut at the selected occurrence

Assume the whole active continuation has a derivation in the context system
of [the target rules](target-and-rules.md#context-judgment), the request has
reply type `Q`, and its selected occurrence has certificate `Cert(h)` with
answer type `A`, original body bound `sigma` and handler output bound `eta`.
Apply inversion of context composition to the actual split
`inner ++ [H] ++ outer`.

The resulting obligations are:

1. `inner` accepts the requested operation's `Q` and produces `A` with an
   admitted residual bound `r` satisfying `r <= sigma`.
2. The installed frame for `H` accepts that `A` under its original admission
   and gives the handler contract `A ! eta`.
3. `outer` accepts that `A ! eta` under its own saved type, row and owner
   context.
4. The selected clause checks at `A ! eta` with a fresh capability that
   accepts `Q`; the saved handler environment and payload realize its pattern
   bindings.

For the abstract context rules, items 1–3 follow by induction over `inner`:
`C-Hole` gives the empty prefix, and inversion of `C-Push` exposes one frame
and the induction hypothesis. Invert `H-Installed` at the selected boundary.
Item 4 follows from the selected operation clause in `D`, exact instantiated
identity, pattern typing and a well-typed environment extension. The checked
experiment below proves the abstract cut even with separate input weakening,
provided the weakening relation is reflexive and transitive. It proves these
properties for an abstract representation of closed instantiated rows. The
corresponding facts for Ash's actual open-row judgments and their substitution
constraints still need proof. The split does not require printing captured
frames as source code.

This is a **conditional typed-cut lemma**: it assumes a complete derivation
for the *actual* runtime continuation. The missing theorem is that every
reachable Ash request has that derivation, including nested clause owners,
lexical substitutions, partial open-row operations and dynamic construction
frames. That assumption is not implied by `Certs(K)` alone.

## Local preservation and simulation

Relate a specified configuration to a logical configuration when control,
heap/value observations, saved environments, ordered frames, handler
certificates and owner forest agree under a consistent renaming of ghost
activation and owner names. The full heap/value part of this relation is not
yet defined. The arguments here apply when it and the typed-cut premises
hold and the indicated source transition is the specified successful branch.

### Selection

From the specified request transition, obtain the unique nearest accepting
occurrence, its exact split and clause environment. By the typed-cut lemma,
the saved prefix has reply port `Q` and answer `A`; by the certificate, the
selected clause has answer `A ! eta`. Move `inner ++ [H]` into a fresh owner
in both configurations and put its live clause boundary in front of `outer`.
No frame in the prefix executes during the move. The certificate and all
nested owned captures move unchanged. Both sides emit the same `select` event
up to name and related-value renaming. Thus the selected control transition
preserves the stated type ports and certificate **assuming** the whole-stack
and value premises.

This case uses nearest selection from the specified transition. It does not
prove that the runtime's implementation, another interpreter, or every
symbolic static analysis implements that selection.

### Resumption

At successful restore, the operand has evaluated to a `Q` value and the
clause owner is live. The captured typing takes `Q` to the handler answer
`A`; the checked `resume` expression has contract `A ! eta`. The waiting
clause prefix is the continuation *after* that expression and therefore
accepts its `A` result. Recompose the typed captured segment with the actual
waiting prefix and consumed clause boundary. Both sides restore

```text
inner ++ [H] ++ clause_prefix ++ [Clause(h, o, consumed)] ++ outer
```

and emit the same `resume` event. The original handler certificate is
reused, including when the residual no longer has `I` in its own synthesized
row. This preserves the types and certificate for this transition, conditional
on the actual captured and waiting-prefix derivations and owner-flow facts.

### Return, request operand and close

Entering an admitted handler constructs its certificate under the entry
premises above. Normal handler return and consumed clause return remove their
respective boundaries and pass the related result outward. Request-operand
entry saves the lexical instantiation before the operand runs on both sides;
subsequent operand effects use the current continuation. These cases emit the
instrumented events specified for their source steps.

For resource-free discard, the logical rule consumes the owner and omits the
abandoned continuation. The specified machine instead runs the owned close
control followed by `CLOSE`. A simulation may use multiple silent logical or
machine steps, but must first prove that recursive `close_0` traverses the same
owned nested clauses, preserves the untouched owners and reaches unit in the
same waiting clause continuation. Successful preflight and the absence of
resource and cleanup actions are required. That close-adequacy lemma remains
unproved here; the local discard simulation is therefore conditional on it.

### Finite execution theorem, with premises

Suppose initial specified and logical configurations are related; every
reachable ordinary-handler entry can construct a valid certificate; every
reachable request has a typed cut and a related payload; ordinary computation,
allocation and host steps preserve the relation; resource-free close is
adequate; and each corresponding transition emits the same event. Then, by
induction on the length of a finite specified run, there is a logical run
with the same event sequence and related final configuration. At zero steps,
use the initial relation. At a successor, apply the corresponding local
simulation case and then the induction hypothesis. A related terminal-result
lemma gives agreement on normal results.

This is a proof of the **composition theorem under the listed premises**, not
an unconditional Ash simulation. Totality would constrain selected runs after
these obligations are established; it does not establish any of the premises.

## Existing machine-checked evidence

[StructuralKernel.lean](../direct-effects/one-shot/StructuralKernel.lean)
proves `structural_capture`, `structural_resume`, `structural_discard`, and
finite ownership accounting for its annotated control model. In particular,
resumption restores the saved control above the actual clause prefix and
consumes its ticket. Capture takes a `CaptureAdmission`, well-formed control
and a fresh ticket as premises; discard takes a separate `Discardable`
condition.

[Dispatch.lean](../direct-effects/one-shot/Dispatch.lean) proves
`capture_instantiates_clause` and `typed_capture_step`. They derive the clause
input and answer ports and preserve typing, usage and ownership for the
model's capture step, given its exact handler cut, typed and exhaustive
clauses, typed operand, stack ports, hygiene, support and ledger premises.
Those statements support the local proof shape; they do not discharge the
correspondence from every validated Ash program to those premises.

The [one-shot proof status](../direct-effects/one-shot/README.md#current-proof-status)
also reports constructive preservation and finite execution for its current
annotated state and admission, subject to that model's stated restrictions.
Those results must not be conflated with a proof for arbitrary current Ash
Core or with the event simulation defined in this investigation.

## Remaining proof work

To remove the conditional premises, define the actual source/Core value,
heap and lexical environment relation; prove initial and handler-entry
certificate construction; and prove it is preserved by every in-scope frame
and reduction, including recursive group initialization and allocation. Derive
the actual typed cut and owner conditions at each selection rather than
assuming them. Prove recursive close adequacy. Then connect the specified
machine to the logical event relation and instantiate the finite execution
argument. Extension to effectful cleanup and resources requires the separate
interpreter and dependency obligations in the [six-point
investigation](correspondence.md#6-cleanup-and-resource-dependencies).

## Verification

Both complete programs above were checked and run with `target/debug/ash` at
checkout `23cd78480942`; each returned `() : Unit`. The existing one-shot
modules from `OneShot.lean` through `Dispatch.lean`, including
`StructuralKernel.lean`, were compiled with the repository's pinned Lean
4.33.1 toolchain and warnings treated as errors. The printed axiom reports for
the named theorems list only `propext`, `Classical.choice` and `Quot.sound`.
This checks those existing model theorems, not the missing Ash correspondence
premises identified above.

## Bounded typed-cut proof experiment

Question: does the proposed context composition support inversion at an actual
handler occurrence while retaining its original certificate, row-bound and
owner interface? Compare an indexed finite path of frame transitions with the
context composition and installed-handler rules above. A successful check
must derive the prefix and suffix typings and the handler's evidence without
postulating the cut or using proof holes or custom axioms.

Retain a self-contained Lean model only if it checks those claims. It is a
model of frame-typing paths, not the Ash evaluator. In particular,
the experiment must not identify its abstract certificate-validity predicate,
row weakening relation, or frame relation with the corresponding Ash
judgments without a separate proof. Derivation of these paths from reachable
Ash states and connection to Ash's open-row constraints remain independent
obligations.

[TypedCut.lean](TypedCut.lean) is the retained experiment. Its `split` and
`combine` theorems decompose and recompose finite paths of frame typings;
`typed_handler_cut` derives the certificate, body-row bound and interfaces at
a handler in such a path. `typed_restore` composes a saved prefix and a waiting
continuation around the same certified handler. It assumes that their
interfaces fit; it does not prove runtime owner consumption.

The file also defines `WeakPath`, which admits a separate context-level
input-weakening rule. `normalize` and `denormalize` relate it to a path with
weakening before frames and at the empty context. `typed_weak_handler_cut`
proves the handler cut for `WeakPath` when weakening is reflexive and
transitive and changes only the row, preserving the type and owner interface.
`typed_closed_handler_cut` instantiates that result with inclusion over finite,
closed, already instantiated instance sets. Lean checks these results without
axioms or proof holes.

The model leaves certificate validity and ordinary frame typing abstract. Its
natural-number identities stand for already instantiated exact instances;
`owner` is an abstract interface, not the runtime's recursive ownership forest.
The typed path must already exist. These proofs do not derive such a path for
a reachable Ash state, perform exact handler selection, or prove preservation
of environments, allocations or close. They do not establish that Ash's
open-row weakening and partial-union machinery has the required properties in
every substitution context. Reproduce the check with:

```sh
cd docs/design/retained-control
lean -DwarningAsError=true ../effects-logic/TypedCut.lean
```
