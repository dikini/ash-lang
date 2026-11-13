# Structural witnesses for multi-shot continuations

This exploratory note develops the continuation instance of the proposed
`witnesses core.contraction<T>` and `witnesses core.weakening<T>` idea. It
continues [DN-0064](../DN-0064-logical-account-of-ash-effects.md) and the
[guarded-use derivation](guarded-use-derivation.md). It proposes no syntax,
compiler implementation or change to current Ash. The
[specification](../../../spec/README.md) remains authoritative for current
behavior.

## Question and result

Can one general contraction rule, guarded by a witness, account for the two
resumptions needed by backtracking? Can the corresponding weakening witness
account for discarding captured control? The subject of each witness must be
made precise enough to preserve the relevant captured-context obligations.

For a resource-free sequential model, a contraction witness for the
**captured continuation** can justify two capability uses; the existing
context input, handler answer and outward effect bound remain the same for
both uses. A separate operational interpretation must make those uses enter
the saved remainder twice. This gives a derivation of the two-branch `Choose`
example without adding an effect-specific typing rule.

The same unqualified continuation type need not characterize its stored
values, owned completion or enclosing interpreter dependencies. A witness
keyed only by that type is sufficient only when its meaning guarantees the
required property for every admitted capture of that type, or when a separate
premise checks the actual context. Otherwise the evidence subject or its
premises must retain more support information. Which representation is
smallest is not established here.

Weakening and operational discard also need care: closing a capture can run
cleanup and perform effects. An unconditional pure weakening rule cannot be
identified with every current `discard` merely by attaching a witness. The
witness and the generic judgment must account for the relevant closing and
interpreter obligations.

## 1. A common continuation judgment

Write `K : Cont(Q, A, eta; chi)` at the metalevel for a captured segment that
accepts a reply of type `Q`, returns a handler answer of type `A`, and has
outward effect bound `eta`. `chi` denotes whatever static or contextual facts
are needed about its stored values, saved delimiters, lexical instantiations,
owner obligations and required interpreters. It is intentionally abstract:
it is not a proposed source type, row member, new kind, runtime descriptor or
first-class continuation. It may be a judgmental premise rather than an
explicit type argument.

The existing context proof supplies the `Q`, `A` and `eta` relationship for
its bounded case. An extended `chi` has to be derived from the actual capture;
its existence is not established merely by writing this notation. The shared
control operations are:

- `invoke(K, q)` enters the saved remainder with `q : Q` and, on normal
  return, supplies an `A` answer to the clause. A deep interpretation restores
  the selected handler and crossed frames for that entry.
- `close(K)` abandons the saved remainder and completes its owned control as
  specified by the chosen semantics. It may have its own effects and
  interpreter requirements.

The interface `Q => A ! eta` is the same at each permitted entry. A type and
effect bound for an entry does not by itself grant permission to invoke it
again. The next rules describe how evidence might guard that permission.

## 2. Candidate contraction rule

Let `C` abbreviate `Cont(Q, A, eta; chi)`. Let
`w : Witness(core.contraction, C)` stand for evidence of the user's proposed
kind: the declaration, implementation or derived evidence is associated with
the rule whose use it permits. The actual syntax and how it is authenticated
are open. `usable(w, K)` below states the necessary semantic connection between
that evidence and this capture; it is not an ordinary method call or an
assumption that merely naming a type proves a law.

The following is a schematic *metatheoretic* rule. `DELTA` is the remaining
usage context; `k_1` and `k_2` are distinct logical uses of the same captured
control. The conclusion substitutes the original capability for both. This
rule only duplicates `k`, not every assumption in `DELTA`.

```sequent
Witnessed-Continuation-Contraction :=
  J; GAMMA |- K : C
  J; GAMMA |- w : Witness(core.contraction, C)
  J; GAMMA |- usable(w, K)
  J; GAMMA; DELTA, k_1 : C, k_2 : C |- e : B ! epsilon
  ===>
  J; GAMMA; DELTA, k : C |- e[k/k_1, k/k_2] : B ! epsilon
```

This is a candidate logical rule, not an Ash compiler rule. Its conclusion
is sound only if `usable` means enough for **both** uses and their combination,
including the selected replay semantics and all shared obligations. A merely
syntactic implementation of `w` or an ordinary value-copy operation does not
establish that condition. The operational realization might share an immutable
snapshot, copy some representation, reconstruct the context, or use another
sound strategy; this judgment does not choose one.

For more than two uses, repeated application of contraction is possible only
if the evidence continues to apply to the resulting capabilities. A witness
that permits exactly two uses is not automatically a witness for arbitrary
finite use. More generally, the [guarded-use analysis](guarded-use-derivation.md#refinement-direction)
keeps usage bounds separate from support evidence. No claim is made here that
a single unrestricted contraction witness can express every bounded policy.

## 3. Derivation for two-branch choice

In the resource-free `Choose` example, the selected request has reply `Bool`.
Its saved remainder returns `1` for `true` and `2` for `false`; the handler
answer is `Int`. Let its captured capability be `k : C`, where
`C = Cont(Bool, Int, eta; chi_pure)` and `eta` includes the actual clause and
arithmetic requirements, including `delta` where required.

Assume the following evidence and premises:

1. `K : C` is the actual selected capture, with its handler and intervening
   context retained.
2. `w` witnesses contraction for `C`, and `usable(w, K)` establishes that the
   chosen model can make two sequential entries without violating its
   resource-free obligations.
3. Both returned answers can be used by the clause, and the partial unions of
   their requirements with the addition requirement are defined and admitted
   by `eta`.

Before contraction, the logical clause has one use of each capability:

```text
left  = invoke(k_1, true)   : Int ! eta
right = invoke(k_2, false)  : Int ! eta
left + right                : Int ! eta
```

`Witnessed-Continuation-Contraction` supplies both uses from `k`. Under the
resource-free reusable operational interpretation, the entries give `1` and
`2`, so the clause returns `3`. Idempotence of the effect row can account for
repeated requirements, but does not itself prove repeatability or rollback.
The `eta` bound and `w` discharge different premises.

This derivation shows how the **intended** witness could make the contraction
rule applicable. It does not show that current Ash has a continuation type,
implements the witness declaration or accepts this clause. The existing
[executable operation-tree comparison](multishot_experiment.py) exercises the
resource-free control behavior and observes `3`; it does not execute this
logical witness rule.

## 4. Why the evidence subject matters

Suppose two captured contexts have the same visible reply type, answer type
and effect bound, but one contains no owned completion and the other retains a
one-use owner. A rule that consults only a globally uniform
`Witness(core.contraction, Cont(Q, A, eta))` must either:

1. prove that *every* admitted capture represented by that subject supports
   both entries;
2. check additional actual-context premises such as `usable(w, K)`; or
3. distinguish the relevant support in the witness subject or evidence.

Without one of those conditions, a valid witness for the first context would
also fire for the second, despite the second's potentially incompatible
ownership. This is a conditional observation about a rule whose only key is
the visible interface; it does not claim that all resources forbid replay.

The distinction is already relevant without adding general linear value
types. The current [closure and cleanup examples](correspondence.md#6-cleanup-and-resource-dependencies)
show that ordinary arrows and effect rows alone do not expose all stored
resource dependencies or identify a surviving cleanup interpreter. A
`Duplicable<T>` witness for one captured `T` may contribute to a proof, but it
cannot independently describe other owners, handler boundaries or effects in
the saved segment. The semantics may instead share an access, allocate a
branch-local resource or use another interpretation; the evidence must match
that actual interpretation.

The [Soundly Handling Linearity](https://arxiv.org/abs/2307.09383) calculus
studies the same broad interaction of resumption multiplicity and captured
resources. It supplies comparison evidence, not a proof of the proposed Ash
witness rule.

## 5. Weakening and discard

A structural weakening witness says that a subject may be unused under the
rule's stated meaning. In a resource-free model, weakening a captured
capability can correspond to forgetting it without observable work. Current
Ash's `discard`, however, is an explicit close operation that can invoke
cleanup. Its result is `Unit`; its close row and the actual surviving
interpreter context matter. See [current discard typing](../../../spec/static-semantics.md#effects)
and the [cleanup examples](correspondence.md#6-cleanup-and-resource-dependencies).

The following candidate is a *guarded close* form of weakening. `zeta` is the
close requirement and `epsilon_out` must admit both the close and the clause
remainder. `close` and `safe_close` are metalevel notation, not proposed
source syntax. The rule chooses a particular sequencing point; no equivalence
to silently erasing `k` is asserted.

```sequent
Witnessed-Continuation-Close :=
  J; GAMMA |- K : C
  J; GAMMA |- w : Witness(core.weakening, C)
  J; GAMMA |- safe_close(w, K, zeta, closing_context)
  J; GAMMA; DELTA |- e : B ! epsilon
  zeta union epsilon subset-of epsilon_out
  ===>
  J; GAMMA; DELTA, k : C |- close(k); e : B ! epsilon_out
```

This one rule shape can consume different witnesses and context evidence, but
a specific semantics must still say what close does, where the owning control
is, and which interpreter handles each action. An evidence declaration cannot
silently remove an effect requirement or make a removed interpreter survive.
In the special case where close is proved unobservable and effect-free, a
usual pure weakening interpretation may be justified. The general effectful
case needs the explicit close behavior and row condition.

This rule also does not settle cleanup after multiple entries. A reusable
capture may have a retained original, per-entry copies or shared owners. The
number and position of resulting close actions depend on the chosen semantics
and evidence. For backtracking, restoring state between alternatives is
likewise an additional interpretation, not a consequence of contraction;
see [From High to Low](https://arxiv.org/abs/2312.02054).

## 6. Parametric and module boundary

Consider a generic function whose saved remainder uses a value `x : T`.
Evidence such as `Duplicable<T>` could be an abstract requirement of the
function or the surrounding handler. A *separate* context-support derivation
would combine that requirement with evidence for the other retained frames,
owners and interpreter context. Instantiating `T` must specialize both the
witness subject and the saved operation identities. It cannot replace an
unknown equality with inequality, or invent open-row lacks facts.

The actual capture can include the caller's continuation, not just the
callee's own code. Three possible evidence boundaries are therefore worth
comparing, without selecting one here:

- carry an abstract support requirement and discharge it for the caller's
  context;
- retain a compositional summary that the caller and validator can specialize;
- reconstruct the needed property from linked control, as current checking
  already does for some obligations.

The first two would need a producer and a sound account of recursive and
higher-order calls. The third is a baseline, not proof that the first two are
impossible. The [two-file example](correspondence.md#5-checked-calls-module-boundaries-and-validation)
shows why identical ordinary arrows and rows do not determine the actual
captured remainder. Current [Core validation](../../../spec/elaboration.md#validation-boundary)
also independently checks control obligations; evidence transport must retain
an equally explicit validation boundary.

## 7. What remains to establish

The witness-guarded contraction and close rules are conditional designs. To
use them as a sound logical correspondence, define the reusable continuation
semantics, a subject for `chi`, and a compositional derivation of `usable` and
`safe_close`. Prove the structural rules preserve typing, ownership and
observable behavior under those meanings. Establish the relation of each
witness declaration or implementation to its rule, including polymorphic
substitution and independent validation. Then compare the repeated-use case,
zero-use close, nested handlers, actual cleanup and the module examples under
the same rules.

This does not require deciding source syntax or implementing an extension now.
It does prevent treating a typed annotation or the existing effect row as a
proof of an otherwise unestablished replay or close property.

## Bounded replay evidence experiment

Question: can a resource-free captured remainder with a reusable continuation
be entered for any finite list of Boolean replies, and can an identically
shaped continuation with a one-use owner fail under two entries? The
comparison is the `Q = Bool`, `A = Int` instance above. A successful Lean file
must prove the reusable result for every finite reply list, exhibit the
one-use failure at two entries, and prove that the first has a replay witness
while the second does not for the stated model. No proof holes or custom
axioms are allowed.

Retain the file only if these claims check. Its world and owner are a small
mathematical example: it must not be presented as the Ash heap, actual effect
rows, a compiler-derived witness, or a general result about all resources.

[MultiShotWitness.lean](MultiShotWitness.lean) is the retained experiment. Its
`Capture` interface takes a `Bool` reply and a Boolean world and may return an
`Int` and an updated world. `replayable_all` proves the pure capture produces
the corresponding answers for every finite reply list while preserving the
world; `replayable_witness` supplies the model's replay predicate. In
particular, `two_branch_result` yields `[1, 2]`.

A second capture has the **same model interface**, but its first entry
consumes an abstract one-use owner. `one_use_succeeds` and
`two_uses_consume_owner` establish the distinct outcomes; Lean proves
`single_owner_has_no_replay_witness` and
`same_interface_different_support`. These are proofs about the defined small
model, not a claim that a particular Ash resource must behave that way or
that its values have the same complete Ash type and effect row. The result
shows why a rule cannot infer arbitrary replay evidence from the common model
interface alone.

All named results compile with no proof holes or custom axioms; the axiom
report uses only `propext` where required. The current one-shot and resource-
free repeated-resumption executable comparisons remain separate evidence.
Reproduce the proof with:

```sh
cd docs/design/retained-control
lean -DwarningAsError=true ../effects-logic/MultiShotWitness.lean
```
