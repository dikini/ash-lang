# Deriving guarded continuation use

This is an exploratory continuation of [DN-0064](../DN-0064-logical-account-of-ash-effects.md)
and [Continuation multiplicity and logical witnesses](multiplicity-and-witnesses.md).
It derives one candidate judgment for current one-shot behavior and a
resource-free repeated-resumption case. It does not propose syntax, change
Ash, or claim a complete safety theorem. Current language claims derive from
[the specification](../../../spec/README.md).

## Question and result

Can the same logical rule relate a handler's continuation usage to evidence
about the captured context for both one-shot completion and repeated
resumption? A useful rule should preserve the independent effect and context
judgments and accept different policies through premises, without having a
separate rule for every usage count.

A candidate rule can do this at the level of *contracts*: compute a
conservative set of permitted use traces for the clause; require those traces
to be allowed by a policy; and require evidence that the captured context
supports that policy. The resulting safety conclusion follows from those
premises. This alone does not construct the traces, authenticate the evidence,
or prove that the actual Ash machine implements the modeled operations.
Those are the substantive remaining obligations, not consequences of calling
something a witness.

## 1. Keep four facts separate

At an operation selected by a handler, the account needs:

1. **Effect typing:** `Q` is the operation reply type, `A` the handler answer,
   and `eta` the outward effect bound.
2. **A captured context:** the actual saved segment `K` takes `Q` to `A ! eta`
   under its saved delimiter, instantiation and environment. This is the
   [context relationship](target-and-rules.md#context-judgment); it is not an
   ordinary source function or a value assumed to exist in Ash.
3. **A use demand:** the clause's possible actions on `K`, including whether
   it resumes, discards or completes.
4. **Context support:** evidence that this `K`, in its actual ownership and
   interpreter surroundings, supports the demanded actions.

The row `eta` and the usage demand are distinct indices. Idempotent row union
can bound the effects of each admitted invocation without recording how many
invocations occur. That observation is not a proof that repetition is safe.
The demand is also distinct from whether a value has a `Duplicable<T>` or
`Droppable<T>` witness; those may be premises of context support if an
appropriate rule and evidence discipline establish the connection.

## 2. A bounded use language

For a **sequential, resource-free comparison only**, use finite traces over
`R`, `D` and `F`: `R` means one resumption has returned normally, `D` means
an explicit discard has completed, and `F` means the clause returns. This
abstract alphabet records neither reply values, heap changes, effects nor
interleavings. Different reply values and different effect histories can have
the same trace. A safety claim for a trace must therefore cover every relevant
execution that projects to it; this can be conservative. A richer account may
retain more information. The trace alone cannot establish that a return, close
or repeated use is safe. The ordinary `Unit` returned by `discard` is distinct
from the clause's eventual `A` result.

Let `P` be a set of allowed traces. Let `U` overapproximate the traces the
clause can actually produce while its capture is governed by a specified
control interpretation `M`. The required demand condition is `U subset-of P`.
Some illustrative policies, not an exhaustive multiplicity algebra, are:

- `P_once = { RF, DF }`, with `DF` permitted only when the applicable discard
  requirements hold. This has the shape of current Ash's completion rule for
  the bounded comparison: one completion action, not necessarily one resume.
- `P_two = { RRF }`, exactly two normally returning resumptions and a return.
- `P_many = { R^n F, R^n DF | n >= 0 }`, for a candidate reusable capture
  whose remaining control is released on clause completion. Its actual `D`
  and `F` behavior, and its safety premises, have to be specified by `M`.

The notation `P_many` does not assert that current Ash supports implicit
release, discard after resumption, or multi-shot continuations. The choice of
`F` here is a candidate resource-free convention. Two interpretations can
use the same trace `RF` while having different owner and cleanup behavior;
trace inclusion alone therefore does not equate their semantics.

For the `Choose` example in the [multiplicity analysis](multiplicity-and-witnesses.md#a-discriminating-example),
the clause demand is `{ RRF }` when both calls and the clause return normally.
It fails `U subset-of P_once` and satisfies `U subset-of P_many`. Under the
candidate resource-free repeated-resumption interpretation, its two `R`s
supply `true` and `false` to a context of type `Bool => Int ! eta`; they
return `1` and `2`, and the clause returns `3`. The effect requirements of the
clause's arithmetic and of both invocations must still fit `eta`. Current Ash
rejects the second `resume`, as recorded in that example.

For a clause that branches between `resume` and `discard`, the bounded demand
is `{ RF, DF }`. It satisfies `P_once`, provided the actual discard obligation
is met. A single rule can therefore admit that usage and the `Choose` usage
under different policy and evidence premises. This is a derivation within the
comparison model, not an assertion that their runtime owner rules are the same.

## 3. The witness-guarded rule

Fix a semantics `M` for captured control and let `Safe_M(K, t)` mean that
executing trace `t` with `K` preserves the safety obligations being claimed
by that semantics. The specific obligations must eventually include the
well-typed reply and answer, handler boundaries, owner lifetime, completion,
and any applicable cleanup and resource requirements. Do not define `Safe_M`
by a row alone.

The following metajudgment is a **contract**, not proposed Ash syntax:
`Supports_M(w, K, P)` means that authenticated evidence `w` establishes
`Safe_M(K, t)` for each `t` in `P`. `Uses_M(clause, U)` means that every
relevant actual normally completing use trace of the clause is in `U`. The
next rule combines the existing context judgment with those premises. Its
`uses`, `supports`, and inclusion premises are intentionally independent.

```sequent
Guarded-Continuation-Use :=
  J; GAMMA |- K : Q => A ! eta
  J; GAMMA |- clause : A ! eta uses K with overapproximation U
  J; GAMMA |- w witnesses Supports_M(K, P)
  U subset-of P
  ===>
  J; GAMMA |- clause is safe for K under M
```

The conclusion covers exactly the `Safe_M` property and actual traces stated
in the premises, not all program properties. **Conditional proof:** take an
actual clause trace `t`. `Uses_M` puts `t` in `U`; inclusion puts it in `P`;
validity of `w` gives `Safe_M(K, t)`. No per-multiplicity inference rule was
needed for this composition. The proof is intentionally elementary: it does
not prove that a source checker computes a correct `U`, that an implementation
witness is truthful, or that `M` preserves Ash's other typing judgments.

The trace abstraction must be replaced or enriched for pending resumption
operands, nonlocal capture of a live clause, exceptions or failures, concurrent
resumption, escaping control and effectful close. An interval such as “at most
two uses” can be a conservative approximation, but is not assumed to express
all relevant sequencing or lifetime properties.

### Refinement direction

For a **fixed** `M` and `K`, if `P_small subset-of P_large`, then:

- A clause whose use is contained in `P_small` is also admitted by the demand
  part of `P_large`.
- Evidence supporting every trace in `P_large` also supports `P_small`.

The second implication goes the other way from the first. A witness that
establishes safety for one-shot traces does **not** establish safety for a
second resumption. Similarly, a repeated-resume witness does not necessarily
supply permission to discard unless discard traces are in its stated policy.
These results are ordinary set inclusion; they do not identify the move-based
one-shot machine with a multi-shot machine. The interpretation of the same
trace, the ownership transition and the actual resource effects may differ.

## 4. Where interface evidence fits

Current Ash already has constrained schemes, exact interface identities,
implementation selection, and prerequisite obligations. Those are relevant
evidence-routing mechanisms for a possible generic rule. They do not
currently let an implementation assert that an arbitrary compiler judgment
such as continuation contraction holds. In addition, the user's empty
`interface Duplicable<T> {}` sketch is not admitted by current interface
well-formedness: current interfaces have nonempty parameters **and methods**.
Interface methods must be functions satisfying the stated parameter-occurrence
rules. Generic implementations, orphan ownership, overlap, decrease and
selection impose further restrictions. `newtype` evidence is nominal and is not
inherited from its representation. See [interfaces](../../../spec/static-semantics.md#interfaces-and-constrained-schemes),
[implementation headers](../../../spec/static-semantics.md#implementations),
and [checked evidence](../../../spec/static-semantics.md#constraint-satisfaction-and-checked-evidence).

Those current limitations are not an objection to the user's explicitly
suggested compiler extension. They identify what could be reused and what is
not already provided. In particular, a mechanism accepting a declaration such
as `witnesses core.contraction<T>` would need to identify its subject and rule,
authenticate or explicitly trust its claim, and make it available as a premise
to the relevant judgment. Ordinary successful method typing proves that the
methods have their declared types; it does not automatically prove an
arbitrary semantic law about resource use or continuations.

### Parametric example

Suppose an abstract context `K_x` captures a value `x : T` and returns `Int`
after accepting a `Bool`. A repeated-use contract may require an abstract
`Duplicable<T>` witness while checking the generic code. After specializing
`T`, the existing interface system illustrates how such a requirement might
be selected and transported. But this is sufficient only if the context
support rule also accounts for every other relevant frame, owner and captured
value. If `K_x` additionally contains an owned cleanup action, `Duplicable<T>`
alone does not establish what repeated entry or abandonment does to that
owner. Nor does duplicating a value automatically mean restoring shared state.

This is the intended distinction between **a reusable evidence mechanism** and
**a semantic premise about a particular control context**. The latter might
be derived compositionally using several witnesses; whether Ash's current
summary and independent validation boundaries can establish it for every
capture remains open. The two same-row functions in the [module example](correspondence.md#5-checked-calls-module-boundaries-and-validation)
show why a row alone cannot supply an exact captured remainder.

## 5. Effects, close and resource obligations

For the pure `Choose` remainder, the bounded operation-tree model supplies the
same resumption to both calls and returns `3`. The row gives an upper bound for
the work in each branch; it does not say whether effects are replayable,
commutative, counted or rolled back. The [multi-shot comparison](multishot_experiment.py)
observes a shared outside audit handler: `prefix`, `true`, `false`.

For a captured cleanup or resource owner, the semantic `Safe_M` predicate must
be refined with concrete owner identities, interpreter availability and
completion behavior. Current Ash's discard checks those facts for its existing
one-shot semantics. A repeated-use design has to specify whether an owner is
shared, recreated, partitioned or rules out that use; a witness cannot choose
one implicitly. The possible interaction of multi-shot handlers with linear
resources is studied in [Soundly Handling Linearity](https://arxiv.org/abs/2307.09383),
but its calculus and proofs are not an Ash correspondence.

## 6. What this derivation establishes

The generic guarded rule separates the requested mechanisms and derives two
concrete usage cases from the same rule shape. It identifies the opposite
refinement directions of clause demands and context support, explains where
type/interface evidence could contribute, and states the assumptions that a
proof would need. It is credible as an investigative contract; it does not
establish that the compiler can construct or validate the necessary evidence
for all parametric captures, or that a finite policy representation handles
all desired control.

The next mathematical obligations are: define `M`, `Uses_M` and `Safe_M` for
an explicitly bounded reusable calculus; prove demand approximation and the
meaning of evidence rather than assume them; then derive subject preservation,
progress and the specified multi-shot observations. Independently, prove an
Ash correspondence for the current one-shot case, and extend the comparison
to cleanup, actual resources and module boundaries. No full multi-shot or
compiler-correctness proof is claimed here.

## Bounded proof experiment

Question: do the guarded-use and refinement conclusions follow for arbitrary
trace policies, without building one rule per multiplicity? The comparison is
the set-theoretic contract and directions above. A successful Lean model must
prove the guard and both refinement directions from explicit assumptions,
provide a finite counterexample to upgrading one-shot support to repeated-use
support, and contain no proof holes or custom axioms. Retain the file only if
those claims check. Abstract safety and evidence predicates are assumptions,
not evidence that a current or future Ash checker establishes them.

[GuardedUse.lean](GuardedUse.lean) is the retained experiment. For arbitrary
trace predicates, it proves `guarded_use`, `demand_weaken` and
`support_restrict`. Its finite sample distinguishes `RF`, `DF` and `RRF`:
`twice_not_within_once` rejects the two-use demand under the one-shot sample,
and `cannot_upgrade_support` gives an abstract safety predicate that supports
the one-shot sample but not its enlargement with `RRF`. The latter is a
logical counterexample to the unrestricted inference; it is not a concrete
Ash resource or a proof that every multi-shot capture is unsafe.

The file's `finiteMany` contains only those three sample traces. It is not a
proof about the unbounded `P_many` above. `Supports`, `actual`, `demand` and
`safe` remain parameters; the file proves the contract's composition rather
than its Ash-specific premises. Lean checks the named results without proof
holes or custom axioms. Reproduce the check with:

```sh
cd docs/design/retained-control
lean -DwarningAsError=true ../effects-logic/GuardedUse.lean
```
