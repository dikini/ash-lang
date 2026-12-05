# DN-0074: Algebraic Indices, Laws, and Program Calculation

- ID: `DN-0074`
- Status: exploring
- Related: [DN-0059](DN-0059-compositional-contracts-and-evidence.md),
  [DN-0073](DN-0073-refinement-types-and-local-entailment.md),
  [DN-0075](DN-0075-resource-guarantees-from-use-cases.md),
  [CP-0044 (history)](https://github.com/dikini/ash-lang/blob/2b6a97dcd738a33485a4ab0ba34af392c06072d1/docs/proposals/CP-0044-algebraic-index-checking.md)

Ash admits [named source holes][source-holes], automatic filling during Core
lowering, and [candidate review][source-review]. CP-0043 delivered that path
using existing types and evidence. This note explores extensions for algebraic
indices, checked laws, program calculation, and optimization. The syntax
sketches include those later forms.

## Question

What bounded forms of algebraic indexing and law evidence would let Ash
express correctness guarantees, calculate programs at holes, and justify
optimizations?

## Context

Current Ash has [fixed kinds and monotypes][kinds],
[interfaces and checked implementations][interfaces], and
[exact computation rows][rows]. Its interfaces declare method types.
The proposed laws would add properties of selected implementations.
Current interface selection uses canonical type arguments and coherence
checks. A new index equality would have to preserve that boundary where
indices appear in keys.

The 26 November 2026 exploratory memo
`ash_algebraic_indices_program_construction.md` supplies the units example,
the distinct solver contracts, and the distinction between runtime
continuations, open syntax, and search state. The index design uses dimensions
and ordered traces as fixed theories and pairs them with laws about ordinary
operations. [Kennedy][kennedy], [Atkey, Johann, and Kennedy][aik], and
[Gundry][gundry] provide models and inference precedents for algebraic
indices. Their behavioral results require a suitable interpretation of
the operations involved.

## Constraints

- Give each index theory a signature, a sort, and a precise equality.
  State what the checker treats as conversion and what requires a
  witness. General source equations can make equality or unification
  undecidable, so start with a closed normalization theory.
- A law identifies an operation or implementation, its quantified
  domain, its premises, and the equality or observation it claims.
  Preserve proof dependencies across imports. A proof may use a named
  assumption. A test can find a counterexample. Optimizer use requires
  evidence admitted under the rewrite's semantic and trust conditions.
- Keep solving, proof checking, and search distinct. Normalization gives a
  canonical representative where defined. Equality checks an equation.
  Unification finds substitutions. Entailment derives a goal from
  premises. A substitution witness establishes satisfaction. A claim
  of most-generality needs separate justification. A bounded procedure can
  return residual obligations or unknown.
- Runtime control, open syntax, and search have separate semantics.
  Runtime resumption executes a computation, plugging open syntax
  constructs a term, and advancing a goal stack explores a candidate.
  A search engine can use persistent goal states and a work queue,
  then submit each completed candidate to the ordinary verifier.

## Working design

### Index equality and inference

Admit two fixed index theories for type conversion. `Dimension` is the free
abelian group on declared unit names. Its normal form maps generators and
rigid variables to nonzero integer exponents. Multiplication adds exponents
and inversion negates them. `Trace` is the free monoid on declared event
names. Its normal form is an ordered sequence of events and rigid trace
variables. Concatenation flattens nested sequences and drops empty sequences.
Unit and event names retain their defining identities across imports.

The following sketches introduce generators and use index terms in ordinary
type arguments. `Logged<A, T>` denotes a computation returning an `A` with
exact trace `T` in the proposed computation model.

```text
pub index unit Metre
pub index unit Second
pub index event Read
pub index event Close

mul<U : Dimension, V : Dimension> :
    (Quantity<Int, U>, Quantity<Int, V>) -> Quantity<Int, U * V>

then<A, B, S : Trace, T : Trace> :
    (Logged<A, S>, A -> Logged<B, T>) -> Logged<B, S ++ T>
```

Check equality after substitution. For example, `(Metre / Second) * Second`
normalizes to `Metre`. Infer `T = [Close]` from
`[Read] ++ T = [Read, Close]` when `T` is an unknown in scope. Keep
`S ++ T = [Read, Close]` as a residual if both variables are unknown. Expose
remaining constraints at holes and require their discharge before publishing
a checked signature. A solver limit leaves the result unknown.

Keep indexed types outside interface applications and effect-instance
arguments in the first comparison. Admitting them there requires matching,
coherence and determination rules for the new equality. A determinant
containing `U / U` becomes independent of `U` after normalization and
therefore cannot determine a dependent argument containing `U`. Compare
ordered natural-number costs later. A budget needs entailment of an
inequality such as `used <= budget`.

### Laws and observations

Use `law ... by` for a checked derivation and `assume law` for a named
premise. `ensures` introduces a proposition. The first proof fragment admits
instantiation, reflexivity, symmetry, congruence and transitivity. For a
total binary operation in the value model, the E6 derivation from
[DN-0059][contracts] can be written as follows.

```text
pub assume law combine_assoc(a : Int, b : Int, c : Int)
    observes value
    ensures combine(combine(a, b), c) = combine(a, combine(b, c))

law combine_assoc4(a : Int, b : Int, c : Int, d : Int)
    observes value
    ensures combine(combine(combine(a, b), c), d) =
        combine(a, combine(b, combine(c, d)))
by
    rewrite combine_assoc(combine(a, b), c, d)
    rewrite combine_assoc(a, b, combine(c, d))
```

The two rewrites establish the equation under the named associativity premise.
Keep that premise with the checked derivation across imports. Evidence binds to
the resolved operation, its instantiation and any selected prerequisite
evidence on which the law depends. Reusing an implementation declaration with
different prerequisite methods can change the operation. Start with named
laws for concrete operations and leave interface-wide law requirements for a
later comparison.

An imported assumption can justify a conditional correctness claim. An
unconditional source guarantee, admission of an operational permission or a
Core rewrite requires checked evidence with its premises discharged. The
checker uses named witnesses explicitly and keeps program equations outside
automatic type conversion.

Require an `observes` clause. Start with `observes value` in a total value
model and `observes value, trace` in a total computation model with defined
events. Index equality aligns the types of two `then` expressions. A law about
the actual sequencing operation establishes that they return the same value
and emit the same trace. Group inverse laws and monad identity and associativity
can test the same distinction in their respective models.

### Hole synthesis during Core lowering

Named holes let humans and language models generate and choose code.
[The static semantics][source-holes] specifies admitted positions and the
closed expected computation type. With trace indices in a later delivery,
a hole can carry this expected contract.

```text
read_and_close : Handle -> Logged<Bytes, [Read, Close]>
read_and_close handle = ?body
```

Source retains `?body`. The driver tries in-scope bindings and literals by
default. Humans and language models can supply candidates for the same
checking path. Lowering emits the selected implementation as ordinary Core
and publishes the module after [independent validation][core-validation].
[Review][source-review] reports the emitted Core, checked alternatives and
diagnostics, and callers can replay a recorded choice. `--no-synthesis`
causes the unresolved-hole diagnostic.

A later law-aware provider would record the premises used to check a snippet
and group candidates only when checked evidence establishes equivalence for
the hole's goal and observations. A read of 64 bytes and a read of 4 KiB can
meet the same type and trace contract and return different bytes.

A bounded searcher can expand a typing rule into subgoals and carry them in
an explicit goal stack. Dimensions can prune a candidate for acceleration.
A result specification and a nonzero-denominator premise can distinguish
candidates of the correct dimension. [Hazelnut][hazelnut] motivates contextual
holes, and [Synquid][synquid] gives a precedent for decomposing and checking
synthesis obligations.

### Optimization

Start optimization with a named conditional rewrite and compare it
with bounded [equality saturation][egg] only over a fragment with
defined observations. Reassociating a monoid expression may preserve a
mathematical result while changing the order of effects or intermediate
allocation. A Core rewrite needs justification for the observations Ash
preserves, including failure and resource obligations where relevant.
Use [DN-0073][refinements] for local entailment of side conditions. Compare
runtime cost separately from the proof that the rewrite is valid.

## Delivery and verification

The CP-0043 acceptance path starts at an ordinary source entry, fills a hole
in a dependency, and observes the selected Core through an importing program.
Reuse that path for the later deliveries, including review of the emitted body
and replay of an alternative that changes the compiled result.

CP-0044 delivered [algebraic index checking][algebraic-indices], including
dimensions and traces in hole checking. The [retained delivery
evidence](../tasks/README.md#retained-delivery-evidence) records verification.
Later deliveries bring named laws and their evidence across an opaque module
boundary, then use that evidence in candidate search and checked rewrites.
The checks below guide those deliveries and comparisons of specific approaches.

1. **Index checking.** Compare explicit indices, normalization and bounded
   unification on unit cancellation, incompatible dimensions, trace order and
   an underdetermined split. Exercise opaque imports and record residual
   obligations. Confirm that later consumers validate the same equality. Use
   the cancellation counterexample to test proposals for admitting indices in
   keys.
2. **Proof reuse.** Prove a reassociation for one operation and check it
   in a separate module. Substitute a different implementation or remove
   a premise and require rejection. Exercise at least one example of
   each evidence status the delivery admits.
3. **Program calculation.** Compare types and rows alone, then add indices,
   local facts and checked laws in turn. Hold the candidate vocabulary and
   budget fixed. Record solver work, candidates checked and goals solved.
   Include candidates with the right dimension and an invalid precondition,
   and candidates with the same trace and different results. Check that the
   source retains its hole, that the selected code appears in verified Core
   and in review, that a different selection changes the emitted Core, and
   that opting out reports the unresolved hole.
4. **Optimization.** Compare direct rewriting with a bounded search
   over justified alternatives. Include an effect-order or
   intermediate-failure counterexample and check the extracted program
   independently before measuring cost.

Compare alternatives at the boundary they change and retain the evidence that
distinguishes them. For example, compare checking a candidate at the hole
with replaying its enclosing definition when a check depends on the completed
body. Both routes use the same production admission and validation criteria.
Quotation, staged execution and broader solvers each need a use case before
they enter a delivery.

## Remaining delivery questions

- Which residual equations arise in the dimension and trace fixtures, and
  which are worth solving instead of asking for more type information?
- Which claims from the total models transfer to Core when its observations
  include failure, divergence and resource completion?
- Which context facts measurably prune search on realistic Ash programs?
- Can humans and language models use the emitted code, assumptions and
  rejected obligations to choose or revise a candidate without reconstructing
  the search?

[algebraic-indices]: ../../spec/static-semantics.md#algebraic-indices
[kinds]: ../../spec/static-semantics.md#kinds-monotypes-and-schemes
[interfaces]: ../../spec/static-semantics.md#interfaces-and-constrained-schemes
[rows]: ../../spec/static-semantics.md#computation-types-and-effect-rows
[source-holes]: ../../spec/static-semantics.md#named-source-holes
[source-review]: ../tools/ash.md#source-hole-synthesis
[core-validation]: ../../spec/elaboration.md#validation-boundary
[contracts]: DN-0059-compositional-contracts-and-evidence.md#propositions-laws-and-their-justification
[refinements]: DN-0073-refinement-types-and-local-entailment.md
[kennedy]: https://www.cl.cam.ac.uk/techreports/UCAM-CL-TR-391.html
[aik]: https://bentnib.org/algebraic-indexed.pdf
[gundry]: https://adam.gundry.co.uk/pub/thesis/
[hazelnut]: https://arxiv.org/abs/1607.04180
[synquid]: https://arxiv.org/abs/1510.08419
[egg]: https://arxiv.org/abs/2004.03082
