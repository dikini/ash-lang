# Credibility assessment for the effect correspondence

This assessment belongs to [DN-0064](../DN-0064-logical-account-of-ash-effects.md).
It considers the candidate reading of Ash computations as effect-indexed
judgments with explicitly delimited handler contexts. It is exploratory, not
a proposal to change Ash or a claim of complete compiler correctness. The
[specification](../../../spec/README.md) remains authoritative.

## Question and criteria

Is the candidate sufficiently supported to guide further language-design
conversation? The assessment compares its rule shapes and predictions with
current Ash behavior, existing checked control results, and the documented
module, polymorphism and cleanup boundaries. A credible account must explain
all the named test cases without silently changing source admission, exact
instance identity, clause scope or resumption order. Its unproved claims and
cross-boundary assumptions must remain visible. Credibility for discussion is
not acceptance of a calculus, a compiler simplification, or a complete
Curry–Howard theorem.

## Bounded executable experiment

Question: can the operation-tree reading in DN-0064 reproduce the observed
results of its resource-free handler examples, including direct clause effects,
deep resumption, forwarding, distinct exact instances and discard? Compare an
independent, manually transcribed model with the complete Ash programs in
DN-0064 and the six-point investigation. The experiment checks returned values,
not equality of internal event traces or a typed translation. The programs and
their model cases are independently written, so agreement is evidence for the
particular cases only.

The model deliberately excludes cleanup, resources, native interpretation,
allocation, effect rows, recursive owned clause captures and the source
capability checker. It represents the reply continuation using host functions;
this is a mathematical executable, not an Ash encoding. Retain the script if
it produces the expected outcomes and matches all selected current Ash runs;
otherwise record and investigate the discrepancy. Neither outcome authorizes
implementation changes or changes specification authority.

## Assessment

**Verdict: credible as a working account of the current one-shot fragment.**
The proposed split between effect requirements and delimited control explains
the specified handler shapes and survives the concrete counterexamples below.
It gives a way to ask what a handler witnesses and what evidence a context
boundary needs. The intended account must also cover a full spectrum of
continuation uses, including multi-shot backtracking; this assessment alone
does not establish that broader account. See the
[multiplicity and witness analysis](multiplicity-and-witnesses.md).

This is a narrower verdict than the stronger readiness bar previously suggested:
the exact proposed effect-and-context calculus has not yet received its own
complete preservation and progress proof, nor a general Ash-to-calculus
simulation. The existing one-shot calculus has preservation and finite-run
results under its own admission and invariant; that is related evidence, not a
completed proof for this candidate. On that stronger bar the answer is **not
yet established**. Neither verdict establishes that a generic evidence
mechanism would reduce compiler size or that an Ash extension is sound.

### Results against the criteria

- **Effect and context judgments:** current rows, exact instances and handler
  clauses map to the separate computation and context rules in
  [target and rules](target-and-rules.md). The candidate captures the needed
  distinctions; its full typing theorem remains open.
- **Control behavior:** [operation_tree_experiment.py](operation_tree_experiment.py)
  matches seven Ash results, including deep resume, direct clause effects,
  forwarding, discard, differing reply and answer types, exact instances and
  two checked modules. The model is untyped and does not compare internal Ash
  traces or cover the full language.
- **Discriminating power:** a deliberately shallow resume produces `24`, rather
  than `25`; dropping a crossed handler leaves `B` unhandled. The examples
  reject two concrete incorrect control interpretations.
- **Preservation and progress:** [TypedCut.lean](TypedCut.lean) proves an
  abstract typed cut, including weakening under stated properties. The
  [one-shot model](../direct-effects/one-shot/README.md#current-proof-status)
  proves broader results for its own annotated state and admission. Neither is
  a complete proof for the proposed calculus or a general translation from
  validated Ash Core.
- **Polymorphism and rows:** exact `Ask<Int>` and `Ask<Bool>` differ; a separate
  generic example accepts coincident instances after substitution. Focused
  tests exercise partial union and generic local discard. These cases require
  exact lexical instantiation and existing lacks facts. The experiment does
  not check row inference, open-row substitution or a general translation.
- **Checked calls:** two functions with the same public type and row produce
  different outcomes under discard. Current linked checking retains and
  revisits control facts. A row-only exact-capture account is insufficient;
  a conservative compositional contract might work, but its producer and
  independent validation are not established.
- **Cleanup and resources:** a surviving cleanup interpreter gives `107`; a
  removed necessary interpreter is rejected. A closure retaining a scoped cell
  is rejected even with an ordinary arrow. A full account needs actual owner,
  dependency and interpreter-context facts. The resource-free experiment cannot
  decide that extension.

The seven result comparisons and two negative controls can be reproduced with:

```sh
python3 docs/design/effects-logic/operation_tree_experiment.py
```

The experiment reads its Ash examples from the referenced notes and manually
constructs the corresponding operation trees. It checks each model result and
each interpreter result against a fixed expected value; it does not compare
intermediate traces. It assumes one operation per modeled effect instance,
successful allocation and the absence of external interpretation. Its
one-shot host callback rejects a second completion, but the experiment does
not implement Ash's structural capability-admission or recursive close rules.

The model's direct effect from a handler clause stays outside that handler.
Only the saved continuation passed to `resume` is rewrapped with the handler.
A forwarded request carries a continuation that reinstalls each crossed
handler. This explains the tested `25` and `111` results using one general
handling operation; it does not establish that Ash can express the model as a
source library or that all Ash computations translate into it.

### What the candidate does and does not identify

The supported logical reading is: an effect row bounds a computation's
requirements; an operation declaration supplies a signature; and a handler
provides an interpretation of an exact instance over a particular delimited
context. This does not by itself make an effect row a proposition, make a
handler a proof of arbitrary rules, or identify row weakening with weakening
of value assumptions.

A contextual-modal account is a relevant comparison: [Contextual Modal Types
for Algebraic Effects and Handlers](https://arxiv.org/abs/2103.02976) develops
one calculus with modal computation types and explicit handler contexts. Ash's
row judgment and handler admission are different, so that result is not an
Ash translation. [Typed Equivalence of Effect Handlers and Delimited
Control](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.FSCD.2019.30)
shows typed relationships for the calculi and polymorphism it defines; it
also does not establish a translation for Ash. Both provide plausible formal
neighbors. Neither forces a choice between a modal presentation and delimited
continuations, and neither establishes that adding either to Ash would be a
simplification.

### Contrary evidence and limits

The [Core correspondence assessment](../direct-effects/one-shot/KERNEL.md#current-core-correspondence-status)
records a direct effectful resume operand inside a nested handler that fails
Core construction. Rechecking its current fixture for this assessment produced
`internal.core-build` and exit 2. The related bound-operand fixture returns
`17 : Int`, and the unsafe-discard fixture is rejected. The failure is a
compiler limitation for this example, not a proof that the logical account is
wrong; it prevents using that program as a successful runtime comparison.

The operation-tree script is not a totality proof, a typing derivation, or a
proof of observational equivalence. The assumption of total programs remains
external. Default allocation is hidden only for successful runs in this
experiment, not removed from Ash's static rows. No conclusion about modal
laws, general contraction or weakening, interface witnesses, or compiler
implementation size follows from the comparisons.

## Evidence checked

At checkout `23cd78480942`, all seven script comparisons and both negative
controls passed. The cleanup and resource programs in the six-point
investigation produced `107 : Int`, `effect.cleanup-context`, and
`type.resource-escape` as described there. The generic coincident-instance
example returned `() : Unit`. The checked Lean selection and typed-cut models
compiled with warnings treated as errors. The current open-owner resume fixture
returned `17 : Int`; unsafe discard was rejected and the direct-operand fixture
failed Core construction as described above. The focused tests
`open_row_union_requires_an_existing_lacks_fact` and
`generic_local_discard_closes_owned_clauses_when_type_parameters_coincide`
passed.
