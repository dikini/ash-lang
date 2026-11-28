# DN-0073: Refinement Types and Local Entailment

- ID: `DN-0073`
- Status: exploring
- Related: [DN-0059](DN-0059-compositional-contracts-and-evidence.md),
  [DN-0074](DN-0074-algebraic-indices-laws-and-program-calculation.md),
  [DN-0075](DN-0075-resource-guarantees-from-use-cases.md)

## Question

Can Ash check useful value properties and reuse them in optimization while
keeping each solver query small, predictable, and explainable?

## Context

Ash checks [rank-1 types and schemes][inference], qualifies values with
[usage and lexical support][authority], and distinguishes mathematical
integers from [machine scalars][scalars]. Source interfaces carry method
schemes and checked implementation evidence through [module boundaries][modules].
These are the boundaries a refinement design can build on. A bound on an
integer or a relation between a collection and an index needs an additional
value-level judgment.

The 26 November 2026 exploratory memo
`ash_algebraic_indices_program_construction.md` motivates separating
entailment from equality and unification, and using established facts for
conditional rewrites. [Liquid Types][liquid] supplies a model for reducing
refinement checking to logical implication and inferring refinements from a
limited vocabulary. [KLEE's constraint independence][klee] supplies a separate
comparison for reducing the hypotheses sent with each query.

## Constraints

- A predicate ranges over an evaluated value, its in-scope inputs, and
  explicitly interpreted observations. For the first comparison, use immutable
  inputs, equality and order, Boolean connectives, and linear arithmetic on
  mathematical integers. Give a collection length observation a defined
  meaning before admitting it. Recognize arithmetic and comparisons by
  resolved semantics, since [source operators][operations] can select
  different implementations. Machine-width operations need their own
  logic or a checked conversion into the integer model.
- A normal-return refinement describes the value when evaluation returns it.
  Establish it on each normally returning path. Control, divergence, and
  failures retain the behavior specified by the computation.
- A fact enters the context through a checked test outcome, a certified
  primitive rule, a verified definition, or a named external premise.
  Keep the fact's subject, scope, and premises available to consumers.
  Applicability to a changed subject or a later state needs its own evidence.
- An unsuccessful optimization query leaves the existing code in place.
  A required typing obligation needs a proof or an explicit checked path
  that establishes the fact at runtime. Solver timeout is an unknown result.

## Candidate directions

### Check explicit contracts and infer local facts

Use an ordinary value type together with a predicate, written schematically
as `{i : Int | 0 <= i and i < n}`. Start by checking explicit refinements on
function inputs and results, deriving facts from admitted tests and calls.
A call substitutes the same evaluated arguments into the precondition
and the result contract. The checker discharges the precondition and may
use the postcondition in the successful continuation. A branch inherits
its test outcome. A fact after a join needs justification on every incoming
path, potentially as a disjunction. An import supplies the checked contract
for the resolved definition and any premises it depends on.

A parallel candidate uses an opaque checked-index or window value. A
constructor performs the dynamic check and an accessor consumes the
resulting evidence. Compare this ordinary API with refinement checking
on several compositions. The API may be enough where the checked subject
travels as one value. Refinements should earn their cost by preserving
relationships across separately passed values and ordinary arithmetic.
Inference from a finite vocabulary is a later comparison once actual
annotation costs are visible.

### Select hypotheses per obligation

Limit both the predicate language and the hypotheses for each implication.
Form the goal over resolved value identities and observations. Begin with
the facts for those subjects and follow their dependencies through in-scope
guards, definitions, and instantiated contract facts. For `i < length(xs)`,
the chain `i < end` and `end <= length(xs)` belongs in the query even
though only the second fact mentions the collection. An unrelated module's
contracts and general library laws stay outside the query unless a proof
step needs them.

Every selected premise must be valid at the use site. Proving a goal from
a subset of valid premises proves it in the full context. A model produced
from the subset needs validation against the full applicable context before
it can support a counterexample diagnostic. A proof search may widen the
selected set within a budget or report the undischarged obligation. Compare
dependency-based selection with explicit premise selection and with all
in-scope facts. Record which imported contracts a successful proof used.

### Reuse a checked fact for branch reduction

Use a half-open window described by `0 <= offset` and
`offset + count <= length(xs)`. Inside the window, `0 <= i < count`
implies `0 <= offset + i < length(xs)`. A client can prove that its access
is valid. The compiler can use that same fact to eliminate the bounds
failure edge for the same immutable snapshot.

Proving the outcome of a test lets a rewrite select its reachable branch.
Deleting the test's evaluation also needs justification for its observed
effects, failure, and termination. A test that computes its bound using
an effectful call may still need to run. For mutable windows, begin with
immutable snapshots. [DN-0075](DN-0075-resource-guarantees-from-use-cases.md)
investigates which operations can invalidate a snapshot's relation to the
current resource.

## Evidence and experiments

Compare an ordinary checked-window API, explicit refinements, and local
predicate inference on an immutable collection example split across two
modules. Use the same index and window operations in each comparison.

- Accept an in-bounds index justified by a direct check and one justified
  by the transitive window facts. Include an imported result contract
  whose implementation the client cannot inspect.
- Reject the upper endpoint, a mismatched collection with an insufficient
  bound, and reliance on a fact from only one incoming branch. A failing
  or abortive operation must supply no normal-return fact on that path.
- Compare whole-context and selected queries as unrelated assumptions grow.
  Record query size, solver work, proof and counterexample outcomes, and
  annotation burden. Include a goal that requires widening or an explicit
  premise so the comparison can expose lost precision.
- Compare evaluation before and after removing a proven failure edge.
  Exercise an effectful or failing condition that must still evaluate.

A disposable prototype can test these comparisons using immutable inputs
and existing collection operations or a small model. Retain the cases,
measurements, and limits as design evidence. Discard a prototype
implementation unless a later proposal selects its semantics and evidence
boundary.

## Open questions

- Which collection observations should be built in, and how can a library
  establish additional observations usable by clients?
- Which proof results should travel through the module and Core boundaries,
  and what solver results or certificates must those boundaries trust?
- Where do explicit annotations, bounded inference, and explicit checked
  constructors each provide the clearest diagnostics?

[inference]: ../../spec/static-semantics.md#inference-and-rank-1-restrictions
[authority]: ../../spec/static-semantics.md#qualified-values-and-lexical-authority
[scalars]: ../../spec/static-semantics.md#machine-scalars
[operations]: ../../spec/static-semantics.md#primitive-operations
[modules]: ../../spec/static-semantics.md#globals-and-modules
[liquid]: https://patrickrondon.com/research/papers/liquid-types-pldi08.pdf
[klee]: https://static.usenix.org/events/osdi08/tech/full_papers/cadar/cadar_html/index.html
