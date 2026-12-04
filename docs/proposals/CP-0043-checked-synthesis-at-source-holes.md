# CP-0043: Checked Synthesis at Source Holes

- ID: `CP-0043`
- Status: accepted
- Related: [DN-0074](../design/DN-0074-algebraic-indices-laws-and-program-calculation.md),
  [AD-0006](../decisions/AD-0006-front-end-semantic-boundaries.md),
  [AD-0019](../decisions/AD-0019-verified-core-modules-and-incremental-cache.md)

## Current behavior

Ash admits the expressions in its [source grammar][syntax]. A function body
must be supplied by source or admitted syntax expansion. The bidirectional
elaborator checks the body and emits typed Core. A module publishes a completed
lowered definition group and verified exports. Linkers and the evaluator
consume that representation. See [module linking][linking] and the
[Core validation boundary][validation].

## Proposed behavior

### Source positions and contracts

A source expression `?body` names a hole. The label is a lowercase identifier
immediately after `?`. In the first delivery, a named hole can occupy the
entire right-hand side of a source equation or the final expression of a
source-written block in a monomorphic global definition. The surrounding
annotation and checking context must supply a closed expected computation
type. A checked tuple supplies the corresponding expected type to a field
block whose result ends in a hole. The label identifies an occurrence for
review together with its module, enclosing definition and source location.
It binds no value.

```text
pub choose : (Int, Int) -> Int
choose (left, right) = ?body
```

When checking reaches the hole, it records the expected value type and row,
visible binders, lexical evidence and any enclosing obligations that depend on
the candidate. Forming this request establishes the context for checking a
candidate. Publication requires all candidate-dependent obligations to be
discharged in the completed module.

### Generation, checking and choice

During lowering, the source compilation driver requests an ordered, bounded
list of ordinary Ash expressions from a provider outside typed elaboration.
A source build uses automatic filling and has a bounded default provider.
Humans and language models can supply candidate snippets through the same
provider boundary. Lowering resolves and checks a candidate in the original
hole context. The surrounding definition's ordinary checks still apply to the
filled body, including exact row checking, value use, capture support and
authority where applicable. A candidate has access through the module's actual
imports and the hole's lexical scope. Candidate text may contain ordinary
expressions and blocks. Imports, module-level declarations and further holes
are outside the candidate form. Local newtype declarations and fresh scope
expressions in a snippet require authored coordinates for independent
verification. A snippet can use local types and scopes already available at
the hole.

Use the first candidate in provider order that passes checking unless the
caller has explicitly selected a candidate. Check an explicit choice against
the current context and report a failure if it no longer checks. In the example,
both `left` and `right` can check. Selecting one changes the result of the
function. Provider order is selection policy and carries no equivalence claim.

If synthesis is disabled or no candidate passes within the configured budget,
lowering fails at the hole and returns the available structured results.
Distinguish a rejected candidate from search ending without a solution. A
bounded search establishes only the candidates it found. Charge typed request
discovery to compiler work separately from candidate selection trials.

### Core and review

Source retains `?body`. Lowering emits ordinary typed Core for the selected
candidate with a causal origin at the hole. The producer's Core crosses
independent validation before it can be published or consumed. Linking and
execution use that Core through the existing paths. A filled hole introduces
no additional runtime operation.

Build review exposes the chosen snippet, the corresponding lowered Core,
other checked candidates and rejection reasons. Provide a structured result
so that an editor or language model can inspect candidates and submit an
explicit choice for another build. Review operates on the bounded candidate
set and can request more candidates. The driver owns the disable option and
review output. The provider does not publish Core or certify a candidate.

## Semantic delta

Add named holes at checked source expression positions. A source compilation
can now depend on candidate selection as an input to lowering. The selected
expression is checked in the captured source context and supplies the body
emitted as Core. The ordinary rules of the selected expression determine the
compiled program's behavior.

## Affected specification areas

- [Tokens][tokens] and [source grammar][syntax] for a named hole.
- [Local scope][scope], [expression typing][typing] and
  [globals and modules][modules] for the checking context and completion of
  candidate-dependent obligations.
- [Core lowering][lowering], [module linking][linking] and
  [validation][validation] for substitution, provenance and module publication.
- The [`ash` tool contract][tool] for candidate inputs, synthesis control,
  review output and cache behavior.

## Resulting specification truth

- An admitted source hole receives an expected computation type and contributes
  a lowering obligation at its source occurrence.
- A module containing holes becomes available to importers after all of its
  holes have selected, checked implementations in ordinary verified Core.
- Runtime evaluation follows the existing rules for the emitted Core.
- A reported checked candidate is valid in its reported context. Its validity
  does not establish equivalence to another candidate.

## Interactions

[AD-0006][front-end] supplies the checked elaboration entry, resolved binder
identities and source provenance. The default source path and review path
share the same candidate admission. Retain the selected expression and its
checking context as producer build inputs under
[AD-0019's selected-expression reuse rule][selected-reuse]. A disabled source
build with an unresolved hole reports failure even if an enabled build
previously filled it. Admission of an explicit source-free verified Core
artifact continues through the ordinary artifact boundary.

Compare a candidate check at the hole with replay of the enclosing definition
when candidate-dependent checks span surrounding syntax. Both approaches owe
the same complete checks before publication. Provider transport, the Core
review rendering and the cache record can be chosen against this contract.

## Non-goals

- This first delivery is scoped to the named source positions above. Generic
  contexts, macro-introduced holes and equations with fixed handler clauses
  have their own admission questions. Fixed handler clauses perform a
  resolver-side continuation lowering pass that would need to account for
  the selected candidate body.
- [DN-0074][design] carries forward algebraic index theories, law declarations,
  law-aware candidate search and law-justified optimization as follow-on
  changes. This delivery checks candidates using the existing type and effect
  system.
- Candidate generation is bounded. Completeness, equivalence grouping and
  optimization of the selected program require separate evidence.

## Required evidence

Use one production path from an actual source entry through a dependency
containing `?body`, candidate input, lowering, producer validation, import and
execution. Select `left` and `right` in the example with distinct argument
values. Confirm that the source bytes are identical across builds, the review
output identifies each chosen body, and the importing program observes the
corresponding result. Run this path through the ordinary `ash` command and a
supported executable build.

Exercise the same boundary with an ordinary effect contract. Show acceptance
of a candidate that fits the computation and rejection of an inadmissible
effect or resource use before module publication. Also reject an out-of-scope
name, a mismatched type, an invalid explicit selection and disabled synthesis.
Distinguish budget exhaustion from a rejected candidate in structured review
output. Exercise reuse with a retained choice and invalidate reuse when the
choice or checking context changes. Replay a recorded choice without asking
the generator to select again. Verify that a disabled source build cannot reuse
a fill to bypass its diagnostic.

[design]: ../design/DN-0074-algebraic-indices-laws-and-program-calculation.md
[front-end]: ../decisions/AD-0006-front-end-semantic-boundaries.md
[selected-reuse]: ../decisions/AD-0019-verified-core-modules-and-incremental-cache.md#producer-reuse-for-selected-hole-expressions
[tokens]: ../../spec/lexical-structure.md#tokens
[syntax]: ../../spec/syntax.md#grammar
[scope]: ../../spec/name-resolution.md#local-scope
[typing]: ../../spec/static-semantics.md#functions-and-application
[modules]: ../../spec/static-semantics.md#globals-and-modules
[lowering]: ../../spec/elaboration.md#effect-core-lowering
[linking]: ../../spec/elaboration.md#module-linking-and-entry-generation
[validation]: ../../spec/elaboration.md#validation-boundary
[tool]: ../tools/ash.md
