# TASK-0090: Checked Synthesis at Source Holes

- ID: `TASK-0090`
- Status: active
- Related: [CP-0043](../proposals/CP-0043-checked-synthesis-at-source-holes.md),
  [DN-0074](../design/DN-0074-algebraic-indices-laws-and-program-calculation.md),
  [AD-0019](../decisions/AD-0019-verified-core-modules-and-incremental-cache.md)

## Dependencies

Reuse the current resolver, bidirectional elaboration and independent producer
validation. Apply the producer reuse rule in AD-0019 to recorded selections.

## Work

Recognize legal source holes and resolve candidate expressions at the original
occurrence. During typed lowering, check and choose a candidate under the
ordinary enclosing definition checks. Review and explicit choice use the
same compilation path. Link the selected, independently verified Core through
an importing source entry and exercise supported executable builds.

## Progress

The focused dependency fixture evaluates the selected expression and checks
the original producer bytes. CLI review reports the chosen Core and checked
or rejected alternatives. Replaying a recorded choice preserves selection
across a standalone executable build. Source cache hits for a producer with
holes require a selection record tied to that producer's checking context and
artifact hash. Admission checks the selection payload against the producer
envelope. Local newtype declarations and fresh scope expressions stay in
authored source so validation can authenticate their coordinates.

The review repair forms the provider request at the contextual checker entry.
Regressions cover nested and scoped result positions, repeated labels and
grouped offsets, standalone snippet grammar, active lexical evidence and
effect rows, unrelated module errors, and a dependency type change with the
same explicit selection.

The follow-up repair passes the checked tuple field type to a block ending
in a source hole, including during alternate checks. Typed request discovery
accounts for structural work separately from the candidate-trial limit. The
CLI regressions exercise tuple review, inferred-tuple rejection and replay of
32 explicit selections.

## Verification

Exercise the normal driver with an imported producer, two explicit choices,
a candidate that fails type checking, an effect or resource obligation, a
synthesis-disabled warm build, and the structured review output. Verify the
same selected Core on the supported executable path and check ordinary
compiler regressions.

A standalone build replaying the reviewed `right + 1` candidate returned
`30 : Int` while the source still contained `?body`. A fresh
`cargo xtask verify` gate for `959d777a` passed all seven stages with
3,749 tests passed and 81 ignored. Run `1796403035787562168-194` used
workspace-disk scratch space after the initial native test exhausted
temporary space. Retained integration evidence is pending.
