# DN-0082: Source-hole snapshots and candidate checking

- ID: `DN-0082`
- Status: exploring
- Related: [DN-0074](DN-0074-algebraic-indices-laws-and-program-calculation.md),
  [DN-0080](DN-0080-late-stage-0-readiness.md),
  [DN-0081](DN-0081-stage-0-laws-and-contracts.md),
  [CP-0045](../proposals/CP-0045-first-order-laws-and-contracts.md),
  [AD-0021](../decisions/AD-0021-revision-bound-compiler-services.md),
  [AD-0019](../decisions/AD-0019-verified-core-modules-and-incremental-cache.md)

> This note records an exploratory design.

[AD-0021](../decisions/AD-0021-revision-bound-compiler-services.md) records
the accepted compiler service contract.

## Question

Can the existing hole lowering supply a compact local goal and check several
proposed fills against one compiler revision, with the same result as ordinary
source checking?

## Context

Current named holes have admitted positions and a closed expected computation
type. The checker already asks its provider for candidates, resolves them in
context, checks the enclosing definition, and independently validates the
filled module before publication. Review gives an expected type and row,
typed bindings with permissions and support, lexical evidence, enclosing
checks, and index residuals. The module driver also retains and replays checked
selections. [Hole rules](../../spec/static-semantics.md#named-source-holes) ·
[Lowering](../../spec/elaboration.md#checked-source-hole-lowering) ·
[CLI review and replay](../tools/ash.md#source-hole-synthesis)

## Constraints

- Keep admitted hole and candidate positions. A source candidate can refer to
  an authored local nominal or Scope in its lexical context. Introducing a
  new local nominal or Scope still requires an authored source coordinate.
- Preserve enclosing usage, capture, support, phase, row, evidence, and
  inference closure checks. A local fill judgment cannot certify a complete
  module or entry while other obligations remain.
- Use the same names, dependency identities and checking policies as ordinary
  compilation. A client sees a description of a compiler-owned context.
  Checking never reconstructs authority from client-rendered facts.

## Proposed tool contract

### Snapshot and inspection

Capture a revision of the entry, named roots, source bytes, and exact
dependency inputs from disk. Selections are read-only overlays, supplied
explicitly. A revision includes the checking modes and the compiler basis.
The host can store immutable inputs and recheck with an overlay or retain a
checker checkpoint if the returned decisions are equivalent.

Identify a snapshot by its admitted workspace inputs, compiler/checking
basis, exact source revision, resolved module graph and dependency facts,
selected syntax/transformer inputs, and relevant modes and hole selections.
Identify a hole by module, source coordinate and label within that revision.
A bare label is ambiguous when repeated. For a live request, compare current
inputs before using the handle and report a changed input as stale. An
expired or unknown handle reports unavailable context. Results identify the
revision that supplied their inputs, including when a file changes after
the request has begun. Reuse shared read-only artifacts under the existing
matching-input rules.
[AD-0019](../decisions/AD-0019-verified-core-modules-and-incremental-cache.md#producer-reuse-for-selected-hole-expressions)

Expose the zonked expected value type and effect row, the entering Scope
phases and outgoing obligations where known, support and apartness relations,
and visible binders and lexical evidence by resolved identity. For example,
a hole may start with `S` live and require `S` to remain live on return.
Record enclosing origin-bearing index residuals separately. A closed
expectation may refer to a lexical Scope through its stable identity within
this request. Residual equations in the enclosing check may still need a
candidate substitution. Report why a hole's context was unavailable when an
earlier error or unresolved expected type prevents reaching it.

For each visible binder, expose its nominal or structural permissions and
the residual obligations known at the site. Show “use once” or “at most once”
for the hole only when the enclosing checker can establish that remaining
requirement. A linear binding already consumed on a path cannot be treated
as an extra obligation to spend inside the hole. Branches, captures and
other holes may leave demand relations contingent. Retain the enclosing
checks in that case. Include active preconditions, normal-return goals and
authorized law instances with their subject, proof status and premise IDs.
[DN-0081](DN-0081-stage-0-laws-and-contracts.md)

### Relevance and rendering

Return a compact display projection of the full visible context.
Seed reachability with the goal, phases, evidence, residual equations,
and enclosing obligations that can change candidate admission. Always
include mandatory use constraints. Follow resolved binder and premise
dependencies, including callable producers, guards, intermediate bounds
and selected law instances. A variable of a different type may produce
the expected value. A premise mentioning a different subject may lead
to the needed bound. Type or nominal name reachability alone misses both.
All candidates check in the full checker context. A projection reports
its coverage and offers bounded expansion on the same revision. Measure
roughly 50 lines as a readability target, with an explicit size bound and
continuation when essential facts and useful context exceed it.
[Premise selection](DN-0073-refinement-types-and-local-entailment.md#select-hypotheses-per-obligation)

Render from canonical checked types and normalized indices. Give local
binders, shadowed names, rows and tails, lexical support such as `@{S}`,
Scope phases, trace order, and sorted dimension terms stable display
conventions. Return structured facts with stable schema fields and a
human-readable rendering. Separate subject IDs from aliases and retain
source spans, the owning diagnostic code and related origins. Test repeatable
ordering across cold, warm and concurrently scheduled trials.
[AD-0010](../decisions/AD-0010-human-diagnostic-presentation-and-localization.md)

### Candidate trials

Accept a bounded ordered list of ordinary expression snippets. The compiler
parses and resolves each snippet in the hole's source context. Snippet text
serves both external clients and future internal generators through the
existing candidate boundary. Freeze other selections in the request and
state which obligations are still open. One trial can determine a candidate's
failure locally or in the enclosing definition. Where checking depends on
another unresolved hole, report that dependency. To claim a module is ready
for publication, replay the full set of selections through the ordinary
producer check, inference and usage closure, and independent Core validation.

Support bounded concurrent trials over the same read-only revision. Use
sequential trials as the reference. Give each trial its own mutable
substitutions, demand/evidence state and diagnostics. Budget count, input
size, memory, and work for both the batch and individual trials. Reserve or
assign deterministic shares so scheduling cannot change the winner. Return
reports in input order. Select the least input index whose trial checks once
every earlier candidate has been conclusively rejected in the same context.
A pending, canceled, budget-limited, or sibling-blocked earlier trial leaves
the selection incomplete. Distinguish rejected candidates, an
unreached hole, another open obligation, and unchecked or exhausted trials.
Preserve the first owning diagnostic on each failed trial. When an admitted
trial relies on assumptions, return the applicable trust status under the
snapshot's policy. Keep write effects out of trials. A selected fill goes
through explicit replay to become a publishable artifact and may be retained
by the existing cache path. Bind the replay to the checked revision, hole,
candidate, and frozen sibling selections. When the request targets current
inputs and they differ, report the selection as stale.

### Selection and replay

A selection returned by the service binds the revision, exact hole coordinate,
ordered candidate position and text, and digest of its fixed sibling choices.
The service issues a selection only for a conclusively checked trial. A
selection can add one fill to a revision. Applying it checks its binding and
produces the revision with the new selection included. Inspect or fill the
next hole using that revision. The server keeps both revisions immutable
while their handles are live.

A saved replay stores the exact inputs or their fingerprints alongside the
selections. Exact replay requires a matching compiler, sources, import graph,
evidence, syntax inputs, policy, and other selections. A client may supply
the same snippets as ordinary new checking inputs after an edit. Those inputs
take the full normal checking path and receive results for the new revision.
The persisted replay is portable checking input and carries no Core admission
authority. A complete selected entry must still cross module publication,
linking, and independent Core validation.

## Evidence and experiments

- Compare complete checks, source review, the projected query, and replay using
  the indexed `Plan` fixture. Include both a candidate that solves an authored
  residual and one that introduces an unresolved equation.
  [Algebraic-index tests](../../tests/algebraic_indices.rs)
- Exercise duplicate labels, shadowing, active exact evidence, lexical
  nominals, Scope phase changes and apartness, and a row mismatch. Test
  linear omission and duplication, affine omission and duplication, and a
  binding whose available demand changes with a prefix or alternative.
  [Current hole tests](../../tests/module_cli.rs)
- Compare full and compact context on a fill needing a callable producer or
  an indirect premise. Include omitted irrelevant imports and an explicit
  expansion. Check that the selected view and its ordering never change
  candidate admission.
- Reorder completion so a later valid candidate finishes first. Compare
  serial and parallel results, including exhausted quotas, cancellation,
  combination failures, and two simultaneous requests using different
  selections. Edit a source, an import, or selected syntax between calls.
- Verify that unsuccessful trials and unresolved skeletons yield no published
  module, and that replay, cache reuse, and disabled synthesis preserve the
  current validation boundary.

Measure response size, missing premises, decision parity, work, and latency
through the delivered inspection and checking paths. Retain those results
with the connected acceptance evidence.

## Open questions

- Can the existing checker expose partial use and phase obligations precisely
  enough to generate useful candidates without saving mutable inference?
- What other-selection context can be included cheaply when two holes in
  one definition interact?
- Which schema and freshness guarantees are sufficient for both the MCP
  adapter and a later Ash-written searcher?

The [Hazelnut Live model](https://arxiv.org/abs/1805.00155) motivates exposing a
hole's context. Ash's publication rule still requires the hole to be resolved
before execution. The proposed query requires no live evaluation around holes.
