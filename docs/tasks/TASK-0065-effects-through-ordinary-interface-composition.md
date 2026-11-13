# TASK-0065: Effects and Resources through Ordinary Interfaces

- ID: `TASK-0065`
- Status: active broader replacement; bounded foreign Scope summary repair implemented
- Related: [CP-0032](../proposals/CP-0032-row-indexed-handler-contexts.md),
  [DN-0063](../design/DN-0063-resources-through-typed-capabilities-and-handlers.md),
  [TASK-0066](TASK-0066-effects-resources-syntax-and-dx.md),
  [TASK-0063](TASK-0063-effects-as-interfaces.md),
  [TASK-0064](TASK-0064-retire-redundant-effects-contracts.md),
  [AD-0006](../decisions/AD-0006-front-end-semantic-boundaries.md),
  [AD-0007](../decisions/AD-0007-typed-core-dialects.md).

> The user authorized token evaluation and step 4 implementation on 2026-11-12.
> CP-0032 bounds the initial nominal-usage and qualified capture/fresh authority
> slices. The broader replacement
> remains incomplete; this task does not define its missing semantics.

## Dependencies

Implement the [authorized initial slice](../proposals/CP-0032-row-indexed-handler-contexts.md#authorized-initial-nominal-usage-slice)
under the [execution plan](explicit-linear-tokens-plan.md). The rest of the
shared foundation transition still requires complete contracts in CP-0032.
Specify ordinary callable/interface contracts, lexical service
selection, retained dependencies, backing validity and completion. Select the
required general type-system support and state admitted/rejected compositions,
retained restrictions and the known usage gap. Missing semantic rules return
to the shared design and proposal, not local implementation decisions.

The user's subsequent instruction authorizes the
[qualified capture/fresh authority extension](../proposals/CP-0032-row-indexed-handler-contexts.md#authorized-qualified-capture-and-fresh-authority-slice)
under its [connected execution plan](qualified-capture-and-fresh-authority-plan.md).
The [design contract](../design/effects-logic/qualified-capture-and-fresh-authority.md)
records actual capture, lexical support, fresh authority, native assumptions
and actual completion. It replaces the initial slice's capture rejection only
where the connected new rules are implemented and independently validated.

This base is independent of new effect/resource sugar and expansion-oriented
DX. Explicit Ash values, functions, interfaces and continuations must establish
the cases below without `effect`, `perform`, `handle`, `resume`, `discard` or
`let mut` expansion. Ordinary diagnostics and provenance still apply.
[TASK-0066](TASK-0066-effects-resources-syntax-and-dx.md) owns the later sugar
and DX work and cannot be a completion dependency of this task.

Resources guide the effect contracts from the first slice. Agree their shared
producer/consumer boundaries and one production acceptance path before choosing
ordered implementation slices. Neither every capability-row feature nor full
usage typing is automatically required; justify the selected general rules
with actual resource/effect cases. A temporary close/Store bridge is not a
default prerequisite: name its consumer and compare direct replacement first.

Before launch, independently review the delivery map, reuse assessment and
whole remaining estimate, including review, integration, native/image checks,
retirement and checkpoints. Name the developer, reviewer, QA, integration and
acceptance owners, first full-gate checkpoint and actual `main` start pin.
The initial branch, owners and checkpoint are recorded below. This does not
launch the remaining foundation without its concrete contracts.

The 2026-11-13 instruction authorizes the
[sequential continuation-control slice](../proposals/CP-0032-row-indexed-handler-contexts.md#authorized-sequential-continuation-control-slice)
under its [execution plan](continuation-control-plan.md) and
[implementation contract](../design/effects-logic/ordinary-continuation-control.md).
Reuse existing Amb/minimax/native examples to discriminate missing rules.
Start with fixed-permission ordinary interfaces and record unsupported abstract
receiver contracts; no broader quantification is silently admitted.

The following instruction authorizes the
[generic-capture/coroutine slice](../proposals/CP-0032-row-indexed-handler-contexts.md#authorized-generic-capture-and-coroutine-slice)
under its [plan](generic-capture-and-coroutines-plan.md) and
[design/experiment contract](../design/effects-logic/generic-capture-and-coroutines.md).
Compare actual inference and ordinary environment representations before adding
type forms. Coroutine fixtures provide sequencing, usage, lexical-support and
mandatory-completion pressure. Root also prepares a separate wholesale legacy
resource deletion catalogue; no replacement resource builtins are required.

## Work

1. Complete the joint contracts in DN-0063 and CP-0032. Write explicit ordinary
   interface/function examples and their accepted/rejected contracts before
   relying on source sugar or a compiler-owned context/owner mechanism.
2. For each needed general type or runtime extension, name its rule, inputs,
   exported facts, consumer and evidence. Distinguish Ash-authored policy from
   general low-level operations. Do not silently add a resource category,
   hidden function conversion or second callable form.
3. Prepare a fresh refactor from current production `main`, with selective
   salvage from frozen TASK-0063. Inspect row/interface, allocation, evidence,
   image and validation changes independently of worker assumptions. Preserve
   the frozen tree and classify every reused patch by its actual obligation.
4. Agree ordered connected slices through the common interfaces. Establish
   explicit operation/continuation composition and real lexical resource
   backing early, including completion and negative escape cases. Component
   fixtures are supporting evidence, not production acceptance.
5. Retire obsolete mechanisms with their verified consumers and replacements.
   Record the boundary for current source syntax, resource machinery, cleanup
   and Store that remains. Reconcile shared analysis with independent Core
   validation; do not waive either obligation or reconstruct opaque bodies.
6. Retain implementation, tests, specification changes and reviewed evidence
   together. TASK-0063 becomes superseded only after replacement contracts and
   plan are accepted; TASK-0064's residual scope or retirement is explicit.

### Boundary agreements required before launch

These are planning agreements for the governing proposal, not additional
language semantics or a selected representation.

| Producer and consumer | Agreement to record |
| --- | --- |
| Explicit Ash declarations to ordinary calls | Callable types, answer quantification, interface evidence, rows and intended mismatch diagnostics; one contract per function. |
| Lexical service bindings to helpers and closures | Actual service values and identities; invocation-supplied versus deliberately retained services; scope and selected continuation boundary. |
| Resource implementations to access and dependent values | Acquisition, many allocations, backing, captures, access relations, release authority and general validity/escape contracts. |
| Admitted continuations to completion and current Store consumers | Normal return, resume, abandonment, clause suffixes, unfinished completion and actual owned work; retained restrictions and usage limits. |
| Construction to storage | Real allocation effects, selected provider, evaluation/initialization order and residency of closures, aggregates and evidence. |
| Published modules to imports and linking | Schemes, evidence, dependencies and scoped obligations; complete relocation and opaque reuse. |
| Core construction to validation, transforms and images | General type/evidence rules, retained operational contracts, independent validation, provenance, bounded rejection and compiler/runtime correspondence. |

### First connected checks

Start with a checked imported helper passing service evidence and an explicit
continuation. Exercise the operation method, continuation call and remaining
method work through module publication, linking, Core validation and execution.
Show ordinary reply/helper/answer types, including `Unit` followed by an `Int`
answer, without requiring equality of all three.

Extend the same path to a genuine lexical arena backing at least two mutable
objects. Include valid outer backing, a rejected younger escape through a
returned closure/evidence, invocation-supplied and deliberately retained
services, and delayed read versus snapshot. Restrict or decompose access while
recording that the original value remains usable under unrestricted usage.

Test normal completion, resumption and admitted abandonment, disposal order,
post-resume method work and unfinished completion. A small non-memory disposal
case must use the same general contract. Classify double invocation and escape
under the named usage gap and actual retained restrictions. A nominal-wrapper
reader, a Source refusal, or an unconsumed Core fixture is not this evidence.

## Progress

### Foreign Scope summary repair, 2026-11-13

The user authorized the next slice after the accepted local main merge:
repair ordinary foreign Scope summary publication. The starting branch is
`codex/explicit-linear-tokens` at
`5d27791cd729065a936e55ee44081ba003e220ca`, with a clean checkout.
The [merge acceptance](../../target/codex-main-integration/verification/acceptance/final-acceptance.md)
records seven fresh stages, 146 targets and 4,761 passing tests. It accepts
that integration only; the broader replacement criteria below remain open.

This is a correctness repair under the existing
[foreign-abstract declaration](../../spec/static-semantics.md#source-foreign-declarations)
and [module-summary](../../spec/static-semantics.md#globals-and-modules)
rules, with no new type form or semantic permission. Bare declarations and
private factories must not depend on an unrelated public factory to retain
the representation facts needed for publication. Three failing regressions
confirmed the missing-root diagnosis. The repair scans stored canonical
representations with the existing paid nominal-identity walker before hidden
fact selection. Authentication, visibility and the query registry are unchanged;
no transitive worklist or broader registry fallback is introduced.

The developer is `verification_writer`, the independent reviewer is
`verification_reviewer`, and root owns coordination, task documentation and
acceptance. The developer is the sole product/test writer and Cargo operator,
using one job and the compatible `target/codex-qualified-capture` cache.
Evidence belongs to `target/codex-foreign-scope-summary/verification`.
No push or main movement is included. Macro-coordinate transport, executable
phase linking, new capture rules and legacy deletion remain outside this slice.

The independently reviewed boundary agreement is:

| Producer and consumer | Required transfer and check |
| --- | --- |
| Checked canonical representation to summary dependency selection | Retain its actual nominal dependencies before filtering the available checked facts. Preserve defining identity, parameters, kinds, origin and representation provenance; do not import a broader registry or grant a name-based exception. |
| Published summary to intrinsic usage and opaque import | Supply the hidden facts needed by the existing query while preserving constructor and representation visibility. Exercise bare, private-factory and public-factory providers through real publication and opaque consumers. |
| Linked program to independent Core, transforms and images | Preserve the admitted qualified/Scope/foreign facts through existing consumers. Reuse suitable connected fixtures and retain precise malformed-metadata and ownership refusals. No source-body reopening supplies a missing summary fact. |
| Dependency traversal to bounded failure and publication | Charge actual work on the existing ledger, preserve caps and failure causes, and publish neither a module nor summary on failure. Check refusal and a fresh successful retry where this path exposes a controllable boundary. |

Ordered work and completion checks:

1. Reproduce the original bare/private failures and retain the public-factory
   comparison. Trace the missing fact to its first producer and independently
   review the smallest repair before changing production code.
2. Implement the dependency-closure repair. Check opaque imports, visibility,
   exact representation authority and bounded failure alongside the regression.
3. Verify affected summary, native/Scope, independent Core, transform and
   image consumers; run formatting and affected Clippy checks. Freeze the
   reviewed inputs and retain commands, results and precise evidence scope.
4. Resolve independent findings, retain the verified change and read back its
   bounded acceptance. Keep the other integration limits and broader foundation
   obligations explicitly open.

The [bounded repair outcome](../../target/codex-foreign-scope-summary/verification/final-acceptance.md)
owns final lint, independent review and retained-commit status. Focused tests
pass on the repaired product: 2,437 library tests and 121 tests across nine
affected integration targets, for 2,558 outer test passes across ten targets.
Six nested library child summaries are excluded. The checks include:

- Bare, private-factory and opaque-import foreign Scope declarations execute
  to `42`; the public-factory comparison remains valid. Transparent and opaque
  newtypes verify that the dependency comes from the shared representation
  carrier rather than a privileged foreign-type spelling.
- An authentic summary retains exactly the needed hidden canonical Address
  header while keeping the foreign type opaque and constructorless. Five
  mutations refuse missing dependency, changed Scope kind, changed canonical
  support, changed representation and changed provenance. The support mutation
  keeps its original written provenance; it is not the separate header test
  described below.
- The existing root walker costs four units for this qualified Address
  representation, after the map-entry precharge. Prefixes `0` and `17`,
  insufficient allowances, whole-freeze one-short refusal and fresh exact
  retries check cumulative work and unchanged source-Arc counts.
- A provider without an exported Address-bearing helper reaches an opaque
  consumer, independent Core, both supported transforms, fresh independent
  validation and checked-image restoration/evaluation after its temporary
  Source files are deleted. The library also refreshes all three existing
  transformed/source-removed native controls and the original small-stack
  stress case.

The first full library diagnostic passed 2,435 and failed two fixture directory
creations with `AlreadyExists`, before their semantic checks. A fresh task-owned
`TMPDIR`, explicitly recorded per command, resolves the sandbox PID-reuse
collision; the complete rerun passes 2,437. Old directories remain untouched.
No unrelated fixture or production workaround is added.

A separate [summary-reauthentication observation](../../target/codex-foreign-scope-summary/verification/unique-header-support-reauth-observation.json)
remains open: erasing the unique exported nominal header's support while
retaining its canonical representation and provenance is accepted by isolated
summary reauthentication. The unchanged authenticator has no corresponding
unique-header mirror check. Its fields are private, and this Rust-test mutation
does not establish a forgeable Source path or a Core/image/runtime safety
counterexample. Source/Core foreign-declaration correspondence separately
compares support and representation against reconstructed source, and checked
images separately compare exact expected facts. The original failing mutation
receipt is preserved; it is not relabeled as a language rejection or silently
counted as a passing guard. Repairing that helper-local consistency gap is
outside the selected dependency-root fix.

The initial conditional estimate for this complete bounded chain is roughly
1.5–3 active hours, including reconstruction/RED, repair, connected checks,
lint, review and acceptance. The exact model runtime is unavailable; the range
depends on confirming the existing diagnosis and reusing suitable consumer
fixtures. Revise it if the actual repair crosses additional boundaries.

This delivery requires focused verification and independent review, rather
than automatically repeating the preceding full gate. The next fresh full
gate is due at the next combined summary/linker checkpoint before its dependent
deliveries advance, or before integration into main, whichever occurs first;
root owns that checkpoint and the developer runs it. Escalate this slice to a
full checkpoint if investigation reveals broader changes. The earlier full
gate does not verify the new inputs.

### Main integration, 2026-11-13

The user explicitly authorized merging current remote main into this branch
and resolving all conflicts before further foundation work. The complete
pre-integration working tree is protected by checkpoint
`a06ef8423fe338b11f9f7513289649282e86b098`, whose tree
`219d3307d0d3883a95a5e5c9ee0f4bfdc8bbad63` matches all 9,974 inputs of the
accepted generic-capture milestone. Original index bytes, status, binary diffs
and a canonical-file archive remain in the ignored integration evidence.

Remote main is pinned to `368d9ca43525601f8bd1046b3a1f9b514beb972c`, the
completed declaration-macro implementation. The real common base is
`f63d7a1e809043ddecaf8d619a0805c9f5759afe`. The actual merge initially has
23 conflicting paths: 12 documents, two specifications, eight compiler files
and architecture tests. Preserve macro dispatch, generated origins, checked
owner/image reconstruction and evaluator frames together with qualified
types, Scope/native authenticity, evidence and continuation metadata. Review
auto-merged consumers as well as textual conflicts. Main's retired macro
proposal and execution plans remain retired; Git preserves their history.

The same developer owns Git mutations, product integration and all Cargo work;
root owns documents/specifications and acceptance, and the same independent
reviewer owns plan, resolution and receipt review. Use one Cargo job and the
compatible `target/codex-qualified-capture` cache. Evidence belongs to
`target/codex-main-integration/verification`. Resolve and review the connected
parser/provenance/image/evaluator/architecture boundaries, run discriminating
interop and regression controls, then freeze all repository inputs for seven
fresh stages and an independently audited retained merge commit. The earlier
gate accepts its original tree only. This authorization does not publish the
branch, modify local main or close the broader foundation.

The initial conditional forecast is 2–4 active hours for reconciliation and
review, plus approximately 30–60 minutes of serial focused/diagnostic/lint,
final-gate and audit work with compatible caches. Allow 4–8 active hours if
cross-feature semantic failures appear. The 15–30 minute final-gate slot is
only one component; upstream's larger macro corpus can change its duration.
These are estimates, not delivered progress or acceptance.

The resolved walkers traverse qualified shapes, support/type names,
computation authority and lexical Scope bodies on their existing work ledgers.
Checked image admission carries Scope Method formals through inventory,
encoding, owner reconstruction, decoding and registry subsetting. Admission
requires the declaring Method, formal ordinal/ID, catalog kind and original
owner/slot/origin to agree; broader implementation coverage cannot supply that
authority. The checked expansion-Interface helper keeps its Type-only bound.
This does not classify handwritten Source Interface behavior.

The unchecked image reader retains its refusal of Method-local formals after
catalog decoding moves earlier. Separate expected-fact comparison does not
convey the private checked-image proof. Genuine Method/Scope positives use
checked restoration with their actual expectations and quote coordinates;
ordinary nominal/global image controls retain their supported path. Concrete
MethodEvidence now has a checked round-trip/execution control instead of the
obsolete unsupported-profile expectation. The architecture inventory preserves
all 47 controls and their profiles, following moved quote-site ownership and
shifted lexical-block selectors.

Three measured limits remain outside this merge's repairs:

- Foreign abstract-source authentication reparses raw declarations without the
  selected declaration-macro context. A mixed invocation can fail before
  foreign coordinate and representation authentication. Supporting it needs
  authenticated admitted-coordinate transport, preserving exact source,
  module, declaration order, formal/kind/origin and representation obligations.
- Qualified graphs containing generated declarations can retain compiler-private
  Syntax host bodies in the runtime graph. Final elaboration then refuses the
  host's `Ops.capture` Request. Phase-aware executable-fragment linking must
  preserve actual runtime imports, definition-context helpers, nominal and
  evidence facts, and surviving quotations. Module spelling cannot establish
  privacy, and the existing Request/handler checks remain required.
- A bare public foreign Scope declaration, or the private-factory comparison,
  can fail summary publication with `InternalInvalidState`. The actual owner is
  a deferred-representation intrinsic-usage query, mapped through invalid type
  provenance. A pinned older copied compiler reproduces both failures and the
  public-factory success; it is not the exact checkpoint acceptance executable.
  The corresponding summary slice is unchanged from the checkpoint. Missing
  representation dependencies in retained query roots are a supported static
  diagnosis, not a verified repair. Preserve these inputs as an existing
  publication bug, not a language rejection or a fixed case.

The discriminating controls keep the supported public-factory execution,
precise foreign-coordinate and Syntax-host refusals, written-bound cause, and
an unqualified generated two-formal declaration beside a closed foreign symbol
that validates independently and returns 42. These do not establish arbitrary
macro/qualified/foreign composition. The
[integration outcome](../../target/codex-main-integration/verification/acceptance/final-acceptance.md)
will record frozen focused results, the retained merge identity, the fresh full
gate and independent acceptance. Earlier Lean/C evidence transfers only for
its unchanged component sources. Broader foundation acceptance stays open.

The first retained-tip gate exposed four accounting-test mismatches. The Core
fixture's independent formula omitted 12 public-header lexer lookaheads.
Import fixtures must exclude both the two-unit admitted-coordinate preparation
and the later qualification query when selecting an earlier candidate cutoff.
Their successful totals stay unchanged. An isolated short query and exact
retry establish the partially spent suffix for precise cumulative equality.
The repaired controls retain candidate/provenance/query causes, source spans,
exact allowances and retry checks. Only tests change; production charging,
phase order and resource limits stay unchanged. All four focused controls and
the subsequent full workspace diagnostic pass. That diagnostic does not
replace the required fresh seven-stage gate at the amended merge tip.

### Generic captured-support and coroutine launch, 2026-11-13

The preceding sequential-control milestone is locally accepted at
[run 1794547689705180306-3](../../target/codex-continuation-control/verification/run-1794547689705180306-3.json):
seven fresh stages, 123 targets and 4,117 passing tests. Root and the same
independent reviewer audited all 9,947 inputs and retained its
[bounded outcome](../../target/codex-continuation-control/verification/acceptance/final-acceptance.md).
That immutable record remains valid for its prior inputs, not this new delta.

The new user instruction authorizes the proposed next route and adds coroutine
fixtures around ordinary effect interfaces and explicit continuations. Root
owns governing docs, the legacy-removal inventory and acceptance; the same
developer remains sole product writer/Cargo operator, the proof author owns a
disjoint selected extension and the same reviewer remains independent. The
[plan](generic-capture-and-coroutines-plan.md) records the connected delivery
and fresh-gate checkpoint. There is no commit, publication or merge permission.

The first checkpoint compares written bare closures, inferred closures and
nominal environments with closed code. It distinguishes annotation, inference,
representation and missing checking rules. In particular, symbolic support is
not a general Names carrier: an actual closed code value may mention a Scope
without retaining supported storage. New capture admission must not erase that
dependency under substitution. Product rule selection and the complete-chain
estimate follow this measured checkpoint; no new quantifier is assumed at launch.

The [first 16-case checkpoint](../../target/codex-generic-capture/verification/representation-checkpoint/receipt.json)
now passes scalar, inferred concrete View/aggregate and generic nominal
environment cases. Generic written/inferred closures still reject. The latent
Names void-returning closure rejects while its nominal carrier passes. There
were no product edits or rebuilds for this comparison. The developer estimates
6–10 active hours for the complete bounded chain if the candidate rule suffices,
or 10–16 if another transport/formation rule is needed; the plan keeps its
assumptions and the observed 11.2-minute prior gate separate from completed work.

The bounded [generic substitution kernel](../design/effects-logic/GenericCaptureSubstitution.lean)
has passed independent semantic and receipt review: 45 new theorems, 236 across
seven files, Lean 4.33.1 with warnings denied and standard axioms only. The
[receipt](../../target/codex-generic-capture/verification/proof/receipt.json)
also checks the inherited 191-theorem sources unchanged. Typed environment
closing, independent Names carriers and current-rho entry validity are proved
for its fixed-U identity grammar; lambda calls, effects and compiler/native
correspondence remain outside it. Five initial Source controls and five
independent Core controls now pass. The broader library diagnostic passes
2,011 and fails five existing bare generic callback fixtures; it is not a
successful gate. Both the new transformed/source-removed native coroutine
`(151,140,160,135,true)` and the preceding native resource controls pass in that
run. The scalar coroutine checkpoint independently observes two yields,
delegation, interleaving, method suffixes and three linear-use refusals.

The generic contextual-callback row test needs an explicit bound retaining
support(T). Root and reviewer selected the
[existing-atom spelling](../proposals/CP-0032-row-indexed-handler-contexts.md#selected-support-projection-spelling)
before parser implementation. Its full T result remains a Names carrier. The
other void-callback fixtures use concrete contracts or a full actual carrier
while retaining their original evidence/publication/row assertions; projection
alone is insufficient. The private inference lifecycle and provenance batch
passes 14 focused controls; the 12-test Source checkpoint passes, including
raw nominal/aggregate factories and the correctly refused projected/legacy
handler combination. The later
[library diagnostic](../../target/codex-generic-capture/verification/library-projection-green-2.log)
passes all three transformed/source-removed native controls, including new
concrete View and aggregate raw-factory instantiations, then aborts in the
existing 256 KiB deep-recursive-group test. The narrow direct-dispatch repair
now [passes the unchanged stress](../../target/codex-generic-capture/verification/deep-stack-green-1.log):
8,000 members, 256 KiB stack and the original work cap. It removes a retained
fixed dispatcher frame without changing task order or semantics. Remaining work includes expanded
independent Core substitution controls and connected newtype/pattern/export
consumers, the complete library/workspace diagnostics, reviewed documentation
and the frozen seven-stage gate.

The projected-newtype consumer test finds an unconditional qualified-type
refusal in resolution's representation-cycle walk, before inference. The
developer owns transparent shape/provenance traversal with unchanged kind,
cycle and work obligations. It requires no new inference or permission rule.
Keep concrete newtype/pattern controls, export-summary method substitution and
nested interface-head substitution distinct in the acceptance evidence.
The fixed-payload coverage control also localizes nominal projection failure
misreported as `WorkLimit`; its repair uses the authenticated registry on the
existing coverage ledger. Retained-fragment relocation stays a separate pure
identity mapping. The developer owns both remaining transport repairs and the
same reviewer checks their causes and failure accounting.
The actual retained-method failure is a Source-owned `checked_value_type`
snapshot whose shape zonks to Host while rho retains a private marker.
Normalize selection snapshots before publication and retain the existing
builder normalization/guards; keep the real module/method, pending-refusal and budget-prefix
regressions. Relocation must continue rejecting leaked private IDs.
The [15-test Source checkpoint](../../target/codex-generic-capture/verification/source-projection-green-9.log)
now passes the data/newtype payload, qualified-cycle and method-publication
controls. Direct private snapshot/budget controls, nested projected heads,
nonempty export mirrors and local-pattern comparisons remain in progress.
The nested-head reduction retains explicit qualified implementation-head
restrictions: scope admission alone cannot establish matching and overlap after
metadata substitution. Candidate prerequisites retain their separate current
admission restriction; the head-overlap example does not prove the same policy
is necessary for prerequisites. Give these cases Source-owned diagnostics.
The ordinary `Keep<Carrier<T>>` candidate passes independently; its projected
relay reaches a separate Source requirement-owner substitution/debt gap. The
developer owns that existing-contract repair, with no new matching rule.
The publication-prefix/retry regression additionally finds a destructive
selected-occurrence drain on failure. The developer owns charged staging before
commit, no partial catalogue publication and preservation of retry obligations;
spent work remains charged. The same reviewer checks the repair.
Locally inferred projected constructor patterns retain a Source-owned request
for an expected pattern/parameter type. Standalone unrestricted Plain inference
and fixed/annotated projected forms stay positive. This is a contextual inference limit, with no
new latent-body/authority queue or pending validity grant.
The latest [Source checkpoint passes all 19 controls](../../target/codex-generic-capture/verification/source-projection-green-14.log),
including those graph-context and lawful-prerequisite comparisons. The
[private lifecycle/publication checkpoint passes 17](../../target/codex-generic-capture/verification/projection-lifecycle-green-10.log).
The [complete library checkpoint passes all 2,040 tests](../../target/codex-generic-capture/verification/library-projection-green-4.log),
including all 12 direct Core controls, ordinary projected-requirement transforms
and refreshed native/stack controls before the final row-normalization repair.
The final borrowed callback inventory entry is recorded; complete workspace
verification and the frozen gate remain outstanding.
The valid [row RED control](../../target/codex-generic-capture/verification/row-projection-zonk-red-2.log)
finds two intermediate Type-zonk defects after authenticated row expansion:
a solved projection survives and an unresolved projection reports pending=false.
RowArg and strict builder controls pass; no publication leak is established.
The one-pass reorder after ordinary Type/row normalization now
[passes all five focused controls](../../target/codex-generic-capture/verification/row-projection-zonk-green-1.log),
including pending status and every-short/fresh/same-elaborator retry budgets.
The [all-feature workspace diagnostic](../../target/codex-generic-capture/verification/workspace-diagnostic-2.json)
compiled every target and passed the direct Core, requirement-transform and
three native controls before the unchanged deep-recursive-group test aborted.
Independent GDB readback identifies a retained 36,800-byte generic dispatcher
frame under `CheckFunction`, followed by the existing function/block scheduling
and type/row traversal. It does not identify recursive repetition or establish
that the row reorder caused the stack failure. The reviewed direct dispatch to
the existing function-check helper preserves payload, task order and limits.
The [unchanged all-feature stress passes](../../target/codex-generic-capture/verification/deep-stack-all-features/green-1.json):
8,000 members, 256 KiB and the same 104,626 measured constraints.
The [next workspace diagnostic](../../target/codex-generic-capture/verification/workspace-diagnostic-3.json)
passes all 2,045 current library tests, including native and stress controls,
20 main tests, 47 architecture checks and eight checked-wrapper tests. It then
finds one cleanup integration failure: generic discard expected 14 but receives
a Source usage diagnostic; the other ten cleanup tests pass. The developer and
same reviewer locate the first owner in `function_value_qualification`: the
implicit cleanup callback claims empty support while retaining `support(T)`.
This occurs before handler checking. Their reviewed two-line Unit-payload
adaptation preserves `run<T>: T -> Int ! Log<T>`, both Int/Bool substitutions,
the single discard site, handlers and result 14. Retain the exact original as
a Source usage negative; no compiler or handler-admission rule changes. Later
integration targets, complete workspace verification and the frozen gate
remain pending.

The [complete integration-only diagnostic](../../target/codex-generic-capture/verification/integration-diagnostic-1.json)
runs all 121 metadata-selected integration targets without fail-fast: twelve
tests fail across nine targets, with all 9,974 repository inputs unchanged.
Four reviewed fixture repairs preserve indexed cleanup, generic row forwarding,
curried abstract evidence and transformed live-resource evidence while stating
honest capture contracts; the cost inventory also needs its already derived
publication formula mirrored as eight rather than three. These are component
repairs, not a successful workspace gate.

The nested-function case is distinct: plain `fn(left) { fn(right) { left } }`
queries an unresolved captured actual before local generalization, without
explicit qualified graph activation. It is a producer inference boundary, not
the active-graph Plain-pattern limit or evidence that the function is untypable.
The developer and reviewer are testing whether unpublished fixed-U, unscoped
capture debt can reuse existing generalization and zonking. The first disposable
producer probe does not activate: its `infer` flag controls effect rows and is
false for every check-mode lambda, even when its expected type was a fresh
inference variable. The measured flags are infer=false, scoped=false, U and a
fresh captured actual. Separate capture inference from row inference only for
an authenticated, genuinely unsolved expected Type before function exposure;
written bounds and solved aliases must stay in check mode. This next probe has
not established candidate-kind admission. No general kind waiver, genuine
binder registration, empty support or body-authority queue is selected. Keep
the exact original inference obligation and its capture-free/known-input
controls separate from the remaining resource/evidence fixture investigations.
The public-factory comparison additionally reaches lexical nominal Names after
its support header is corrected. Explicit local `Outer<B>`/`Inner<B>` formals
retain the generic A as an authenticated actual and pass all three public
routes to 42. Names lookup for a hidden free Type formal is not extended; preserve the
original and header-only refusers as separate observations. The resource
fixture staging matrix preserves fourteen exact 42 executions and eight
ResourceEscape refusals; its N04 capture-cause assertion follows the actual
new environment wrapper rather than manufacturing the old source spelling.
Product compilation and full transform checks remain developer-owned.
The two focused repair batches now pass 72 tests across five targets and 158
across three resource/publication targets; the latter includes independent Core
and transform checks. At that checkpoint, only the original plain nested-function
case remained from the twelve integration failures. Its actual generalized inner type is
`(B -> A) @ {support(A)}`, while the expected root remains a provisional bare
arrow. The selected
[completion contract](../proposals/CP-0032-row-indexed-handler-contexts.md#completion-of-inferred-callable-metadata)
delays committing that root until ordinary unification with the complete
callable. It never overwrites a solved contract or changes row inference. The
developer owns implementation and rollback/adversarial controls, the same
reviewer checks the full path, and the final fresh gate remains pending.
The first retained delayed-root candidate reaches an actual Source kind
frontier: the structural candidate visitor treats a private support ID as a
genuine generated formal and fails its registry lookup. The selected bounded
Source kind view passes nineteen focused controls, and the exact original
K inference test passes unchanged. The row-dependency cycle control exposed a
missing latent row-tail edge; the repaired traversal authenticates row solutions
and passes [all six controls](../../target/codex-generic-capture/verification/k-capture-probe/private-kind-row-4.json).
The [44-test polymorphism suite](../../target/codex-generic-capture/verification/k-capture-probe/private-kind-source-5.json)
checks the same inferred function at Int and Bool, the genuine bound support(A)
and full A carrier, both independently validated transforms, and delayed L/A
and projection-only Names refusals. The 19-test generic-capture suite also
passes. The same reviewer verifies these component receipts and the rename-only
transfer of the completion controls. No further kind/generalization barrier is
demonstrated; a full current-input workspace refresh and final gate remain.

The separate read-only audit confirms that builder finish retains the whole
arena. Failed staged completion therefore rolls back appended builder
nodes/binders and pending closure records before support debts. Seven completion
controls pass, including a pre-Core check of reachable node types for the real
K producer. Whole-arena normalization remains a separate mandatory barrier;
that test does not inspect every metadata payload. The unchanged all-feature
small-stack stress also passes after the rollback repair. This covers the named
completion state, not earlier context/cleanup
mutations or resumption of an aborted public elaboration. Keep these actual
completion-prefix controls distinct from helper-only budget observations.

The [full current-input workspace diagnostic](../../target/codex-generic-capture/verification/workspace-diagnostic-4.json)
completes 124 target processes in 631.67 seconds: 4,186 tests pass and one
architecture test fails, excluding eight child summaries. All 9,974 repository
inputs are unchanged. Every functional/native integration passes, including all
2,059 library tests and the three native controls. The sole failure is four
stale local-task manifest paths after the occurs helper rename; both developer
and reviewer confirm the existing borrowed ownership profile remains correct.
The four-path repair passes all 47 architecture checks; the remaining lint
repairs preserve behavior and have independent review. Final formatting and
all-target/all-feature Clippy pass with warnings denied. Root freezes the reviewed
documents and complete inputs for seven fresh stages.
The [local outcome record](../../target/codex-generic-capture/verification/acceptance/final-acceptance.md)
owns the bounded final acceptance; the broader foundation rows stay open.

Root has prepared the
[legacy-resource removal catalogue](../design/effects-logic/legacy-resource-removal-catalogue.md),
including shared construction, FFI, registry, Core, image and existing coroutine
consumers. Preparation does not mark legacy deletion complete.

### Sequential continuation-control launch, 2026-11-13

The prior qualified-capture/fresh-authority candidate completed
[run 1794539746714877987-3](../../target/codex-qualified-capture/verification/run-1794539746714877987-3.json):
all seven stages fresh, 122 top-level targets and 4,082 passing tests, with no
failures or ignored tests. Root and independent reviewer checked the complete
9,929-input freeze. The [local acceptance record](../../target/codex-qualified-capture/verification/acceptance/final-acceptance.md)
retains its outcome and proof/native limits. It does not verify this new delta.

The user authorized the continuation-control completion route. Root owns
governing artifacts and acceptance; `verification_writer` owns product and all
Cargo, `continuation_proofs` owns the disjoint Lean work, and
`verification_reviewer` remains independent. The
[plan](continuation-control-plan.md) records shared interfaces, checkpoints,
verification and exclusions. Its first checkpoint is the actual fixture/gap
table before new compiler rules. No publication or integration is authorized.

Fresh CLI observations reproduce existing DFS 11, BFS 20, minimax
`((5, 3), (5, 3))` and seven true checks. A discarded temporary DFS variant
forces failure/retry and returns 20. BFS already enters the same outer
continuation twice; pure queued-job omission is not owned settlement. Minimax
currently evaluates both children, so pruning requires a delayed traversal
decision rather than an algebra-only change. Native prefix and suspended
mandatory work must be observed in the connected pruning variant.

The developer's initial unmeasured whole-chain estimate is 4–8 active Codex
hours if fixed Template/Control contracts require no new general rule, or
8–16 hours if a demonstrated formation gap requires a semantic proposal and
connected compiler repair. It includes native/image checks, proof work,
independent review, docs and the final fresh gate. The proof author initially
estimated 45–75 minutes independently; the first composition kernel compiled
earlier than that estimate and now awaits review. These are planning estimates,
not completed effort or a guarantee. Re-estimate from the first gap checkpoint.

The [contract/gap table](../design/effects-logic/ordinary-continuation-control.md#contract-and-gap-checkpoint)
records the measured results and classifications. The first internal
InvalidState exposed incomplete canonical Qualified/chi equality, now repaired
with exact, short-budget and mutation controls. The unused generic callback
case exposed missing post-call declared-result validity. Its repair passes
11 focused state controls and nine Source controls, including actual result
use, repeated/method calls and the opaque receiver. Symbolic facts are not
empty-support or permission facts; phase invalidation and branch intersection
remain checked. Independent review cleared these repairs at their frozen pins.

The integrated delayed U-callback minimax preserves both oracle scores and
exact 4/3-leaf traces. The native continuation program returns `(231,20,true)`
after its Ash sources are removed. Its exact native observations cover two
entries and actual saved completion, plus a separately started/yielded job
settled by the same search function's pruning branch. This is focused connected
evidence, not the final gate. The 15-test Source suite passes ownership and
retirement counterexamples plus BFS queued-work discriminators. Four direct
pure/row Core controls pass result-provenance and transform revalidation,
including the actual native-interpreter-bearing owned program. The
[all-features library run](../../target/codex-continuation-control/verification/library-and-transformed-native.log)
passes all 2,009 top-level tests, including actual folded/revalidated native
execution after Source/image/facts removal. The final frozen gate and review
outcome are recorded in the local acceptance record below.

The final ordinary continuation Lean kernel has 34 new theorems. Independent
review and the [root audit](../../target/codex-continuation-control/verification/proof-root-audit/receipt-final.json)
cover all 191 named theorems across its six-file chain with warnings denied
and standard axioms only. The constructed prefix, finite replay and settlement
are connected in one run; full Ash substitution/inference and compiler/native
correspondence remain unproved.

The [post-repair generic-capture discriminator](../../target/codex-continuation-control/verification/generic-capture-gap/receipt.json)
pins CLI and source variants. Capturing a generic value under a bare callback
header still refuses when qualified checking is active; capturing only U code
and obtaining the generic value by a checked call passes. The affine minimax
variant retains this boundary. The abstract-support spelling trial is only a
parser refusal. No new generic-capture or permission-polymorphism rule is
silently added to make it pass.

After the focused state/Source and native path passed, the developer revised
the remaining estimate to 45–90 active minutes if no further gap appears:
15–35 minutes for rejection/Core/transform controls, 15–35 for focused
regressions/lint/review, and 10–15 for the final freeze and full gate. The prior
gate took 8.6 minutes; native compiler identity changes require refreshed runs.
These are estimates for this bounded local milestone, not the broader task.
The [local acceptance record](../../target/codex-continuation-control/verification/acceptance/final-acceptance.md)
records its final frozen receipt and independent verdict; this task's broader
acceptance rows remain separate.

### Verification continuation, 2026-11-13

The interrupted run `1794516310665146225-3` has five successful stage records
but its test log ends during compilation. It has no test result or completed
successful receipt. The persistent cache under `target/codex-qualified-capture`
retains those records; the earlier `/tmp` component logs and manifests are no
longer available. Previous component results below remain historical claims,
not substitute acceptance evidence. The five reviewed repair-file hashes still
match the checkout.

The continuation uses that compatible persistent cache with incremental
compilation and debug symbols disabled. Only its two inactive incremental
directories were removed to recover build space. A new run must execute all
seven stages without reuse and retain its receipts and logs under
`target/codex-qualified-capture/verification`. The finite Lean dependency chain
and standalone C sanitizer controls also have a fresh
[evidence record](../../target/codex-qualified-capture/verification/proof-and-native/refresh-2026-11-13/receipt.json).
All four Lean files compile with warnings as errors; the 150-theorem axiom
audit uses only the three standard axioms recorded in that receipt. The C
sanitizer control exits successfully with leak detection enabled; skipping the
saved action aborts at the expected completion assertion. These results cover
the finite model and fixture, not compiler correspondence or abnormal cleanup.
Root owns the input freeze and acceptance audit; the developer is the sole
Cargo operator and a separate reviewer checks the final receipts. No source
change, publication, main integration or broader-task completion is implied.

The first persistent-cache run, `1794539076335105808-3`, passed the first five
stages, all 1,989 library tests and all 47 architecture checks, then failed four
corpus cases while spawning the CLI. Its cached test executable embedded the
former `/tmp/ash-explicit-linear-target/debug/ash` path. The failure was OS
NotFound before CLI behavior, not a failed language assertion. Inventory found
four affected test executables: corpus, module CLI, module newtypes and xtask
verify. The repair rebuilds only those artifacts at the persistent target; it
preserves dependencies, native caches, source and tests. The complete seven-stage
gate must run again after those path-sensitive controls pass. Current cache
compatibility therefore excludes executables that embed a relocated target path.

### Qualified-capture local checkpoint, 2026-11-12 20:43 UTC

The connected resource passes Source checking, independent Core, private-image
preparation and native execution in
`/tmp/ash-qualified-scoped-resource-core-scope-probe.log`. The executable returns
`21` after its Ash sources and generated Rust/image/fact files are removed.
The selected-method pair also passes: exposed latent Names execute `42`, while
hiding them produces Source ValueUsage before final elaboration. This closes
those earlier connected refusals, not the broader replacement task.

Scope metadata reformation and actual binder-kind routing pass six metadata
controls and six whole-Core controls in
`/tmp/ash-qualified-core-metadata-scope-green.log` and
`/tmp/ash-qualified-core-scope-context-green.log`. The latter include forged
annotations, conflicting actual kinds and out-of-scope sibling uses. The
reviewed implementation-evidence codec passes four controls in
`/tmp/ash-qualified-method-image-green3.log`, including actual concrete-source
records, imported adapter relocation and exact/short cumulative work. The
one-short restoration result is precisely `CoreAdmission(TypeWorkExceeded)`;
the test now accepts that existing typed resource refusal as well as `Resource`.

Seven capture, four constructor and eight resource controls pass without
warnings in `/tmp/ash-qualified-public-source-final-focused.log`. Resource
negatives require a Source diagnostic and no final elaboration. Every case
checks the unchanged connected baseline first. Independent review found no open
finding in these components. The seven reviewed specification updates are applied
locally; their before copies, delta and manifest are retained under
`/tmp/ash-qualified-spec-reviewed.*` for this active checkpoint.

Those acceptance checks subsequently passed: transformed native execution
returns `21` in `/tmp/ash-qualified-scoped-resource-transform-green2.log`;
two image controls cover nine exact nominal-fact mutations and four malformed
Scope records in `/tmp/ash-qualified-image-admission-green.log`. The final ten
resource controls pass in `/tmp/ash-qualified-resource-rules-final-green.log`.
They include held-callee argument invalidation and an unannotated Pending
runner. For the latter, an exact linear alias checks; removing only `linear`
while preserving its row, support and phase contract rejects on a single call.
This distinguishes inferred usage from a second invocation's Closed-state
failure. The runner first binds the selected interface method as an ordinary
typed local value. Direct inference while the registered method capture
contract is unavailable still rejects; no missing fact becomes U/empty support.

The seven specification files, including the overview, passed independent
semantic review. No semantic finding remains in the reviewed connected controls.
The all-features calibration visitor repair and formatting/lint passed.
The final retaining gate is recorded in
[the verification receipt](../../target/codex-qualified-capture/verification/latest.json).
It accepts this local candidate only when all seven stages are fresh and
successful on the frozen inputs; focused results do not establish that gate.
No commit, publication, main integration, legacy
resource removal or general continuation-control completion is claimed.

The first fresh full gate failed. Run
`1794508534719530947-3` executed six stages with zero reused stages in 388.76s.
Format, metadata, check, build and clippy passed; the test process aborted on
`deep-recursive-group` (8,000 members, 256 KiB). The immutable stage log is
`/tmp/ash-explicit-linear-target/verification/logs/1794508534719530947-3-test.log`.
Serial diagnostics also exposed a second parser stack overflow and several
legacy image/native/exact-work failures. No stack or production work limit is
being increased.

GDB identified finite compiler-frame pressure, including an unnecessary full
zonk during permission checking of a known bare function capture and rebuilding
empty authority metadata. The parser failures reach type projection while
constructing a fixture. Repairs preserve the original stack limits: borrow the
existing intrinsic callable permission, bypass identity-only authority
reconstruction, and replace projection iterator chains with ordered loops.
Boxing optional Source authority metadata did not shrink its enclosing type
and was not retained. With three ordered projection loops, both original
256 KiB lexical fixture tests pass in
`/tmp/ash-qualified-full-gate-repairs-compile3.log` and
`/tmp/ash-qualified-repair3-parser-poly.log`. The original 8,000-member/256 KiB
case also passes after removing the boxing in
`/tmp/ash-qualified-repair3-deep-recursive.log`.

The image depth control, six native controls, anonymous-function exact work,
wide-constructor exact work, and shallow/deep complete-validation work pass in
`/tmp/ash-qualified-repair-*.log`. The wide constructor's new live-premise query
costs `5W + 9`, making the comparison total `7W + 16`. The complete-validation
helper now includes mandatory derived execution metadata (23 units). Its usage
activation originally cost 116; a reviewed shared-worklist repair scans each
Forall binder row once, without walking irrelevant Kind interiors. It restores
the original 32,767-wide nullary constructor under the unchanged 983,040-unit
cap: 131,077 activation units and 950,274 total in
`/tmp/ash-qualified-repair2-wide.log`. The shallow donor's four Foralls each
have a three-cell Kind, so its exact activation cost becomes
`51 + (42 + 16 - 12) + 2 + 1 = 100`. The provisional 108 incorrectly assumed
atomic binder Kinds; the corrected exact ledger passes in
`/tmp/ash-qualified-repair3-ledger.log`. General type walkers retain their
full Kind accounting. Five activation controls, nineteen qualified controls,
and the row-key identity/nonidentity control also pass in the corresponding
`/tmp/ash-qualified-repair3-*.log` files.

The deep callable-kind ledger additionally owes one authority-authentication
step for each of its 32,768 arrows: `8C - 2D + 8 = 458,768`.
Both the exact test and adjacent late-occurs test pass in
`/tmp/ash-qualified-repair2-deep-unify.log` and
`/tmp/ash-qualified-repair2-late-occurs.log`. The imported-interface
resolution ledger adds two units for each repeated `Wrap<A>` support check.
An independent checked-summary census establishes four ordinary routes, one
constructor effect-closure route and seven capture-type routes: twelve paired
comparisons per first import route. The alternate implementation route adds
one deduplicated comparison. Their 98 new units make the complete constraint
total 7,252. The actual census and all original exact/short/execute/retry
assertions pass in `/tmp/ash-qualified-central2-focus-06.log`. Temporary census
code is removed; its pins and derivation remain in
`/tmp/ash-relational-support-census-final.sha256` and
`/tmp/ash-relational-support-census-derivation.md`.

The subsequent complete cached library diagnostic finished without an abort:
1,964 passed, 21 failed, and only the known relational ledger was filtered out,
in 64.20s (`/tmp/ash-qualified-full-lib-diagnostic2.log`). These failures were
previously hidden by the first abort. They span five Kind tests, six resolver
controls, eight summary controls and two substitution-trace controls; the real
native resource and transformed native checks passed again. This diagnostic
is not the required fresh full gate.

The resulting product repairs avoid unnecessary body copies and restore
authentication order. A query-only qualification view omits ordinary constructor
payloads and representations, while preserving headers, kinds, q/support, all
lexical bodies needed by Names, and unknown support. Full checker views remain
unchanged; nominal support inference still uses them when own declarations
exist. With no own or lexical nominals, no support fixed point is needed.
Summary constructor views are lazy and unused by nullary constructors.
Transient inventories run after canonical owner/nominal preflights and before
actual qualification consumers, preserving original diagnostics and alias cuts.
Two direct query-view controls pass in
`/tmp/ash-qualified-query-view-central-compile.log`, including actual hidden
Names, retained unknown support, and every short/exact retry budget.

All five Kind controls, both substitution controls, the original default-budget
deep import and all eight summary controls pass in the central and central2
focused receipts. Their independently derived Type tariffs include Unit8,
deep summary `10D + 8`, implementation65, malformed-prerequisite preflight71
(Constraint-short Type prefix42), deep freeze524,309, nominal freeze44 and
nullary family3,858. The raw deep-constructor tariff is `6D + 37 = 196,645`: its
Kind walk fuses the payload mirror, so the payload is not a second synthesis.
The independent derivation is `/tmp/ash-summary-qualified-work-derivation.md`.
Original caps, widths, small stacks, exact/one-short, retries and no-output
assertions remain. These ledgers describe required checks, not larger
production budgets.

The three candidate-staging controls also pass without warnings in
`/tmp/ash-qualified-import-phase-focus-compile.log`,
`/tmp/ash-qualified-import-phase-wide-green.log` and
`/tmp/ash-qualified-import-phase-opaque-green.log`. Their empty import fixtures
now have a paid late qualification phase. An independently paid query on the
completed private fixture isolates that phase from the early candidate cutoff.
The tests preserve original early selector/withheld failures, retain exact
whole-resolution positives, and add a complete one-short late-phase refusal.
All temporary diagnostics and census code are removed.

The complete final library run passes all 1,988 tests, with no failures, skips
or filters, in 60.45s (`/tmp/ash-qualified-full-lib-diagnostic3.log`). It
includes the original small-stack controls and actual native resource and
transformed source-removed execution. This is separate from the fresh
seven-stage retaining gate. The sole product writer owns lint and gate
commands; Root and the independent reviewer check frozen input pins and
receipts. Their outcome is read from the retaining receipt linked above. This
record preserves the broader task's unchecked acceptance and authorizes no
commit, publication or main integration.

The second fresh full gate, `1794513328770739885-3`, passed format, metadata,
check, build and clippy, then failed architecture checks after all 1,988 library
and twenty CLI tests passed. Its immutable test log is
`/tmp/ash-explicit-linear-target/verification/logs/1794513328770739885-3-test.log`.
An ambiguous local carrier import prevented the ownership inventory from
completing. Explicit imports exposed 43 new carrier fields and two shifted
local-block selectors that need existing ownership classifications. The other
failure rejected mutable dereference of an iterative type owner. The repair
uses a narrow authority replacement and whole-owner transfer instead; the
architecture control for narrow mutation now passes in
`/tmp/ash-qualified-architecture-owner-repair.log`. The subsequent diagnostic
below covers the remaining integration suites. Neither failed full
run supplies acceptance; another fresh complete gate is required after repair.

The subsequent workspace diagnostic runs all targets with `--no-fail-fast` in
`/tmp/ash-qualified-workspace-post-architecture-diagnostic.log`. All 122 target
processes complete: 115 pass and seven fail, with 4,066 passing and twelve
failing top-level tests. Nested child-test summaries are excluded from those
counts. The twelve failures comprise the known carrier inventory, ten controls
where contract completion preempts the existing Kind owner, and one foreign
diagnostic-category regression. All other target processes pass, including the
four pointer-pair controls, the connected resource and transformed native
execution. The inventory patch and the foreign category repair have independent
review. The original
diagnostic, budget and no-output assertions remain required.

The reviewed scheduling repair retains failed contract formation in a private
Rejected admission. It bypasses foreign binding, export candidates and catalogue
publication. Diagnostic-only Kind checking preserves the original structural
order and cycle barrier; it can return a Source Kind error or actual resource
exhaustion, but cannot produce a resolved module. Derived q/support/authority
equality is deferred only on that rejected path. Written Scope kinds, provenance
and authority steps remain checked. Normal successful formation and its work
charges are unchanged.

The focused repair run passes all 1,989 library tests, all ten original Kind
controls, eight foreign-source controls, the native-backed resource and all ten
resource-rule controls in `/tmp/ash-qualified-architecture-kind-repair-focus.log`.
The three new diagnostic controls include a partially formed qualified payload
before a malformed nominal, mandatory retention of a well-kinded contract
refusal, and the cycle barrier before a later Kind error. The new library
resource control checks the real spent prefix, exact exhaustion and fresh retry
without resetting the ledger. Independent review cleared these changes.

That focused run also exposed the architecture assertion's former assumption
that all stage calls belong to successful admission. The reviewed test update
retains the global single module constructor and its three ordered checks,
requires the diagnostic path to return only an error, and exhausts every stage
call across those two bodies. All 47 architecture checks pass in
`/tmp/ash-qualified-architecture-final-green.log`. Clean full-workspace clippy
is recorded in `/tmp/ash-qualified-clippy-preflight6.log` and the final
test-only rerun `/tmp/ash-qualified-clippy-preflight7.log`; the retaining
receipt still requires all seven fresh successful stages on identical inputs.

### Earlier checkpoints and discoveries

The latest instruction on 2026-11-12 extends the previously verified local
nominal-use checkpoint to qualified capture, lexical support/fresh authority
and a real resource example. The nominal wrapper limitation is explicit:
linear use of a wrapper over unrestricted Address cannot prove native ownership,
referent association or actual release. The selected general boundary uses
constructorless foreign-abstract values with authenticated erasure and explicit
native assumptions; source wrappers preserve their actual linear fields.

The new plan agrees source/types, first-class chi, framed source/Core typing,
fresh runtime substitution, exact nested native boundaries, bridge discovery,
reply preflight, images and the opaque completion consumer before product work.
The canonical writer remains the sole Cargo operator; parser/surface and native
ABI staging now have separate owners under the connected plan. The first
type-algebra checkpoint precedes the
connected source/native path and final full gate. Initial remaining estimate
is 12–24 active Codex hours, unmeasured; support/evidence constraints are the
largest uncertainty. At that planning checkpoint no new implementation was
verified. Existing broader acceptance criteria remain open.

The same independent reviewer cleared the complete new contract/plan and unit 1
launch after resolving scope-exit projection, second-view production and native
reply-preflight wording. Reviewed SHA-256 pins are design note
`8c232a169060bae4e8098a9593d2016c6b52c9a98f33a536156ebc8ca670e462`,
plan `4bcbd24ca048fda27bf72ac73336092c2a9a99a484dbc6e98933d9520e5d91d0`,
and CP-0032 `ab07fb86f2f9afa528557000f7070b291090bdc76280c5497b2ae02e8122b4fa`.
This is design/plan clearance, not product verification. The product developer
is implementing canonical type/metadata unit 1; the proof developer is testing
the new finite qualified capture/action/frame model in parallel.

Subsequent schema review found the noninjective Scope-substitution case:
equal phase endpoints can hide two acquisitions when S and T alias. The
contract now retains explicit apartness obligations inferred by body typing,
substituted and checked across opaque calls. Live-to-Live preconditions and
apartness-only contracts cannot normalize to unconstrained identity. Unknown
type/evidence support cannot supply implicit apartness. This is part of the
canonical type checkpoint, not a claim of completed inference.

The canonical carrier/codec checkpoint subsequently passed 16 focused tests
without warnings and all 47 architecture tests. The independent reviewer
checked the writer's seven frozen source pins and the logs
`/tmp/ash-qualified-unit1-focused.log` and
`/tmp/ash-qualified-unit1-architecture.log`; no finding remains for this
checkpoint. Qualified types, support projections, first-class phase/apartness
contracts, iterative traversal and portable codec now retain their metadata.
New qualified or nonidentity-transition Core is still explicitly refused pending
the source and independent framed rules. Nominal support transformers, exact
evidence relocation and unresolved-support admission are not completed by this
carrier checkpoint.

Three parse-only controls then failed for the intended missing forms, recorded
in `/tmp/ash-qualified-parser-baseline-red.log`. The independently reviewed
eleven-file parser stage was applied byte-for-byte after that failure; its
focused green gate and downstream consumers are next. A separate unrestricted
pointer-pair declaration control failed foreign admission with InvalidSignature
in `/tmp/ash-qualified-pair-baseline-red.log`. Its native ABI implementation is
staged separately for review. Pair publication reserves fields, heap storage,
registration and work before C; the executable path requires the authenticated
fixed Host route even when no qualified type appears. Unused native declarations
remain passive.

The parser checkpoint subsequently passed 14 integration tests and 40 parser
unit tests, including malformed qualified CST and span/budget controls. Logs are
`/tmp/ash-qualified-parser-check3.log` and
`/tmp/ash-qualified-parser-lib2.log`. The applied pointer-pair carrier also passes
the passive unused-declaration control; exact Host admission and connected native
execution remain in progress.

Actual Core capture layouts and pure runtime environment projection passed
three focused tests in `/tmp/ash-qualified-environment-green2.log`. Independent
review checked actual free value/evidence binders, all Core admission routes,
image recomputation, frozen instantiation and cumulative runtime charging.
This demonstrates exact environment storage; it does not establish the new
qualified Source/Core rules. The validation-ledger regression and an opaque
evidence capture regression remain part of final acceptance.

Fresh Scope runtime snapshots and known-unopened Scope refusal are applied,
using an authenticated inventory derived from validated Core. The missing-API
failure is `/tmp/ash-qualified-scope-red.log`. The runtime then passed 41 scope
regressions and all 14 instantiation tests in
`/tmp/ash-qualified-scope-green.log` and
`/tmp/ash-qualified-instantiation-green.log`; these filters overlap. Independent
review checked the applied source pins and receipts. The first run exposed two
helper tests that retained initial control; their test-only repair matches the
existing run-loop precondition. Repeated and nested immutable snapshots,
shared-counter overflow/refusal atomicity, exact native argument identity in
known/lacks rows, deep erasure on a 128 KiB stack and charged discarded metadata
are covered. Nine producer-work warnings remain in these receipts. Admission
must still activate the qualified checks, authenticate actual Scope role entry
and exclude legacy dynamic control before runtime erasure is accepted for the
connected source program. These component gates do not establish that admission.

Root temporarily took sole Cargo ownership while the canonical writer was
interrupted at a context-reconstruction boundary. Product builds remain
serialized; ownership returns with the runtime and staged acceptance handoff.

Source qualification production subsequently passed all six controls without
warnings in `/tmp/ash-qualified-source-producer-green.log`. This covers fixed
nominal permissions, intrinsic support preservation, explicit empty-bound
erasure rejection, complete outer support before apartness formation, retained
Live-to-Live preconditions and latent callback Names. It does not establish body
capture demand, framed phase checking or native execution. The separate safe
value-restriction helper retains invariant inner shapes/chi while checking that
an outer annotation only removes permissions or widens support. Its semantic
RED is `/tmp/ash-qualified-restriction-red.log`; the reviewed implementation
passed five controls without warnings in
`/tmp/ash-qualified-restriction-green.log`. Source/Core consumer integration
remains separate from that helper receipt.

The native pair preflight unit gate passed three tests in
`/tmp/ash-qualified-pair-unit-green2.log`: exact versus short work before callback,
ordinary tuple publication/registration, and provider/storage refusal. Its first
attempt exposed the same test-only control precondition error; two setup
assertions were corrected. No native implementation change was needed. A
separate source regression then demonstrated the missing complete-program Host
fence: unrestricted Pair under a nonentry allocation region still compiled.
That failing control is `/tmp/ash-qualified-pair-host-red2.log`; source and
independent Core repairs are in progress.

The independently reviewed public capture suite is applied in
`tests/qualified_capture_rules.rs`. Its first gate
`/tmp/ash-qualified-capture-rules-red.log` passes unrestricted code replay with
linear arguments. The other four tests fail at the still-unconnected qualified
kind/provenance boundary, before the intended source typing checks. The resource
rule suite also has reviewed positive/negative controls for stale supported
values, replay, closed-scope reissue, branch phases and dormant callable Names
escape. These remain acceptance work, not demonstrated capture rules.

The independent Core capture checkpoint subsequently passed all four tests in
`/tmp/ash-qualified-core-capture-green.log`. It reconstructs actual capture
transfer and latent body demand for closed, empty-support L/A callables,
including repeated DAG-edge uses and forged U bounds. Unknown or nonempty
capture support is still refused at this checkpoint. The log contains one
transient unused-method warning from producer work. The shared closed-metadata
helper passed six new tests plus the existing zonk regression without warnings
in `/tmp/ash-qualified-core-metadata-green.log`. Neither receipt establishes
general framed Scope admission. The public Source capture suite now also asks
for inferred L callable permissions without an outer annotation. Its gate
`/tmp/ash-qualified-capture-rules-red2.log` passes all five annotated controls
without warnings; only the added inference case fails, at the intended Source
typing permission check. The complete six-test gate remains open.

Independent review then found a full-Names formation gap: a lexical newtype
can hide S in a closed callback contract while retaining no S-supported field.
A callable retiring T and mentioning that newtype still needs T apart from S;
keeping the newtype local does not establish the premise. The selected bounded
repair refuses hidden lexical Scope names that cannot be recovered from actuals
or authenticated support, while preserving ordinary local newtypes. The source
producer checkpoint passed all 12 controls without warnings in
`/tmp/ash-qualified-source-producer-green2.log`, including lexical Scope
identity, hidden Names refusal and constructorless foreign-abstract/callable
metadata. These are resolver candidate facts, not independent Core or native
admission; those consumer gates remain open. The design record tracks a general
nominal Names transformer or finite expansion separately from retained support.

The public connected acceptance test is staged and independently reviewed. It
requires two reads through the first native view, actual completion through the
second, one release, an independent result after early close and Scope exit,
and output `21`. It removes Ash sources before host build and embedded build
inputs before execution. This path is not yet passing.

Implementation exposed a Scope-instantiation gap before native callable
lowering: generic inference creates flexible type leaves, while scope-bearing
support and authority metadata accepts only rigid or nominal indices. The
reviewed implementation choice is a compiler-only Scope metavariable using
the existing inference identity and checked Scope kind. Metadata must zonk and
recheck compatibility/apartness after shape equations solve; unresolved indices
must refuse at Source publication, independent Core and image encoding. This
is not runtime freshness or a new source construct. Immediate expected-type
resolution alone does not handle later constraints. Implementation and its
positive, alias and ambiguity controls remain open.

At the 2026-11-12 12:55 UTC report snapshot, all six Source capture
controls and all five independent Core capture controls pass in
`/tmp/ash-qualified-capture-rules-green.log` and
`/tmp/ash-qualified-core-capture-green2.log`. Both logs contain one transient
producer import warning. Source metadata production now passes 14 controls
without warnings in `/tmp/ash-qualified-source-producer-green4.log`; the
bounded native declaration gate passes four in
`/tmp/ash-qualified-native-contract-green3.log`. These are component receipts,
not connected resource acceptance.

The compiler-only Scope carrier passes 18 focused type/codec controls and
image refusal in five metadata positions. Four Source inference controls pass
for deferred metadata constraints, unresolved indices, metadata occurs checking
and alias/apartness refusal in
`/tmp/ash-qualified-scope-meta-source-green.log`. The finite authority kernel
passes nine controls in `/tmp/ash-qualified-authority-ambient-green.log`,
including ambient lexical-name separation and short-budget mutation atomicity.
Kind hardening and the iterative framed walker are still being connected;
the opaque resource program has no passing Source/Core/native receipt. The
[updated report](../design/effects-logic/design-and-implementation-report.md)
collects the syntax examples and proof limits at this snapshot.

Subsequent focused checks pass five Source inference controls, including
authentication that metadata metavariables have Scope kind, in
`/tmp/ash-qualified-scope-meta-source-green3.log`. Two family Host-fence
controls pass in `/tmp/ash-qualified-native-host-tests-green.log`; an extra
DefaultAlloc handler is refused without requiring an extra Region node. The
derived capture metadata ledger control passes in
`/tmp/ash-qualified-derived-capture-ledger-green.log`. These test exact and
one-short work after two existing ledger prefixes, not every possible prefix.

The actual connected native resource gate remains RED in
`/tmp/ash-qualified-scoped-resource-red2.log`: SourceChecking reports
Internal InvalidState before final elaboration/publication or C tools. The
ordinary ForeignCallable header/body bridge is still unconnected at this
checkpoint. Root owns the disjoint `src/elaborate/foreign_callable.rs` helper;
the canonical writer owns parent dispatch, quantification and framed admission.
The new opaque-evidence runtime regression initially assumed Pure Core, while
the production source pipeline correctly selected stored Effect closures. Its
test-only repair now inspects the actual closure record and awaits a rerun.

At the 2026-11-12 13:47 UTC report snapshot, that opaque-evidence runtime
control passes in `/tmp/ash-qualified-opaque-evidence-capture-green2.log`.
The ordinary native callable helper passes three controls in
`/tmp/ash-qualified-foreign-callable-green3.log` and is connected to parent
dispatch. Source-declaration authentication passes 17 controls without warnings
in `/tmp/ash-qualified-source-declarations-green-final2.log`. Eight framed
Core controls pass in `/tmp/ash-qualified-walker-green5.log`; additional
nominal-support activation and registry-budget controls remain under repair.
Two Pure Core controls pass in `/tmp/ash-qualified-pure-contract-green.log`,
preserving authority contracts with empty operation rows while refusing
nonempty rows. These are separate component gates.

The connected resource run remains RED in
`/tmp/ash-qualified-scoped-resource-red3.log`, during Source checking before
final elaboration, independent Core or native execution. Investigation has
reached module-summary/import support for the new nominal and callable facts.
General Source inference of authority preconditions and transitions also remains
open: inferred capture permission and support do not infer `chi`. The report
records these limits alongside the syntax examples. Complete resource
acceptance and the fresh full gate remain outstanding.

Independent review found no actionable issue in the frozen source-authentication
and native-callable helper changes or the 13:47 UTC report. The reviewer checked
their 17-control and three-control receipts, respectively. This review does not
accept the unconnected module-summary, framed Source/Core or image/native path.

The implementation checkpoint after the report remains incomplete. The framed
checker passes nineteen controls in
`/tmp/ash-qualified-code-names-green2.log`, covering actual captured Scope names,
free type/row dependencies and latent code metadata without widening support.
The code-local binder, deep traversal and every-budget-prefix controls pass.
The prior three hidden-code failures in `/tmp/ash-qualified-code-names-red.log`
now reject. Independent review found no new issue in the unified traversal.

Constructorless Scope and foreign-abstract declarations pass full Core admission
on both validation routes, including exact whole-source-site authentication and
role/constructor/parameter/site mutants, in
`/tmp/ash-qualified-scope-site-green.log`. The source-declaration map passes
seventeen controls in `/tmp/ash-qualified-source-declarations-green-map.log`.
Independent re-review found no new issue in these map/site changes.

The connected Source trace identified missing nominal qualification facts in
summary kind checks, followed by header-registration ordering and opaque import
representation mismatches. The transient header-only qualification view passes
seven controls in `/tmp/ash-qualified-summary-view-green3.log`. These include
the review findings for duplicate aliases and charged primary-origin traversal.
Independent re-review found both findings resolved. The view grants no
representation, constructor or native authority; existing summary/import
admission retains those checks. The
connected resource probe must establish the complete repaired path separately.

Authority-contract candidate inference passes all nineteen controls in
`/tmp/ash-qualified-authority-inference-hardening-green.log`, including repairs
for widened binding support and intermediate local changes under an unknown
frame. Independent review found no new issue in this bounded candidate. Source
publication must still form the complete qualified callable and independently
check its actual body; an inferred candidate never grants authority by itself.
The public capture/inference suite passes seven controls through Source, Core
and execution in `/tmp/ash-qualified-source-chain-trace4.log`. Both annotated
and unannotated supported callbacks retain Live-to-Live and support S. The test
performs an ordinary tuple allocation so its inferred latent allocation row
matches existing Source arrow semantics. Three earlier operation-row regressions
were repaired in the builder's recomputation consumer; no row variance was added.

The connected fixture now uses a concrete `Complete<Host>` implementation
returning a scoped completion callable. This passes ordinary implementation-key
checking without putting an unknown generic H in the changing arrow. Its next
Source failure exposed a generated method-local Scope kind missing from
registry-only formation queries. The repaired formation and native-instantiation
queries use the actual checked lexical kind environment; eight controls pass in
`/tmp/ash-qualified-lexical-kind-green2.log`, with independent review finding
no new issue. This grants no authority or freshness.

The connected Source trace then exposed constructor callables that read their
supported payload under an empty phase context. Generated constructors need the
same Live-to-Live premises as other supported uses, derived from authenticated
payload support. Canonical schemes, lowering, imports and independent expected
constructor typing are being connected to that rule. The candidate query passes
seven controls without warnings in `/tmp/ash-qualified-constructor-query-green.log`,
including nominal support projection, Names/support separation, unknown support
refusal and every shorter cumulative-work allowance. Exact scheme authentication
passes seven controls in `/tmp/ash-qualified-constructor-schema-green3.log`,
including omitted or altered chi and an invented operation row. The four Source
controls pass without warnings in `/tmp/ash-qualified-constructor-source-green3.log`, including
first-class/imported constructors and rejection when later result equations
would erase argument support, under the strict deferral eligibility policy.

The imported nominal collector now traverses qualified shapes, nominal support,
transition keys and apartness endpoints under the existing ledger. Four controls
pass in `/tmp/ash-qualified-import-nominal-collector-green.log`, including every
shorter cumulative allowance and depth 32,768 on a bounded stack. The prior
unsupported-shape refusal was incorrectly reported as constraint exhaustion.

Eight deferred value-restriction controls pass without warnings in
`/tmp/ash-qualified-deferred-restriction-green2.log`. They cover strict replay
after a later Scope solution, unresolved/wrong-scope refusal, unrelated missing
facts, paid retention/replay without losing validation debt, and retry after
unification rolls back a tentative Scope solution. Independent review found no
new issue in the constructor, collector and deferral changes. The resource
module passes Source checking; the client uses an explicitly typed local
completion action because tuple synthesis does not propagate an expected lambda
domain.

The connected example completed Source checking and final elaboration in
`/tmp/ash-qualified-scoped-resource-probe-evidence.log`; that probe failed independent
Core registry admission after 1,330 work units. Its annotated `finish` closure
initially referenced an exact registered method placeholder absent from the
eager value context. The reviewed scheduling repair keeps its declared contract
and known capture bounds, then checks actual selected evidence over every
completed global and implementation member root before summary publication.
Unannotated and ordinary missing-binder cases remain refused. The unused-global
latent-Names pair is published as a test candidate; its execution is pending.
It checks all-root Names validation, not a retained-support differential.

The exact Core registry refusal is now identified in
`/tmp/ash-qualified-parameter-order-trace.log`: a foreign callable and its
native operation deliberately have independent Scope formal IDs with the same
written parameter span. A separate, paid source-coordinate query authenticates
that ordering exception through the existing global parameter row and original
native declaration. It changes no lexical, generative or kind authority.
Its nineteen focused controls pass in
`/tmp/ash-qualified-source-ordering-green.log`; a later control also rejects
overlapping native/callable parameter identities. The next connected refusal
was the native signature consumer's plain-arrow-only guard. Its bounded
effectful-signature admission authenticates the original declaration, ordered
Scope parameter map and full sealed signature before substitution. Nine
controls pass without warnings in
`/tmp/ash-qualified-native-operation-green2.log`. Independent review cleared
both repairs. The guard admits bare effectful arrows with an empty operation
row; this does not claim parity with every qualified native declaration shape.

The connected path now reaches a Core node-type refusal while reforming a
method-local generated Scope variable after its `forall` has been stripped.
Registry-only formation loses that binder's kind. Scope-context metadata
reformation and actual binder-kind routing are being connected; the whole-Core
controls include annotation-only Scope claims, conflicting binder kinds and
out-of-scope sibling uses. A supplied kind premise must not manufacture lexical
binding or authority.

Independent review also identified the remaining image consumers: exact
ForeignAbstract role/representation, lexical Scope identity and node, written
qualification/authority provenance, and concrete implementation evidence for
`Complete<Host>`. The image records and exact Scope/method-formal inventories
are applied. Three authored-provenance controls pass in
`/tmp/ash-qualified-image-provenance-green.log`; the wire control distinguishes
the existing Scope and Continue nodes in
`/tmp/ash-qualified-image-scope-tag-green.log`; six bounded inventory controls
pass in `/tmp/ash-qualified-image-subset-green2.log`. The implementation-evidence codec
has reached its intended `Unsupported(MethodEvidence)` baseline in
`/tmp/ash-qualified-method-image-budget-red3.log`; its reviewed repair and
nonvacuous adapter/concrete-source cases are next. These changes reuse the
existing flat carrier and sealed native contracts. Independent Core validation
precedes image encoding; execution rederives metadata from the private image.
Resource negative
controls must require a Source diagnostic so an internal error cannot pass as
semantic rejection. The connected path still has no passing native receipt or
fresh full workspace gate.

The driver regression now reaches three intended discovery failures after
complete Source/final/Core admission in
`/tmp/ash-qualified-native-entry-red6.log`; passive unused declarations pass.
Root replaced root-only discovery with a paid scan of validated nodes, shared
by ordinary-execution refusal and supplied-binding execution. The sealed binding
association is unchanged. The repaired four-control gate and existing combined
native/network execution control have separate receipts: all four discovery
controls pass in `/tmp/ash-qualified-native-entry-green2.log`, including actual
callback execution after source removal. Independent review found no new issue.
The combined control passes in `/tmp/ash-qualified-native-network-green3.log`.
Its earlier legacy normalization failure came from a generated operation with
two actuals but no argument provenance. The producer now retains the actual
payload provenance, preserving the strict normalizer. Both focused controls
pass in `/tmp/ash-qualified-resource-provenance-green.log`, including refusal
of a shallow Fact marker for a compound payload. The analogous generated
registration provenance repair passes its focused control and the retained
registration/transform check in
`/tmp/ash-qualified-registration-transforms-green.log`.

Five activation controls pass without warnings in
`/tmp/ash-qualified-usage-activation-green2.log`. Ordinary nominal `support(A)`
alone no longer selects the new control restrictions. Actual Scope binders,
including generated binders absent from the nominal registry, still select
framed validation of latent code and erased metadata. These activation receipts
do not establish the connected resource or full workspace gate.

The task-owned Cargo cache moved to ignored
`target/codex-qualified-capture`, with `/tmp/ash-explicit-linear-target` retained
as a symlink. Existing artifact paths remain reachable. This storage move is
not a new verification receipt.

Root created the disjoint native C fixture and standalone test under
`tests/fixtures/value-usage/scoped-native-resource*`. The initial link failed
on the missing native functions before their implementation. The completed
fixture passes `cc -std=c11 -Wall -Wextra -Werror -pedantic
-fsanitize=address,undefined -fno-omit-frame-pointer`, followed by the standalone
test with `ASAN_OPTIONS=detect_leaks=1:abort_on_error=1`. Repeated acquisitions,
nested live owners, two distinct mutable payloads, reading an outer owner after
inner release and an independent post-close NULL result pass. Omitting the
second-view completion read aborts at the separate completion probe as expected.
The primitive release itself has no completion-specific gate. This checks
native assumptions and observability; the Ash/opaque/image/bridge path remains
unconnected at this point.

The independent reviewer found no actionable native C ownership/ABI issue at
SHA-256 pins header
`ea5a9d09579064c9a61bc8b34acd841a3830b17de234f9d43aced68d6100e8d8`,
implementation `a63c6ce8e08a63e8d97eba272a8ca3d490710e8f0df50cdb4acef844a7bfddbf`,
and standalone test `0fe36f4af50c72e3f06fb16b2da7c064817dc160adc2da2b9119e17e55bcfcdd`.

The new bounded Lean files passed their dependency-first file gates, independent
review and root's separate rerun with `-DwarningAsError=true`. Root's artifacts
are in `/tmp/ash-qualified-root-proof`; the proof developer's full command/axiom
receipt is `/tmp/ash-qualified-capture-proof/verification.log`. Reviewed source
SHA-256 pins are `QualifiedCapture.lean`
`4a94dff88c05d10d9775f920a246bf9547677bb4e8f68fb6dd50e731d503e595`
and `QualifiedCaptureExecution.lean`
`b551598d9b89b11e4c87dd2289130f3f974438217d41ed40a113e869ec5cd289`.
Only standard axioms were printed, with no sorry/custom axiom. The
[mechanized-results record](../design/effects-logic/qualified-capture-and-fresh-authority.md#mechanized-results-qualified-capture-experiment)
states the exact capture partition, support/unique-owner preservation, actual
completion ordering and L/A/U replay results and the unproved compiler bridges.

The three `scoped_*.ash` fixtures now express the intended opaque resource path.
Independent semantic review found no remaining producer/consumer gap after
adding bidirectional lambda contexts, using concrete Host to avoid unresolved
generic support on a changing callable, and moving the completion probe outside
the Scope with its remaining root-native requirement. The previous verified
CLI executable, SHA-256
`3f990b7723b145d22a0537818fb33df5632d7946c0004e91c2b2476850dad183`,
rejects the new foreign-abstract declaration at line 3 with
`parse.unexpected-token`, the expected missing-feature failure. This is a
pinned initial binary control, not a build of the in-progress new source.
At that initial binary checkpoint, the new path still required actual
Source/Core/bridge/image execution. The later native receipt below supersedes
that missing-execution status.

Planning was authorized on 2026-11-05. The user then combined the base effects
and resources design in DN-0063/CP-0032 and separated sugar/DX into TASK-0066.
The base contracts and complete delivery plan are not yet accepted.

On 2026-11-12 the user authorized the
[four-step design-to-replacement route](../design/effects-logic/redesign-catalogue-and-proof-plan.md#recommended-route-and-replacement-criteria).
The [common typing record](../design/effects-logic/common-typing-judgments.md)
now contains a candidate normal-return fragment, capture and early-close
derivations, proof-transfer limits, a published-contract boundary and initial
F01–F23 dispositions. Early close and live-authority transitions are included
in the initial foundation. One-shot, multi-shot and discardable control are
designed together; implementation may support a smaller checked subset.
These are active design results, not accepted product rules or completed
substitution/preservation proofs. Scope/transition formation, inference,
loans, outcomes, Core representation and the full consumer audit remain open.

Independent design review on 2026-11-12 challenged the rule record and proposal
scope. It required explicit closure-environment backing, joint held-frame/input
authority separation, and a reclamation exclusion that preserves checked early
release. Those findings are resolved. The reviewed rule record has SHA-256
`66ad9b51667741d47042519e088089b4445f3af46df9d2145d961d2ecf0978b7`.
The token-passing comparison leaves a separate authority transformer optional;
it does not claim equivalence for moving inert stale handles or settle the
general completion/frame proof. This review is documentation evidence, not
calculus, implementation or acceptance evidence.

The earlier design review identified missing callable-boundary types,
nonescape enforcement and complete ownership/completion contracts. They remain
shared foundation questions. Expansion eligibility and manual-CPS idempotency
are now follow-up syntax questions; their removal from this task does not
resolve the base's missing type or operational rules.

TASK-0063 remains frozen at `38692c7b9fdf8d4c20ecdaa9810d42b047c804e5`.
The user subsequently authorized token evaluation and implementation on
2026-11-12. The [initial execution plan](explicit-linear-tokens-plan.md) records
the actual source/Core/import/image boundary, owners and checkpoint. Work starts
on `codex/explicit-linear-tokens` from main
`23cd784809422f1551ddeb91e1b4f564dc6b7dbc`, preserving existing design changes.
The product developer owns the first failing driver tests and connected code;
the proof developer evaluates the explicit protocol; the reviewer challenges
host-allocation admission and the full slice independently.

The initial subset establishes nominal use restrictions and explicit state
succession. It does not establish native ownership from a wrapper, general
restricted closures or the whole lifetime/completion design. The broader
acceptance rows stay unchecked. The frozen delivery's estimates and partial
acceptance do not transfer; the plan records the currently unmeasured chain.

### Acceptance to establish on the replacement path

- [ ] Joint foundation contracts and semantic delta are accepted; the reviewed
  boundary map, complete-chain estimate, owners and checkpoints are recorded.
- [ ] Explicit interface/function cases execute through one production path
  without new effect/resource sugar, with ordinary diagnostics and provenance.
- [ ] Callable parameters, results and storage have actual ordinary types;
  mismatched answer, row, scope and evidence cases reject without conversion
  fallback, hidden polymorphism or reopening opaque bodies.
- [ ] Lexical services, invocation requirements, retained installations and
  backing validity remain distinct through closures, data and imports.
- [ ] Real many-allocation backing, restricted access, valid dependencies and
  negative escape cases establish the agreed resource contracts.
- [ ] Memory and non-memory completion cases cover normal return, resume,
  admitted abandonment, suffix work, ordering and unfinished cleanup, with
  retained restrictions and usage gaps stated accurately.
- [ ] Reuse and retirement are traced to actual consumers; crossed cleanup,
  Store and allocation obligations have explicit verified dispositions.
- [ ] Imports, supported transforms, independent Core validation, required
  native/private-image checks, specification updates and fresh agreed full
  gates pass on the retaining candidate; integration and acceptance are recorded.

## Verification

Planning checks IDs, links, authority, research transfer limits and consistency
of the base/follow-up split. Do not run product builds to prepare the records.

Before implementation began on 2026-11-12, Markdown lint passed on the seven updated design/proposal/task
records with `MD013` disabled for existing long tables. Manual link/anchor
checking covered 316 local references. The common record's ten `sequent` fences
contain twelve rule shapes with one conclusion each; accompanying prose and
authority boundaries were reviewed. `git diff --check` passed. No product or
Lean builds ran; these checks do not establish the candidate calculus's
soundness or inference completeness.

Before launch, select focused positive/negative ordinary programs and expected
results for each accepted contract. Include imports, evidence, exact identities,
scope, backing, completion and bounded failure paths. Record source/configuration
pins, commands and outcomes. A comparison observation from current effect sugar
supports a case but does not replace explicit-base execution evidence.

### Initial product checks

The product writer observed a valid failing public-driver test before adding
syntax support. `cargo check --locked -j1 --tests` then passed. The focused
`cargo test --locked -j1 --test value_usage` run passed all five tests at the
first source checkpoint: imported opaque successor flow through an interface
returns 21, affine omission and linear branch/newtype positives execute, and
duplicate/omitted use, payload hiding, capture and generic cases reject.
The source negatives also check their diagnostic phase. The imported legacy
helper combination rejects as source-owned linked typing before independent
Core; local use failures reject before summary publication.

These are intermediate results. Malformed Core, transform, image, native,
independent review and full-workspace evidence are still required for the
initial slice. Cargo uses the stable `/tmp/ash-explicit-linear-target` cache
with one job. The original target remained locked after a bounded retry;
the isolated cache was selected after checking available storage, without
terminating or cleaning another build.

The strengthened shared fixture stores a `Bool -> Int` callback in opaque
linear `K`. Its private entry invokes that callback and returns the successor;
the interface method then adds one to its answer. Two sequential entries and
settlement return 21. This checks a callable receiver and suffix work, rather
than treating an Int-only state transition as a continuation call.

The final focused source run passed nine tests, including ordinary Owner/Access
successors, contextual modifier names, opaque-import copy/drop rejection before
publication, the linked control fence, and preservation of a no-restricted-type
interface requirement over a legacy resource type. The final focused library
rerun passed twelve Core/image and source-authentication cases plus three
exact-work/small-stack regressions after the activation, refusal and dialect
repairs. Those usage cases include sole-flag
erasure, a repeated DAG edge, polymorphic packaging and delayed capture,
phantom partial type arguments, opaque fact disagreement, canonical Region
bytes, same-typed local alias mutation, both supported transforms and exact
source-authentication work with exhaustion and retry.

The image check executes the callback fixture after removing original sources
and rejects an image whose usage byte is erased. The focused standalone native
check also returned 21 after both source files were removed (79.13 seconds),
before the final source-only activation repair. The full test stage repeats it
on the final compiler/runtime. Existing newtype image refusal remains explicit;
this discriminator uses ordinary data.

Focused logs are `/tmp/ash-usage-source-host.log` (nine source tests, including
restricted nonentry-region refusal), `/tmp/ash-usage-final-lib15.log`
(fifteen library tests), `/tmp/ash-usage-architecture-final.log` (all 47
architecture tests) and `/tmp/ash-usage-native.log` (the earlier matching-native
run). Before checkpoint freeze, Markdown lint passed on thirteen changed
records/specification chapters with `MD013` disabled; 341 local references and
fifteen relevant sequent rule shapes passed manual checks. Both shared Ash
fixtures passed indentation checking, and `git diff --check` passed.

Independent product review found no unresolved finding in this bounded slice
and inspected the final fifteen-case library and 47-case architecture logs.
It reviewed publication and
linked typing, metadata/import authentication, generic traversal, both Core
validators, host admission, transforms and images. The reviewed usage module
has SHA-256
`5242410550ef2e8b51458a314712ec14a80031150ca8cacd1d88f72f804ee260`;
source-declaration authentication has SHA-256
`89db87672716372135ddd6ac47ed878f76a98b94b282feb7025366a1cd822ff0`.
The complete gate pins the rest of the candidate. This review permits the
checkpoint; it does not establish whole-language soundness or native ownership.

The final local checkpoint is a fresh complete run, with no stage reuse:

```sh
CARGO_INCREMENTAL=0 CARGO_PROFILE_DEV_DEBUG=0 CARGO_PROFILE_TEST_DEBUG=0 CARGO_TARGET_DIR="$PWD/target/codex-qualified-capture" cargo xtask verify --receipt-dir "$PWD/target/codex-qualified-capture/verification"
```

Its actual outcome and exact input pins are in
`target/codex-qualified-capture/verification/latest.json` and its stage receipts
and logs. Acceptance of this local slice requires `complete_gate: true` and
`success: true`; focused receipts alone do not establish that result. Keeping
the generated receipt outside the checkout lets it record the frozen candidate
without changing that candidate's input files. This does not integrate the
branch or complete the broader replacement acceptance rows.

The full test build exhausted `/tmp` during linking while incremental state
occupied 5.6 GB. After Cargo stopped, only this task's incremental directory was
removed. A subsequent size estimate found 111 integration-test binaries at
roughly 270 MB each, which would exceed the 12 GB tmpfs even without incremental
state. That task-owned run was stopped before another storage failure. The
final launch disables incremental compilation and debug-symbol generation;
assertions, overflow checks and all required verification stages remain enabled.
After stopping Cargo, obsolete outputs under this task's `debug` directory were
removed, preserving native caches, receipts and logs. The changed environment
is part of the verification input pins. The interrupted runs establish no
complete gate and supply no full-suite test-success claim.

### Explicit-token Lean evidence

The new Protocol, Control and Demand files passed focused gates on Lean 4.33.1,
commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, with warnings treated as
errors. The binary SHA-256 is
`e8baaa71855a616dc351028f3ad2200051b0671f423a1696a100e809302d5550`.
Run from the repository root; objects were written outside the product tree:

```sh
/home/dikini/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean -DwarningAsError=true -R docs/design/effects-logic -o /tmp/ash-explicit-token-proof/GenericMode.olean docs/design/effects-logic/GenericMode.lean
/home/dikini/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean -DwarningAsError=true -R docs/design/effects-logic -o /tmp/ash-explicit-token-proof/ExplicitTokenProtocol.olean docs/design/effects-logic/ExplicitTokenProtocol.lean
LEAN_PATH=/tmp/ash-explicit-token-proof /home/dikini/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean -DwarningAsError=true -R docs/design/effects-logic -o /tmp/ash-explicit-token-proof/ExplicitTokenControl.olean docs/design/effects-logic/ExplicitTokenControl.lean
LEAN_PATH=/tmp/ash-explicit-token-proof /home/dikini/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean -DwarningAsError=true -R docs/design/effects-logic -o /tmp/ash-explicit-token-proof/ExplicitTokenDemand.olean docs/design/effects-logic/ExplicitTokenDemand.lean
```

All four commands exited zero. Audited theorem axioms contain only standard
`propext`, `Classical.choice` and `Quot.sound`, with no `sorryAx` or custom
axioms. Independent read-only review found no remaining model finding.

| File | SHA-256 |
| --- | --- |
| `ExplicitTokenProtocol.lean` | `c356b4866e86b77b3b7e982a4bf0c2b4a8bfbad32bcb175f290496285beccdb8` |
| `ExplicitTokenControl.lean` | `5aeec35c5fdc853fea9f6db0c7d07fd09338713faff0c3849c0b6c40e4eb640b` |
| `ExplicitTokenDemand.lean` | `0fe277ac56142282ecbc345b8743cf7307fe49ec8543b44c4b6c360e08775906` |
| unchanged `GenericMode.lean` | `551e3cd2890bbd334ff0cf2927d703bab1971401acf207f7c3ad5eb2f51d3cfb` |

The [evaluation record](../design/effects-logic/explicit-linear-token-evaluation.md)
states what transfers: sequential ideal primitive accounting and the exact
saturated demand algebra. These gates do not verify nominal-wrapper ownership,
Rust traversal, source/Core translation, native realization or implicit control.

Follow the [agent workflow](../project/agent-workflow.md#verification-cadence)
for focused checks and fresh checkpoint/final gates. Match native/image results
to the candidate compiler/runtime. Syntax expansion, structural idempotency and
sugar-oriented diagnostics are TASK-0066 evidence, not base completion gates.

## Discoveries

### Initial token slice

The first public-driver tests were observed failing at the missing contextual
declaration syntax before product implementation. The existing Cargo target
lock cleared after about twenty seconds; the developer retained the same cache.

Independent boundary review identified these requirements:

- A linear nominal over unrestricted fields proves consuming use, not physical
  ownership or mandatory native close. The token protocol's realization needs
  admitted acquisition/representation contracts.
- A helper performing a legacy effect may let an outer handler discard a
  remainder containing an otherwise once-used token. Custom allocation can do
  the same; written empty rows do not establish a noncapturing path.
- Public lowering contains generated saved-view forwarding handlers inside the
  host region. Rejecting every Handler would reject the positive path. Admission
  must identify the exact generated shape, preserve its entry-access identity
  and continue checking its body.
- Core's reserved-source authentication pinned Foreign but omitted Region;
  the new host admission depends on pinning Region's canonical bytes too.
- Region buffers include a Network variant. A safe-construction allowance cannot
  admit that variant merely because it belongs to the same operation family.
- Pure and Effect Core have separate validator entry paths. The usage derivation
  must run on both, and source-declaration correspondence must authenticate the
  modifier so erasing the last restricted flag cannot trigger an early return.
- A `forall` value cannot be assumed unrestricted independently of its value
  body. Otherwise a type abstraction can package a linear value and duplicate
  it through two instantiations. Delayed type abstraction, scheme permissions
  and malformed-Core controls need an explicit rule too.
- Opaque imports initially retained only kind and identity in the source
  checking registry. Retaining usage in the private abstract fact is required
  to reject importer misuse before publishing a dependent summary, rather
  than relying on the final linked body check.
- Checking only the permission of an explicit type argument misses nested
  restricted actuals under an unrestricted partial constructor, especially
  when a phantom parameter disappears from the result type. Explicit actuals
  need the same recursive argument check as stored types.
- Independent review separated local publication from program composition.
  Local declaration, use, capture and instantiation rules complete before
  publication. The conservative complete-graph control boundary is a
  source-owned linked-program typing judgment; it rejects unsupported opaque
  helper combinations before independent Core validation. It does not require
  reconstructing dependency bodies during consumer-module checking.
- Unused implementation facts can be absent from physical Core. Source
  publication must also check their head and prerequisite actuals directly.
  That scan needs the same restricted-fact activation as the graph judgment;
  otherwise it would apply the restricted subset's legacy-resource ban to
  ordinary unrestricted programs before their deliberate retirement.
- The complete validation test ledger must include every new bounded phase.
  Canonical Region authentication adds its source-byte term alongside Foreign;
  the hand-mirrored Pure ledger also needs source-usage authentication and
  value-use checking. Omitting those terms caused three existing exact-work
  tests to fail, including a Resource result in the small-stack test rather
  than a stack overflow. The repair adds explicit phase terms while retaining
  the existing caps, exact and one-unit-short allowances, atomicity and retries.
  All three targeted regressions passed after that repair; the log is
  `/tmp/ash-usage-budget-repair.log`.
- A bounded lexer may return partial tokens with a resource-failure marker.
  Source authentication must inspect that marker before concluding that no
  modifier was present. A focused failing test reproduced the helper's former
  false success with no lexer allowance. The repair refuses that outcome while
  retaining spent work; exact, one-unit-short and fresh-retry checks cover it.
- A fresh checkpoint passed all 1,750 library tests and twenty CLI unit tests,
  then exposed two architecture failures. Returning a concrete Effect operation
  from the generic family trait violates dialect locality even when usage
  checks are correct. Effect-specific admission must remain effect-owned,
  behind a neutral validation interface. The exhaustive carrier inventory also
  requires the three borrowed `GenericMetadata` type/row/argument fields. These
  checks remain required; library success does not replace them. The repair
  moves concrete control interpretation to `src/core/effect/value_usage.rs`
  and retains a family-neutral demand-body interface. The generic default
  rejects unsupported operation families. All 47 architecture checks and the
  fifteen focused library regressions passed after the repair, with independent
  review finding no unresolved issue in that change. The neutral hook uses the
  existing charging-callback pattern to preserve cumulative work without
  exposing a private budget type. Both final focused logs are warning-free.

The product developer owns repairs and regression evidence for these findings.
They are not resolved by a source modifier, an effect-row spelling or a source
success annotation.

[Frozen-implementation lessons](../proposals/CP-0032-row-indexed-handler-contexts.md#lessons-from-the-frozen-implementation)
retain allocation timing, context lifetime, completion, declaration-owned
generic evidence, relocation and consumer-verification lessons. Worker-specific
construction failures do not create new requirements for ordinary recursion.

DN-0063 and the **Review resources elaboration** discussion provide the shared
direction and research guidance. Scoped capability dependencies and resource
completion are foundation questions, not conveniences delegated to a macro.

## Deviations

This task now plans the common interface/function foundation rather than a
combined base-plus-sugar effects rewrite. The replacement still starts from
`main` with selective salvage. Syntax/DX has a separate task; resources guide
the base from the start. The 2026-11-12 user instruction authorizes the explicit
initial nominal-usage implementation; it does not accept the remaining missing
semantics or resume the frozen delivery.
