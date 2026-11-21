# TASK-0065: Effects and Resources through Ordinary Interfaces

- ID: `TASK-0065`
- Status: complete for the bounded foundation on local `main`
- Related: [CP-0032](../proposals/CP-0032-row-indexed-handler-contexts.md),
  [DN-0063](../design/DN-0063-resources-through-typed-capabilities-and-handlers.md),
  [TASK-0066](TASK-0066-effects-resources-syntax-and-dx.md),
  [TASK-0063](TASK-0063-effects-as-interfaces.md),
  [TASK-0064](TASK-0064-retire-redundant-effects-contracts.md),
  [TASK-0069](TASK-0069-effects-foundation-proof-correspondence.md),
  [AD-0006](../decisions/AD-0006-front-end-semantic-boundaries.md),
  [AD-0007](../decisions/AD-0007-typed-core-dialects.md).

> This record documents the accepted delivery. The
> [specification](../../spec/README.md) defines current Ash.

## Bounded scope acceptance, 2026-11-21

The task owner accepted the joint contract and semantic delta for the delivered
fixed-permission, sequential, normal-return effects and resource foundation,
including wholesale legacy retirement. The owner accepted the reviewed boundary
map, recorded delivery plan and checkpoints, and the existing bounded Lean proof
as the proof evidence for closure. The retained executable evidence satisfies
criteria 2 through 8. This decision satisfies criterion 1 and closes TASK-0065.

[OrdinaryApplicationFrame.lean](../design/effects-logic/OrdinaryApplicationFrame.lean)
at reviewed commit `3fbe18477804f48ddbe44a0866fe0839e2a67753` covers fixed-U
closures and one concrete Scope-changing body. It assumes typed operand returns
and supplied execution kernel steps. The held callee prevents an early close of
its retained Scope during argument evaluation. Body entry uses the actual typed
argument and captures. Normal return preserves the result type, live support,
unique ownership, and the outside frame, and establishes the declared phases
from body entry. [Proof scope and review](effects-resources-requirements-gap-audit.md#formal-bridges).

[TASK-0069](TASK-0069-effects-foundation-proof-correspondence.md) tracks the wider
proof obligations. Native freshness, isolation, and physical release remain
primitive assumptions. New language extensions require their own design and
authorization.

### Archived execution plans

The completed delivery plans and their estimates, owners and checkpoints are
preserved in the pre-closure `main` snapshot. The
[foundation obligation and witness map](effects-resources-requirements-gap-audit.md#foundation-obligation-and-witness-map)
remains available alongside the acceptance evidence.

```sh
git show 2a7e1046:docs/tasks/explicit-linear-tokens-plan.md
git show 2a7e1046:docs/tasks/qualified-capture-and-fresh-authority-plan.md
git show 2a7e1046:docs/tasks/continuation-control-plan.md
git show 2a7e1046:docs/tasks/generic-capture-and-coroutines-plan.md
git show 2a7e1046:docs/tasks/foundation-acceptance-and-legacy-removal-plan.md
```

## Integrated checkpoint and current audit, 2026-11-14

The user authorized committing the verified candidate, creating a checkpoint,
merging it into local `main`, and auditing the remaining requirements in this
worktree. Commit `c3e826a15a6f36648a903e20324e2238f6d1e697` retains the removal
candidate. The signed annotated tag
`checkpoint/effects-foundation-2026-11-14` names that commit. Explicit merge
`0dfcfb947d2a7f71f162266cf4299f70644a13f3` integrates it into local `main`,
with parents `23cd7848` and `c3e826a1`.

The candidate and merge share tree `dc39af33332869ed8176ec42d6cf3cd07ca68a12`.
Independent review matched all seven successful gate input records, stage/log
hashes and the retained tree. The [final gate](../../target/codex-managed-construction/legacy-removal-gate/final-gate-10.json)
passed 3,489 tests across 124 targets, with no failures, ignored tests or
warnings. Six stages executed and matching documentation was reused. The
unchanged-tree evidence transfers to the merge; no duplicate gate ran.
Source-removed transformed native continuation, coroutine and opaque resource
paths passed. The [local acceptance record](../../target/codex-managed-construction/legacy-removal-gate/final-acceptance.md)
retains detailed evidence. No remote was pushed; `origin/main` remains
`368d9ca4`.

This completes the bounded removal and executable integration path. The wider
foundation and general soundness obligations remain open. The later nominal
summary-header support repair has its own reviewed evidence below.

The [requirements-to-implementation audit](effects-resources-requirements-gap-audit.md)
separates that concrete repair from proof gaps and unsupported extensions.
The later [retained evidence checkpoint](#retained-integration-and-acceptance-2026-11-21)
integrates the audit deliveries into local `main`. The
[scope acceptance](#bounded-scope-acceptance-2026-11-21) closes the bounded task.

## Nominal support and acceptance reconciliation, 2026-11-21

The [requirements audit](effects-resources-requirements-gap-audit.md#nominal-summary-support-repair-2026-11-21)
records the reproduced support mismatch, repair, opaque import control and
graph fixture follow-up. The independent reviewer cleared both local commits
on `codex/effects-foundation-gap-audit`. The repair's focused verification
covers 1,806 library tests and 151 integration tests. The 3,489-test full gate
covers the earlier retained removal checkpoint.

[Original criteria 2 and 7](effects-resources-requirements-gap-audit.md#original-acceptance-criteria)
were accepted at local-main checkpoint `0dfcfb947d2a7f71f162266cf4299f70644a13f3`.
The later retained evidence checkpoint records the new acceptance results.

## Ordinary application and early-close frame proof, 2026-11-21

The bounded Lean theorem establishes that argument evaluation cannot close
a Scope retained by the evaluated callee. It also proves typed body entry
and normal-return frame preservation in the selected model. The independent
reviewer cleared proof commit `3fbe18477804f48ddbe44a0866fe0839e2a67753`
after the model was revised to preserve typed operand identity.
[Proof scope, verification and review](effects-resources-requirements-gap-audit.md#formal-bridges).

[TASK-0069](TASK-0069-effects-foundation-proof-correspondence.md) tracks proof
work beyond this model.

## Imported callable mismatch matrix, 2026-11-21

The same imported owned-continuation fixture now checks a stored callable
and rejects answer-type, latent-row, Scope and evidence mismatches. Independent
Core validation and native execution cover the positive client. The independent
reviewer cleared `a3c6728fc72daf247dada42d03da6e8107173886`.
[Matrix, verification and review](effects-resources-requirements-gap-audit.md#imported-callable-mismatch-matrix-2026-11-21).

The [retained checkpoint](#retained-integration-and-acceptance-2026-11-21) accepts criterion 3.

## Returned readers and independent backing, 2026-11-21

One returned reader uses two supplied installations and a second reader
retains the first installation. The installation arena closes separately
from the enclosing backing. The source-removed native run returns
`(11, 22, 11, true)`, and paired Source controls distinguish the two
retained lifetimes. The independent reviewer cleared
`a7ee117490ea0a04687e1b03dcae86fce94a6b38`.
[Witness, verification and review](effects-resources-requirements-gap-audit.md#returned-readers-and-independent-backing-2026-11-21).

The [retained checkpoint](#retained-integration-and-acceptance-2026-11-21) accepts criterion 4.

## Scoped access and younger backing, 2026-11-21

The native case reads a snapshot through the original unrestricted access
after splitting it, writes through the write half and observes the change
through a delayed reader. After release, the snapshot returns its saved
scalar. The source-removed native result is `(10, 11, 10, true)`. Source
controls reject crossed access and younger backing exported through a
reader or the contract of selected lexical evidence. The independent
reviewer cleared `f14a702e77d5672286a2839dd4af6b17a97be95e`.
[Witness, verification and review](effects-resources-requirements-gap-audit.md#scoped-access-and-younger-backing-2026-11-21).

The [retained checkpoint](#retained-integration-and-acceptance-2026-11-21) accepts criterion 5.

## Completion paths and disposal order, 2026-11-21

Normal return, resume, admitted abandonment and suffix work reuse the
scoped resource, owned search and pure Ticket fixtures. The owned native
fixture closes a real temporary stream between the saved action and arena
release on both the replayed and pruned paths. Native controls refuse an
open stream at release and an attempted close before the saved action.
The independent reviewer cleared `c3249e0279c64f69b38fdbb2fc6768889bb9dcab`.
[Witnesses, verification and review](effects-resources-requirements-gap-audit.md#completion-paths-and-disposal-order-2026-11-21).

The [retained checkpoint](#retained-integration-and-acceptance-2026-11-21) accepts criterion 6.

## Retained integration and acceptance, 2026-11-21

Local `main` merge `5c847c74406578f22166ccd6f9329d72c40dc7ea` retains the
reviewed candidate `c4e11acd102da42b7afd7e5dab2ed93355b5506c` and its exact
tree `b071a3595e6c267c6867e6515d9880d143caabef`. The fresh full gate executed all
seven stages and passed 3,496 tests. Independent review confirmed the
merge tree and receipt. [Integration and verification](effects-resources-requirements-gap-audit.md#retained-integration-and-acceptance-2026-11-21).

This checkpoint accepted criteria 2 through 8. The separate
[owner decision](#bounded-scope-acceptance-2026-11-21) accepted criterion 1.

## Dependencies

The following sections preserve the original assignments and delivery evidence.
The [bounded scope acceptance](#bounded-scope-acceptance-2026-11-21) records the
current disposition of the task.

The 2026-11-14 user instruction authorizes deleting all retiring legacy
machinery and dedicated tests. The independently challenged
[delete-first priority](#archived-execution-plans)
supersedes the pending Knot donor and historical six-case fixture repair work.
Retain ordinary typing/managed ownership and native/compiler-host functionality;
challenge every condition, test and run against those surviving contracts.
The integrated checkpoint above records completed removal; this instruction
does not define additional semantics.

Implement the [authorized initial slice](../proposals/CP-0032-row-indexed-handler-contexts.md#authorized-initial-nominal-usage-slice)
under the [execution plan](#archived-execution-plans). The rest of the
shared foundation transition still requires complete contracts in CP-0032.
Specify ordinary callable/interface contracts, lexical service
selection, retained dependencies, backing validity and completion. Select the
required general type-system support and state admitted/rejected compositions,
retained restrictions and the known usage gap. Missing semantic rules return
to the shared design and proposal, not local implementation decisions.

The user's subsequent instruction authorizes the
[qualified capture/fresh authority extension](../proposals/CP-0032-row-indexed-handler-contexts.md#authorized-qualified-capture-and-fresh-authority-slice)
under its [connected execution plan](#archived-execution-plans).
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
under its [execution plan](#archived-execution-plans) and
[implementation contract](../design/effects-logic/ordinary-continuation-control.md).
Reuse existing Amb/minimax/native examples to discriminate missing rules.
Start with fixed-permission ordinary interfaces and record unsupported abstract
receiver contracts; no broader quantification is silently admitted.

The following instruction authorizes the
[generic-capture/coroutine slice](../proposals/CP-0032-row-indexed-handler-contexts.md#authorized-generic-capture-and-coroutine-slice)
under its [plan](#archived-execution-plans) and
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

### Wholesale legacy deletion, 2026-11-14

The candidate removes Source effect/control/resource declarations and operations,
builtin resources, Region/Store/Network/cleanup/hooks, their Core/runtime/image
representations, dependent libraries and dedicated tests. Ordinary construction
uses managed backing. Exact native calls and compiler Syntax operations retain
their typed synchronous paths; the Effect Core operation family contains only
`Request` and `NativeInterpret`. Existing ordinary typing, Scope/authority,
native, macro, transform and image controls remain; no retiring fixture is a
delivery prerequisite.

The same independent reviewer checked native/Syntax admission, physical-root and
evidence projection, and the specification delta. All-target compilation and the
product build passed before final lint cleanup. The
[combined gate receipt](../../target/codex-managed-construction/legacy-removal-gate/latest.json)
records the actual frozen-input results; local acceptance requires
`complete_gate: true` and `success: true`. Its acceptance record states the final
review and remaining proof boundary. This checkpoint does not complete the
broader task, commit the branch or authorize main movement.

### Managed-construction continuation, 2026-11-13

The user authorized continuation from the reviewed plan. The
[bounded CP-0032 slice](../proposals/CP-0032-row-indexed-handler-contexts.md#authorized-managed-construction-slice)
and [implementation agreement](#archived-execution-plans)
now govern the first production delivery. The same independent reviewer cleared
the boundary before code: common Core reuse, universal ordinary-construction
semantics, paid/fallible storage preparation, actual capture/evidence and quote
provenance, post-return observation ownership, and both native-pair preparation
consumers. Source region/using/custom-provider selection retires in this slice;
handler `using store` and distinct retiring control operations remain separate.

Root owns semantic/specification documents and acceptance. `verification_writer`
owns canonical product/test edits and all Cargo/native work; `verification_reviewer` owns independent
review. The first test must demonstrate the actual old construction-row/control
dependency before implementation. An opaque Packet factory with a genuine capture
and result `(42,40)` starts the connected path; all six producer groups, imported
contracts, Core, transforms, images, runtime failure and existing actual native
oracles remain required before accepting the slice. Evidence belongs to
`target/codex-managed-construction/verification`.

The initial conditional estimate covers all four remaining plan steps:
40–80 working hours, an engineering judgment with assumptions and split recorded
in the plan, not measured throughput. Revise it from connected implementation
evidence. Adapter/quote/host representation counterexamples return to the shared
agreement. The next full gate remains the combined summary/linker checkpoint
before dependent deliveries advance or pre-main integration, whichever is first.
No commit, push or main movement is included. Implementation and verification
are outstanding; the earlier documentation checkpoint is complete only for its
recorded documents.

The initial causal test has reached the expected RED: the opaque factory/client
executes to `(42,40)`, then rejects the actual provider arrow's retained
`DefaultAlloc` row. The [immutable RED receipt](../../target/codex-managed-construction/verification/packet-red-2.json)
records one selected test, exit 101, 71.93 seconds and unchanged 10,116 input
records. The earlier attempt was a test-assembly private-API error, not semantic
evidence. Independent review cleared the reproducer. The
[first green checkpoint](../../target/codex-managed-construction/verification/packet-storage-green-2.json)
passes the factory's unchanged result and exact certified scalar capture plus
three common-storage controls: refusal before tuple operands, no heap publication
on injected reservation refusal, and exact cumulative work/all-short/fresh retry
at prefixes zero and seventeen. All four selected tests pass at unchanged
10,116 inputs. Two newly unused Region helpers still warn and must leave with
their retired consumers. This is component evidence; opaque summary/transform/
checked-image/source-removal, observation-owner and all-six-group acceptance
remain outstanding.

The next causal controls exposed ambient retention in recursive and polymorphic
callables, plus an unchecked environment-entry allocation. The
[capture checkpoint](../../target/codex-managed-construction/verification/captures-green-1.json)
now passes seven selected tests, including reachable `f -> g -> x` capture that
excludes unrelated `h -> y`, closed recursive capture, polymorphic capture and
the earlier storage controls. The receipt records 75.00 seconds, exit zero and
unchanged 10,117 inputs. Independent review, nested activation, exact-work,
deep-stack and shared-disposal checks remain pending. The representation may
materialize a recursive callable from certified code at lookup; actual values
and lexical snapshots must come from its original definition activation, and
lookup cannot replay an initializer, capture operand or fresh Scope activation.
Buffer and integer audits also found that a fallible temporary reservation does
not establish fallible persistent backing when a later conversion allocates
again. Those consumers remain implementation work, together with native-pair
preparation and complete Source allocation-form retirement.

The buffer/integer audit distinguishes paid temporary arithmetic from actual
persistent backing. Independent review confirmed that the baseline already
computes temporary integer results before preparing supplied digit storage;
preserving that helper does not promise recovery from every host allocation
failure. The selected repair retains that boundary and prepares actual managed
digit backing before publication. A reserved temporary followed by a fresh
unchecked persistent allocation does not satisfy it. The governing proposal
and connected agreement now state that distinction explicitly.

The [capture boundary controls](../../target/codex-managed-construction/verification/capture-controls-2.json)
pass nine selected cases, including every short-work cutoff for the derived
projection charge, nonzero prefixes, fresh retry, original activation snapshots
and a 128-member actual external-capture chain under the unchanged work cap.
Four existing snapshot/disposal controls and the ownership-scanner fixture also
pass. The [original deep-recursion check](../../target/codex-managed-construction/verification/capture-deep-stress-2.json)
passes its 8,000-member case on a 256 KiB stack. All seven commands retain the
same unchanged 10,117-input manifest. Review found and repaired an insufficient
charge for template sorting. Independent re-review verified all seven receipts,
their logs and source pins, and cleared this 15-pass component boundary. These
results do not complete nested groups, guarded-data fault cases, evidence
adapters, explicit Scope evidence or the managed-construction slice. The next
production check extends the Packet path through both transforms, independently
validated checked images, source removal and observation ownership.

That [connected checkpoint](../../target/codex-managed-construction/verification/managed-checkpoint-red-2.json)
now passes the Packet's actual published empty `make`/`read` rows, opaque-client
refusal, exact capture, cloned/consumed observation ownership, both supported
transforms and revalidation, checked-image restoration and source removal.
The same run records 12 passes and two intended native-pair failures, exit 101,
71.86 seconds and unchanged 10,119 inputs. The Source failure belongs to the
old canonical-Host entry guard in final elaboration, before independent Core;
the runtime control separately reaches missing-owner reply preparation before
callback entry. The earlier RED attempt failed to compile a test-only private
field access and is not semantic evidence. The next product change removes the
old Host topology dependencies together with real pre-C managed pair preparation;
native symbol, ABI, Scope, phase and handler-precedence checks remain. This does not
complete the remaining construction groups or Source allocation-form retirement.

The [managed checkpoint](../../target/codex-managed-construction/verification/managed-checkpoint-green-1.json)
now passes all 14 selected cases, including actual native interpretation without
Host topology. The [five direct native-pair controls](../../target/codex-managed-construction/verification/native-pair-green-1.json)
also pass: real field and heap reservation refusal before callback entry, exact
three-unit work with prefixes and fresh retry, exact binding admission and
nonpublication of pending fields on terminal callback failure. Both receipts
share unchanged 10,119-path inputs, including one explicitly recorded tracked
deletion. Independent native review verified the receipts, product pins and
unchanged exact symbol/ABI/Scope/handler routing, and cleared this component
(18 distinct tests across the overlapping selections). The Packet opacity refusal now
asserts its exact reason and constructor-member span. Full-graph absence of
Region/DefaultAlloc still waits for dependency removal, and actual native
resource/coroutine oracles still need their connected refresh. Buffers, integers,
adapters, quotation and remaining managed reply consumers remain implementation
work.

The Source-retirement helper delivered a pinned 19-file scratch patch, then
preserved it and prepared v2 to remove orphaned Rust comments and assert the
first parser diagnostic's exact retired-keyword span. Independent review found
no Source compatibility route or lost handler/macro `using` branch. The
[corrected Source RED](../../target/codex-managed-construction/verification/source-retirement-red-2.json)
then passes the handler/transformer positive control and fails both retirement
controls: old region syntax still parses and public region imports are admitted.
The receipt records 47.21 seconds, exit 101 and unchanged 10,120 paths. Mandatory
`main` signatures corrected earlier handwritten test wrappers; that earlier
parser setup failure is not retirement evidence. The applied product patch now
passes all three [Source retirement controls](../../target/codex-managed-construction/verification/source-retirement-green-1.json),
including those positive controls, at unchanged 10,121 paths in 44.77 seconds.
The [prepared quotation-scope control](../../target/codex-managed-construction/verification/caller-quote-scopes-1.json)
also passes. These do not accept the remaining private Region graph dependencies
or quotation runtime migration. The quotation helper delivered a separately
reviewed common-construction patch; application, runtime completion and all
builds remain with the product writer.

The next causal run exposed the missing fallible final observation owner in a
pure tuple result. Its old generated-root companion failed during fixture setup
and is not completion evidence. The narrow owner now retains the existing heap
vector and uses actual fallible shared ownership. Its
[eight observation controls](../../target/codex-managed-construction/verification/observation-owner-green-2.json)
pass, including consuming/cloned observations, cross-thread last-owner disposal,
pure owner refusal and the existing internal completion handoff's primary and
secondary failure behavior. Independent review verified the receipt and product
pins. It records 1.12 seconds and unchanged 10,122 paths; two own patch backups
were included honestly, preserved under ignored evidence and removed before the
next Source candidate. The initial owner candidate's two fixture failures
(cleanup-status expectation and a Source failure before a manual counter gate)
were corrected without changing those runtime obligations.

All six existing Bytes/String cases fail in Source checking's old packed
lowering path. Cargo stops there, so a separate integer run supplies its five
Source-lowering failures. After switching those lowerings, the
[persistent-storage RED](../../target/codex-managed-construction/verification/persistent-storage-red-1.json)
exposes two actual runtime faults: packed bytes and a large literal ignore
refusal at their persistent-backing boundary. It records exit 101, 76.26 seconds
and the same unchanged 10,122-path inputs as the owner controls. The
[packed checkpoint](../../target/codex-managed-construction/verification/packed-managed-checkpoint-1.json)
now passes 20 selected tests, including actual buffer/digit backing refusal and
atomic result-envelope preparation, at unchanged 10,121 paths in 73.43 seconds.
The [connected buffer/integer run](../../target/codex-managed-construction/verification/packed-integrations-1.json)
passes five of six Bytes/String tests and four of five split tests. The two
remaining cases reach method/evidence wrappers and fail on residual
`DefaultAlloc` rows; their mathematical, byte and aliasing oracles are retained.
Independent review also found that zero-fill followed by integer digit copying
needs two traversal charges. The writer is replacing it with one paid append
into the actual reserved destination before the next receipt. Buffer/integer
acceptance remains open until those repairs and connected checks pass.

The remaining Network dependency includes worker startup, not only reply
envelopes: the entry Bytes and Worker tuple still look up the selected Host
owner. The linked-spine and worker-body validators also demand the old Region
root. The proposed coupled migration reuses exact authenticated Network
Requests under common functions, retains the sealed wrapper proof and explicit
image-unsupported boundary, and prepares both startup and reply backing through
managed storage. Independent review cleared that coupled agreement before code,
including exact wrapper ownership, receive/watch rollback and carrier teardown.
Generic Request admission or a module-name permission is insufficient.

The next integer checkpoint passes 16 managed storage controls and a separate
sign/endian append control after replacing the zero-fill/copy pair with one paid
append into the actual reserved digit destination. Independent review verified
the matching input pins, exact/prefix/all-short/retry tariffs and every actual
reservation ordinal with an unchanged nonempty heap prefix; its accounting
finding is closed for this component. Evidence/method production was still
unchanged at that checkpoint. Its first new generic-prerequisite test was accidentally
embedded in a raw Source fixture and selected zero Rust tests; it supplies no
evidence. The writer corrected test placement and restored that fixture before
the next causal run.

The corrected [adapter RED](../../target/codex-managed-construction/verification/managed-adapter-red-2.json)
selects four actual tests: the two Packet checks and restored native Source
control pass; the generic-prerequisite adapter fails during Source checking on
`FunctionOutsideDeclared`. Both Bool and Unit method actuals must continue to
produce `42` after the repair. The [quotation RED](../../target/codex-managed-construction/verification/managed-quote-red-1.json)
selects one existing ordinary quotation-helper control and fails independent
validation during transformer Source checking with `NodeType`. These share
unchanged 10,121-path inputs. They localize producer/validator work; neither is
runtime completion or final slice acceptance. The writer is now repairing the
exact method/evidence row producers and their independent mirror.

The first evidence repair moves the adapter through Source checking and final
elaboration, then fails independent Core validation at node 37. The other three
driver controls pass. The batch stops before its buffer/integer command, so it
supplies no refreshed integration result. A separate temporary test-only
diagnostic localizes both adapter 37 and quotation 72 to `validate_value` through
`validate_node_types`; it does not establish an incoming-carrier defect or runtime
completion. The temporary diagnostic must leave before acceptance.

The subsequent diagnostic confirms equal function domains and a fitting body
type; the failing predicate is body effects. Two `CoreBuilder` method-prefix
paths still add synthetic `DefaultAlloc` at authenticated anchor publication and
row recomputation. Independent review cleared removal of those exact additions,
preserving anchor/slot authentication, actual child and declared latent effects,
tails and lacks. No type-comparison relaxation is selected. The
[buffer/integer refresh](../../target/codex-managed-construction/verification/evidence-packed-integrations-1.json)
now passes all eleven cases (six Bytes/String and five split), in 49.13 seconds
with unchanged 10,121-path inputs. Its candidate includes temporary diagnostics;
final acceptance still requires the cleaned combined candidate.

The cleaned row repair passes the declared-method child/latent-effect regression
and moves the generic adapter through Source checking, final elaboration and
independent Core. Its remaining failure is runtime `InvalidControlState`, traced
through `read_stored_callable` and `return_type_application`. The other four
selected driver tests pass. Quotation's three controls pass two cases and reach
an obsolete warm Root-close-count expectation in the third; actual construction
and reuse have progressed beyond the former NodeType refusal. The strict
polymorphic extra-incoming-Bind refusal also passes. A mistyped host-budget filter
selected zero tests and supplies no budget evidence; its exact existing staged
test still needs a run.

Independent review found one missed persistent String producer in compiler
Syntax `identifier_spelling`: unlike cloning existing token backing, it creates
a fresh unchecked copy. It belongs to this slice's managed result storage, not
the later host phase/linkage redesign. The agreed narrow repair uses existing
byte/heap preparation, keeps separate Syntax/runtime work ledgers and adds actual
storage-refusal and retry controls. No new form or host permission is selected.

The next actual run passes all three quotation lifecycle controls and the
correct staged host-budget test, including first-completion cutoff, prefix
seventeen and exact/short/fresh retry. The earlier warm Root-close expectation
is retired with the generated root; transformer ownership checks remain. The
adapter runtime trace confirms generic nullary `None` reaching the stored-callable
decoder with the original ConstructorId and no payload. A separate new nullary
test initially fails parsing and supplies no runtime evidence; its multiline
datatype syntax is being corrected before the causal run. The new spelling
storage control reaches the intended RED: fresh `String("name")` publishes despite
injected backing refusal. The writer is applying the reviewed managed String
path while independently reviewing the narrow nullary-constructor erasure.

The corrected [nullary-constructor RED](../../target/codex-managed-construction/verification/nullary-constructor-red-2.json)
passes Source, final elaboration and independent Core, then fails at the intended
runtime owner. Independent review clears erasing type arguments only for the
validated direct nullary Constructor with its exact returned tag and absent
payload; other Locations keep the strict stored-callable path. The
[spelling GREEN](../../target/codex-managed-construction/verification/identifier-spelling-green-1.json)
passes the actual backing/heap refusal and work/retry control. The existing
[generic Continue pair](../../target/codex-managed-construction/verification/continue-managed-red-1.json)
still fails Source checking with `AmbiguousEffectRow` at the generated advance
header, before Core. These three receipts share unchanged 10,121-path inputs.
The agreed repair replaces only the generated allocation envelope/row and its
independent validator with common construction. Quote guard transport through
the existing transform mapping is separately reviewed; transformed images with
nonempty guards remain required, not demonstrated by lifecycle success.

The next [constructor/adapter run](../../target/codex-managed-construction/verification/managed-constructors-adapters-green-1.json)
passes six of seven controls, including direct generic nullary construction and
the prerequisite adapter's result `42`. Its new alias control stops in Source:
one nongeneralized local `None` value is used at both Int and Bool. Correct that
fixture with separately typed aliases and keep genuine polymorphic function
forwarding; no inference extension is selected. The separate
[nullary admission control](../../target/codex-managed-construction/verification/nullary-erasure-admission-green-1.json)
passes its node/registry/cell and exact-work refusals, and the spelling control
passes again. [Continue](../../target/codex-managed-construction/verification/continue-managed-green-1.json)
now passes Source but fails independent Core `NodeType` at node 10: the generated
generic constructor lacks its required Forall/type-application spine. Repair
the producer without changing constructor kind validation. The receipt's
`green` filename is not a passing result.

The applied [scope-runtime migration](../../target/codex-managed-construction/verification/managed-scope-runtime-1.json)
passes 36 of 37 retained cases. The remaining block-returned identity closure
is reused at Int and Bool and reaches a Source argument mismatch. Same-reviewer
classification of that fixture precedes adjustment; block-value generalization
is not part of the managed contract. These five receipts share unchanged
10,121-path inputs at manifest `2a8309ca`. None accepts the whole slice.

The corrected [constructor/adapter run](../../target/codex-managed-construction/verification/managed-constructor-adapter-green-2.json)
passes all seven controls. [Continue's generic pair](../../target/codex-managed-construction/verification/continue-managed-green-2.json)
now passes Source, independent Core and ordinary runtime after reuse of the
canonical constructor scheme and explicit type application. The strict kind,
identity, row and authority rules are unchanged. The
[scope-runtime suite](../../target/codex-managed-construction/verification/managed-scope-runtime-2.json)
passes all 37 retained cases after the reviewed fixture-only correction. These
receipts share unchanged 10,121-path inputs at manifest `fb25824f`.

The new [nonempty quotation image RED](../../target/codex-managed-construction/verification/quote-image-coordinates-red-1.json)
first admits the original image with its actual guard, then independently
validates transformed Core and reaches `Image(InvalidRecord)` when the original
arena identity is reused. This establishes the missing transform-to-guard
transport frontier. The bounded private mapping interface is already agreed;
its implementation and exact/short/fresh and source-removed image checks remain.

The subsequent mapped component passes all four selected checks at unchanged
10,121-path manifest `f2066ede`: bounded node mapping, unchanged default tariff
plus candidate work, actual nonempty-guard images through both transforms after
source removal, and the full staged host budget. The image control observes
unused `42` and reached `ForeignBinding`; it does not enable a compiler host at
runtime. Independent review verified the exact receipts and ten pinned files.
The first attempt was compile-only because three new assertions requested error
equality; exact-variant assertions repaired only test syntax before this run.
Network runtime integration and global allocation-fact removal are still pending.

A further actual-backing audit found five Syntax tuple sites that reserve heap
cells but allocate their field buffers unchecked. They serve Identifier captures,
repeated capture lists and syntax node/group results. Independent review confirmed
that host metadata reservations do not prepare these persistent fields. Include
their backing repair in this slice, retaining the existing paid Syntax ledger
and field/handle order. No phase redesign or whole-host rollback is selected;
the new storage refusal controls and connected host-budget refresh remain work.

The integrated [Network-focused run](../../target/codex-managed-construction/verification/network-managed-focus-1.json)
passes 25 of 27 selected cases. One failure is an obsolete RegionClosure finder;
the combined native/Network/cleanup driver reaches genuine independent Core
`RetainedRelease` at node 1526. The separate
[worker run](../../target/codex-managed-construction/verification/network-workers-focus-1.json)
passes all 18 cases, including distinct startup/incoming bytes, no main replay,
actual managed refusals, FIFO restoration and watch/send behavior. A focused
Continue mutation test separately stops at its obsolete RegionClosure finder;
retaining the common Function's same Match and ports/row mutations is the narrow
fixture correction. These results share unchanged manifest `48e88c63` and do not
accept the combined driver failure.

Independent review localizes `RetainedRelease` to focused Store replay: normal
Resource exit sets unsafe release when its drain work is not Empty. Both capture
models already transport generic Constructor type applications. Trace the actual
Pending/Unknown drain transition before changing code; no Some/None exemption or
weaker release guard is justified.

The [Packet full-graph RED](../../target/codex-managed-construction/verification/packet-fullgraph-red-1.json)
fails at the actual compiler Region namespace dependency, proving that the new
assertion detects the retained graph. The writer has now removed that private
injection and its packed/control/Network edges, plus Cleanup's saved-allocation
association only. Real callback/body rows, capture, execution and compiler Syntax
dependency activation remain. The connected post-removal checks are pending.

The post-removal driver run passes all seven managed controls, including the
full Packet graph and summary absence assertions. The exact Continue
ports/rows/transform mutation control also passes. At unchanged manifest
`c0fdf1d3`, the broader Network and worker selections pass 24/27 and 15/18:
five direct Effect-elaborator fixtures now expose `InternalCoreInvalidPayload`
while transferring Pure checked fragments into Effect Core. They supply no
runtime/protocol evidence. The public file driver selects Effect checking and
assembly explicitly; removing the allocation dependency does not change that
policy. Both dialects retain the same common construction contract.

The combined driver's genuine retained-release failure persists. A temporary
test-only observation confirms Pending drain work, empty facts and progress one
at the focused exit. Find the actual state transition; remove the observation
before acceptance. The writer is separately localizing the fragment-copy build
owner, without fallback or coercion. The new Syntax tests are now applied
without the production field-buffer patch for their causal RED. Final connected
verification, specification application and slice acceptance remain outstanding.

The three new Syntax tests reach their intended field-buffer RED: the old code
skips field reservation and reaches heap-cell refusal instead. At unchanged
manifest `841a4780`, the direct fragment diagnostic identifies the actual build
owner: `relocate_completed_module_group<Pure>` rejects ordinary Pure nodes through
the old compiler-foreign whitelist left for Region lowering. Independent review
confirms that the existing exhaustive common-node remap already preserves
children, arena/bounds, identities, types, latent/evaluation rows and work.
Remove only that obsolete gate and retain strict independent Effect validation;
no fallback or new profile is selected. Syntax's separate production patch also
has static review, preserving its existing work and publication boundaries.
Both repairs still require their actual refreshed results. The focused Store
trace remains Pending/empty-facts/progress-one, so its separate failure is open.

The next frozen batch, unchanged manifest `c3e1b6aa`, closes both component
repairs: the three Syntax field/heap tests pass, and all five Pure-fragment
promotion failures disappear. Network passes 26 of 27 selected tests and all
18 worker tests pass. The private Syntax suite passes 45 of 49; its four failures
expect the removed generated allocator's close event. Independent review clears
changing only those expectations to zero, preserving actual host authority,
causal refusals and other lifecycle counts. See the
[Syntax storage receipt](../../target/codex-managed-construction/verification/syntax-tuple-fields-green-1.json),
[Syntax suite receipt](../../target/codex-managed-construction/verification/syntax-host-managed-regression-1.json),
[Network receipt](../../target/codex-managed-construction/verification/network-managed-focus-3.json)
and [worker receipt](../../target/codex-managed-construction/verification/network-workers-focus-3.json).

The remaining combined failure now has a measured cause: common payload Call
`Waiting(key)` at Source bytes 1131–1143 returns through the Clause without a
case fact. The later Step match therefore explores `Done` and returns zero with
Pending drain work. The
[focused trace](../../target/codex-managed-construction/verification/managed-drain-owner-3.json)
and independent review confirm that this is missing structural constructor
recognition, not a missing Probe rule. The plan records the agreed exact
constructor/tag/payload boundary before implementation. Repair and actual
negative/refusal checks remain pending; no release guard is weakened. Remove
all temporary diagnostics before final acceptance. Final connected verification,
specification application and slice acceptance remain outstanding.

Final fixture auditing identifies three retained-drain files whose outer
Region/allocation `using` wrappers serve storage only. The plan records their
test-only scratch migration and exact consuming text-matchers before edits.
Actual Store association, captured authority, fresh post-checkpoint construction,
cleanup/drain, outer discard and unfinished-release refusals remain. Only the
fresh-answer allocator-identity differential and two Source Region-placement
tests retire. The shared-aggregate-origin validator test moves to actual common
Tuple/Bind coordinates while retaining both release refusals. These changes
have no production-model or native-oracle scope; actual verification remains
with the product writer.

The repaired constructor projection now passes the original combined
native/Network/cleanup driver. At unchanged manifest `3527e6b2`, its two direct
constructor controls, all 49 private Syntax tests, the unknown-result origin
refusal and the Packet transformed/revalidated/checked-image/source-removal
test also pass. The Packet receipt exercises the public file pipeline's actual
Effect route with common nodes throughout; it is not a separate Pure-route
receipt. The
[combined result](../../target/codex-managed-construction/verification/managed-drain-green-1.json),
[constructor controls](../../target/codex-managed-construction/verification/constructor-case-focus-2.json),
[shape control](../../target/codex-managed-construction/verification/constructor-shape-focus-1.json),
[Syntax suite](../../target/codex-managed-construction/verification/syntax-host-managed-regression-2.json),
[unknown-result refusal](../../target/codex-managed-construction/verification/retained-origin-unknown-focus-1.json)
and [Packet image](../../target/codex-managed-construction/verification/packet-image-managed-graph-1.json)
retain actual unchanged input/log pins. Independent review cleared the repaired
constructor structure and confirmed removal of temporary diagnostics. These
passes close the measured impossible-branch failure; final slice acceptance
still requires the remaining producer and integration checks.

The recursive-backing audit identifies two further preparation seams: a mixed
recursive group's pending initializer list and a filtered projection's retained
member list reserve for the full group but can contain fewer elements before
`Vec::into_boxed_slice`. That conversion can shrink, so exact-size tuple backing
arguments do not transfer. The proposed minimal repair retains each already
prepared Vec in its private owner. It changes no Core form, capture order,
lexical snapshot or work contract. Independent review and true nested-group and
guarded-data refusal controls remain pending; same-group/two-activation evidence
does not establish those cases. Native oracles, affected regressions and final
specification application remain outstanding.

Independent review clears retaining the two prepared recursive Vecs in their
existing private owners, without changing order, tariffs or publication. The
product writer owns that repair and the true nested maker-2/maker-7 control:
outer `f -> g -> x`, distinct inner `h -> outer f`, actual call results `(2,7)`,
certified captures, absent dormant values and distinct lexical snapshots.
A separate scratch helper may change only
`recursive_data_initializers_store_each_slot_before_entering_the_next`: retain
its initialized heap prefix and actual two-Data slot/store sequencing, add one
`keep` function capturing the first Data, and check its exact projected capture
through `lookup_with_work` and supported Evaluation ownership. The mixed group
has three members and two pending initializers. Preserve work prefix 25,
all-short/fresh retries and four actual Vec reservation fault points; do not
claim that this hook intercepts standard Box or Arc allocation. The writer alone
applies the pinned test patch and runs the combined checks. This agreement
precedes scratch edits and adds no production API or fixture framework.

The seven normative and eighteen related documentation updates are now applied
to this uncommitted candidate after fresh independent review. The
[application record](../../target/codex-managed-construction/documentation-staging/application.json)
pins all 25 exact before/after contents. Canonical Markdown lint, 1,024 relative
link checks and `git diff --check` pass. These are documentation checks, not
product acceptance or a new proof run. The earlier temporary drafts were lost
between environment sessions; this reconstruction was reviewed again rather
than transferring their old review.

The frozen [workspace diagnostic](../../target/codex-managed-construction/verification/managed-workspace-diagnostic-2.json)
now covers all targets and features with `--no-fail-fast` and one test thread.
It exits 101 after 827.22 seconds with unchanged inputs: manifest `0a699ad6`,
10,121 paths and five tracked deletions. The
[target ledger](../../target/codex-managed-construction/verification/managed-workspace-diagnostic-2-target-ledger.json)
records 4,498 passes and 292 failures across 147 target processes; 32 targets
fail. Ten nested child summaries are excluded from those totals. The library
contributes 2,348 passes and 122 failures. These counts describe the diagnostic,
not completed acceptance or the seven-stage gate.

The three transformed, source-removed native controls pass with their original
oracles `21`, `(231,20,true)` and `(151,140,160,135,true)`. The new nested capture
and mixed recursive-data controls pass, as do the migrated cleanup-callback
substitution and shared-aggregate-origin refusals. Remaining failures still need
classification and repair. Confirmed stale premises include generated
DefaultAlloc rows, Region construction finders, provider fixtures, generated
allocator-close counts and exact work costs for removed structure. The
architecture failure reports changed type-field inventory entries; its other
46 controls pass.

The deep-cleanup failure is repaired at Source family selection. Its measured
producer was the ModuleCheck/Pure operation placeholder: a cleanup-only module
selected Pure after implicit allocation facts disappeared, leaving Unit typed
Int. The existing paid control-syntax scanner now selects Effect before that
placeholder can be retained. Independent validation remains unchanged. The
[original 24-cleanup/256 KiB control](../../target/codex-managed-construction/verification/cleanup-structural-green-1.json)
passes again, including its actual cleanup-capacity refusal.

Pure method capture publication now uses completed authenticated method roots
after transfer. The
[original regression](../../target/codex-managed-construction/verification/pure-method-capture-green-1.json),
[imported implementation/private-helper consumer](../../target/codex-managed-construction/verification/imported-pure-method-capture-green-1.json)
and [exact global-demand budget](../../target/codex-managed-construction/verification/pure-capture-demand-budget-green-1.json)
all pass at unchanged manifest `6d5c2d92`. The imported consumer independently
validates Core and executes `42`.

Three further focused checks pass at unchanged manifest `ca7613fe`: the
[Pure newtype metadata repair and linked execution](../../target/codex-managed-construction/verification/pure-newtype-metadata-green-1.json),
[control-selection exact/short scan](../../target/codex-managed-construction/verification/source-control-selection-green-5.json)
and [continuous constraint-owner control](../../target/codex-managed-construction/verification/continuous-constraint-owner-green-1.json).
The newtype repair applies the existing paid Pure projection after strict
zonk/support normalization and before unchanged builder admission; Source
schemes and Effect metadata remain full. The scan's actual resolved callback
wrapper gives costs Pure `1`, direct `4`, nested local `7`, implementation `5`.
The shared constraint prefix consumes `286203`, evidence adds `18012`, and
cut `304214` refuses cumulatively while a fresh exact evidence budget succeeds.
Original wide/stack controls retain their limits.

The [sixteen-target integration run](../../target/codex-managed-construction/verification/affected-managed-targets-2.json)
executes 580 passing tests and one failure with the same unchanged inputs.
Fifteen targets pass completely, including all twelve real native storage cases.
Readonly Bytes preserves its actual C checks and trace `b`; the other eleven
traces are empty, all executables return `42`, and split checks exact quotient
`2^248` and remainder zero. The remaining provenance test reaches an old
allocation-Bind arithmetic finder after its common Function checks now succeed.
Its exact checking/codomain origins must move onto the actual common Add node.

The [whole module-newtype target](../../target/codex-managed-construction/verification/module-newtypes-managed-refresh-1.json)
passes 21 tests, including the original five-case constructor matrix, and fails
two old allocation-row negatives. Preserve their exact pure Source inputs as
positives. Separate genuinely effectful constructor wrappers must still fail at
the original callback/return annotation boundaries with exact Source-owned
reasons and spans. The reviewed plan records that tests-only migration.

The [subsequent newtype/provenance run](../../target/codex-managed-construction/verification/annotated-newtype-provenance-green-1.json)
passes all 23 module-newtype tests and all four provenance tests in 52.79 seconds
at unchanged manifest `ab24164a`. The two explicit Tick negatives retain strict
Argument/DefinitionResult reasons and actual occurrence spans; the original
pure constructor inputs succeed. The arithmetic provenance finder now selects
the unique actual common Add at the Source body span and retains the original
checking and declared-codomain causes.

The [five-test capture-model run](../../target/codex-managed-construction/verification/network-capture-model-green-1.json)
passes three controls but fails both Network fixtures before graph construction:
their empty globals input legitimately yields no graph after implicit Region
removal. The reviewed correction supplies the real linked `start` binder and
its unique Core initializer through the existing globals argument. Source,
canonical Request selection and all static event paths remain required. The
subsequent run below reaches and passes those checks.

The reviewed resolver, scoped-evidence and nine source-inventory migrations are
applied, together with the Network root-input correction and both split
terminal-consumer ports. Split retains
all-short work cuts at prefixes zero and `17`, fresh retries and all three real
reservation cuts; the actual consumer tariff is `137`. Root completion still
needs an admitted internal Region.entry fixture; no teardown-only companion
replaces its authentication checks. The next four scratch migrations address
the common tuple's exact operand order and public observed packed content.

At unchanged manifest `a043d408`, the
[capture-model run](../../target/codex-managed-construction/verification/network-capture-model-green-2.json)
passes all five controls in 81.71 seconds,
[split terminal-consumer run](../../target/codex-managed-construction/verification/managed-integer-split-consumer-green-1.json)
passes both in 1.30 seconds, and
[resolver query run](../../target/codex-managed-construction/verification/resolver-explicit-effect-query-green-1.json)
passes both in 1.48 seconds. The actual Network paths, split exact/all-short/
reservation consumers and explicit Demand query/staging owners are reached.
The [four integration targets](../../target/codex-managed-construction/verification/scoped-evidence-source-inventory-green-1.json)
pass all 41 tests in 54.93 seconds: diagnostic rendering five, library imports
seventeen, resource-module inventories seventeen and scoped evidence two.
Root independently read back the logs and their input/log hashes. These results
do not update the earlier workspace totals or establish Step 1 acceptance.

The reviewer cleared the next tuple/packed and exact interface-group count
patches. The plan also records the two polymorphism migrations, three scheduling
storage-wrapper removals and six evaluator behavior-test ports before code.
Eight internal evaluator consumer obligations remain open pending authentic
fixtures; the two formerly passing empty-environment scans are not capture proof.

The internal root fixture now has a reviewed construction recipe: exact
canonical defining facts and a genuine entry Region pass unchanged independent
Core admission before the original runtime records are installed. Admission is
not yet demonstrated. Review corrected the recipe's budget claim: direct
preparation remains four Cleanup units, while full observation needs one more
Evaluation unit on the same meter. Keep the original zero/three cuts, add the
connected four-unit observation refusal with owned completion, and require five
for full success/fresh retries. No runtime charge changes. Three other internal
fixture gaps remain. The reviewed Source Region-exclusive three-test/eleven-
fixture retirement is separate; all general native and macro obligations remain.
All 1,159 current relative file links across changed documentation resolve.

The [eight-target managed-value/control run](../../target/codex-managed-construction/verification/managed-value-control-targets-1.json)
passes all 234 tests in 206.02 seconds at unchanged manifest `08bd1157`:
data/ADT 32, native pointer pair three, interface validation two, macro host 43,
packed Core nine, polymorphism 44, scheduling twelve and surface macros 89.
This includes the original 10,000-member cyclic small-stack check and actual
native execution after source removal. The reviewed three-test/eleven-fixture
Source Region retirement is applied; other retained native and macro tests pass.

The [ordinary evaluator run](../../target/codex-managed-construction/verification/managed-eval-behavior-green-2.json)
passes five of six tests in 88.62 seconds with the same inputs. Deferred evidence
fails at its adapter-anchor finder before evaluation; the reviewed correction
joins exact catalogue index, expectation and occurrence while retaining
role/node identity and all timing assertions. The earlier compile-only attempt
exposed two test namespace paths and ran no tests. Root independently checked
both logs and their input/log hashes; no new workspace totals are inferred.

The [existing-binary calibration measurement](../../target/codex-managed-construction/verification/calibration-endpoint-measurement-1.json)
completes in 2.03 seconds without another build. Both normal/diagnostic limits
and observed/unobserved runs preserve outputs `7` and `42`. The six work
endpoints are `[72,516,0,0,190,484]` for precedence and
`[699,7650,30,0,959,4019]` for the effect fixture. The reviewed test correction
requires exact zero only for pure module-linking and both linked-interface
endpoints; all other work remains positive and all capacity/timing/parity/
once-only checks remain. The [whole observer target](../../target/codex-managed-construction/verification/measured-calibration-observer-green-1.json)
now passes all three tests in 49.86 seconds at unchanged manifest `8bedf832`.

At those same inputs, the [twelve selected library tests](../../target/codex-managed-construction/verification/managed-root-evidence-library-1.json)
record eleven passes and one failure before evaluation in 77.07 seconds. All
five authentic raw-root cases pass unchanged strict Core admission, including
four-unit preparation, observation refusal on that exhausted meter and fresh
five-unit completion/retries. The actual observation-owner refusal companion
also passes. Three other internal consumer fixture gaps remain. The deferred
anchor correction passes; the next assertion incorrectly expects a second
type abstraction. Independent producer review confirms one outer abstraction
over head `A` then method `X`, followed by the prerequisite evidence Function
and direct Source Function. Correct only that expectation, requiring the actual
owner, head/source parameter counts, ordered kinds and complete Forall scheme;
keep all runtime once-only, ordering, discard and body-unentered assertions.
Runtime timing for that test is not yet demonstrated. Root independently
verified both receipts and input/log hashes.

The 33-test host audit distinguishes removed root observations/fault premises
from genuine macro authority, disposal, publication and budget contracts. The
reviewed narrow ports are recorded before code in the plan. No surviving
disposal defect or typed-host replacement is inferred. Next checks cover the
deferred execution and the host test migration. After those ports are coherent,
run one all-library discovery to identify remaining first failures; refresh the
architecture field inventory separately. This is not a whole-workspace gate.

The [all-library discovery](../../target/codex-managed-construction/verification/managed-library-discovery-1.json)
records 2,400 passes and 73 failures in 262.24 seconds at unchanged manifest
`8dd997c3`. Its [first-owner list](../../target/codex-managed-construction/verification/managed-library-discovery-1-first-owners.json)
matches all 73 final failure names; six nested child summaries are not added to
the library total. The [complete architecture target](../../target/codex-managed-construction/verification/managed-architecture-refresh-1.json)
passes all 47 tests in 103.68 seconds at the same inputs. Root independently
verified both logs and input hashes. These are current library and architecture
results, not new whole-workspace totals or Step 1 acceptance.

Of the exact 33 migrated host tests, 31 pass, including both cumulative-budget
cases with remainder three and the four-module census. Two retained trace/
failure assertions still assume the removed allocation host. Require no active
canonical-default capture and zero allocation events in the step-local trace,
retaining its two local calls, handler/operation identity, live guard, interval,
capture/resume and balance checks. The repeated genuine transfer refusal keeps
its exact plain ResourceCapacity primary; remove only Report-only projections
that depended on the retired secondary fault. This does not observe a separate
CleanupStatus record. Independent review cleared both producer-based changes.

The deferred case now executes to `42`, enters each selected node once and
records outer-call/adapter/evidence/source-Function/argument positions
`7/9/13/16/17`. The outer Apply Enter precedes evaluating its callee; correct
only that old ordering premise. Keep evidence before argument, one discard and
no source-body entry. All five raw-root tests pass again. Three resolver
duplicate-route tests also need their actual canonical empty-row assertion and
exact removal of one former DefaultAlloc comparison unit: global `26 -> 25`,
both implementation paths `29 -> 28` and interface `32 -> 31`. Preserve all
closure/support identities, capture-work meters, snapshots and short/exact/
retry checks. The same reviewer checked the actual comparison tariff before
scratch code. Next run these six consumers together; do not repeat broad checks
until a new change or unresolved concern requires them.

The remaining failure list spans Core validation/capture/transforms, evaluator
consumers, Source elaboration, driver/native discovery and summary/evidence
accounting. First owners alone do not establish production defects. Keep the
three authentic internal evaluator fixture gaps and internal Region validation
obligations open. The [four-transform audit](../../target/codex-managed-construction/transform-four-triage-20261114/verdict.md)
separates obsolete Source construction/folding premises from exact remapping
budgets and still-required internal producer coverage; no new work total is
guessed. These dispositions and actual checks remain required before acceptance.

The [six-consumer retry](../../target/codex-managed-construction/verification/managed-six-consumer-green-2.json)
passes all six in 85.48 seconds at unchanged manifest `3a35053d`. Deferred
evidence now passes the full `42`, once-only, ordering, discard and body-unentered
checks. Both host consumers and all three exact resolver route checks pass.
The earlier attempt stopped at a test accessor dereference compile error and
ran no tests; the exact cause remains ResourceCapacity. Root and the same
reviewer independently verified the successful receipt and hashes. This does
not recompute the all-library failure count.

Next, preserve four runtime consumers while porting their actual accounting:
cleanup and registration acquisition precharge three/four units for the
one-entry environment, followed by one Capture lookup unit. Exact totals are
four/five. A one-short refusal belongs to Capture with requested one, available
zero and no frame, key, event or counter publication; earlier cuts remain
Acquisition failures. Keep zero/nonzero prefixes, fresh retry and capacity
reuse. Sequential Ask continuations contain two actual frames after allocation
context removal: handler plus pending Bind or PrimitiveLeft. Keep one-frame
refusal, exact two-frame success/reuse, two genuine Requests and two Resumes or
Discards. No production charge, cap or source fixture changes. Independent
review confirmed these paths before code.

The [ten elaboration dispositions](../../target/codex-managed-construction/elaborate-ten-triage-20261114/verdict.md)
are independently cleared for test-only scratch. Preserve the original native
Request/chi/Scope contract behind the common Function, all six callback sources
and actual row/support identities, exact selection scan depth/stack and the
three-module width-eight authorization graph. The private ordinary Pure graph
honestly has no capture-publication demand; retain separate actual Effect
consumers. Real Cell operation discharge, initializer and control checks remain.
Source-derived local tariff candidates are match `17`, tuple `4`, relational
interface `12` and resolved type copy `4`; none has fresh execution credit yet.

Two internal nonentry Region consumers will reuse the authenticated raw
fixture's canonical facts. Add a distinct first source-owned Type parameter
projected from an ordinary `keep<R>` header, with its actual name span, module
and resolved identity. It supplies raw Core kind metadata; it is not a claim
that `keep` elaborates into a Region. Keep the generated outer entry and build
a genuine nested nonentry scope with its distinct registered owner, fresh
access, actual preceding outer view, matching System provider and Unit body.
Retain the source/relation and valid containment spans through unchanged strict
admission, then select the unique nonentry node. A generated access does not
establish structural-region header classification; use the source module's
first parameter ordering directly. Keep both runtime payload/refusal tails
unchanged. Any first admission failure returns for review, without a validator
exception. The callable-slot fixture remains separate. Root prepares this
ignored scratch, the helper prepares only the ten elaboration tests, and the
writer owns canonical application, the four runtime tests and all execution.

The [combined runtime/elaboration/raw-fixture retry](../../target/codex-managed-construction/verification/managed-runtime-elab-raw-2.json)
passes all 21 selected tests in 80.65 seconds at unchanged manifest `32f0c293`.
Both nonentry fixtures pass unchanged strict admission and their original
runtime disposal/refusal tails. The five entry-root regressions, four runtime
accounting/quota controls and ten elaboration consumers pass together. Local
tariffs `17/4/12/4` now have actual exact/short execution evidence. The first
attempt was a compile-only failure from two private-field accesses in tests;
using their existing public getters fixes the assembly without changing the
contracts. Root and the same reviewer checked receipts/hashes; the reviewer
also matched every recorded input. No new all-library total is inferred.

Next port four ordinary evaluator consumers. Sequential tuples retain counts
`8/32/128`, result `42` and maximum frame bound `24`, with the exact authored
common Tuples, ordered `1/2` operands and once-only entries. Lists retain
`16/64/256`, exact sums and the same bound, tying Cons to its actual List nominal,
`(Int,List)` payload and ordered `n,acc` construction with one entry per element.
Both require empty effect traces and zero in every legacy allocation-frame
observation. The split control retains both original Sources: exact Read request,
canonical IntegerSplit256 call and operand order; its exact Parts arm body runs
only after the genuine Resume and never after Discard, preserving true/false
results and mutually exclusive single Resume/Discard. Newtype erasure keeps
both original Sources, `42`, equal heap-cell counts and complete empty effect
traces. Keep all actual frame/operand/control checks while retiring only removed
context/allocation premises. The same reviewer checked these consumers before
code. Remove the newly orphaned test-only active_region_api helper and its sole
test-only RegionApi import; leave other code untouched.

The effect-coordinate summary test needs a real second Source owner after its
implicit dependency disappeared. Add a dedicated ordinary donor module with a
public Other effect and import it by namespace from its otherwise unchanged
entry fixture. Keep the entire test, invoke body, First/Second captures,
wrong-owner/source-Arc/module/coordinate mutations, measured short/exact/fresh
checks and final Source/record expiry unchanged. Independent review confirmed
the donor's separately checked record and that local defining-source order
remains first. This supplies no privileged resource API.

One transform consumer ports its unchanged `1 + 2` Source from legacy buffers
to the actual common Add and unique folded Int `3`, retaining ordered operands,
full Int/empty-row facts, exact issuing Source origin and ConstantFolding cause.
Keep registry Arc identity, the complete global type-parameter row for
`F : Type -> Type`, fresh arenas and
both independent validations. The other three transform obligations stay open.
Root prepares ignored donor/transform patches; the writer owns canonical
application and the next focused six checks. A broader run remains separate.

The [ordinary/donor/transform run](../../target/codex-managed-construction/verification/managed-ordinary-donor-transform-1.json)
passes all six in 82.53 seconds, with no warnings, at unchanged manifest
`9f8b4150` (10,122 inputs and 16 tracked deletions). The reviewer checked every
input and root matched the receipt/log pins and exact six results. These are
focused results, not a replacement library count or Step 1 acceptance.

The next shared test producer moves the authenticated raw Region assembly once
from evaluator tests into Core validation test helpers. Its three explicit modes
are RootUnit, NestedUnit and CapturedFunction. It returns the strictly validated
program together with the same actual Sources and module relations used for
admission. Existing root/nonentry graphs and runtime tails remain unchanged.
The capturing mode retains the original ordinary closure Source as provenance,
but builds an internal RegionClosure explicitly; it does not claim ordinary
Source still lowers that way. One captured Int plus code requires two slots,
with a direct RegionAllocate returning StorageView, the actual access context
and exact nonempty DefaultAlloc creation row. RegionFromBacking has a different
contract and cannot supply that storage. The stored-callable test then keeps its
existing record mutation `42` to `43`, heap/completion transfer and actual
callable execution through the supplied slots.

Three Core tests port obsolete universal Effect-dialect bans to positive
independent admission of common functions, raw buffer leaves and constructors
in both dialects. Preserve the existing reachability, types, empty construction
rows and registry/provenance checks. Add a separate negative that first admits
the genuine internal RegionClosure, asserts its nonempty creation row, then
erases that row and requires NodeType rejection at that closure. A common
Function positive does not replace this internal obligation. The same reviewer
cleared this boundary before code; root owns ignored shared-producer/slot
scratch, a helper owns ignored Core-test scratch, and the writer alone applies
reviewed hunks and runs checks.

The writer also ports three ordinary closure/restoration consumers. Imported
opaque evidence must retain exactly its actual receiver and selected-method
captures, tied to the first runtime program, exact Function and certificate.
The delayed-adapter restoration test is renamed around branch ordering; empty
ordinary environments do not establish allocator or environment discrimination.
The Continue carrier keeps its actual sole Store boundary, reservation/key
atomicity, three captured frames, live cleanup, Checkpoint/Continue ports,
branch-once result Some77, missing-key None and final cleanup. Retire only
Region/default-handler premises and require no Region invocation. These exact
claims were reviewed before implementation; internal raw-closure coverage stays
separate. No production API, validator exception or bounds change is authorized
by these fixture migrations.

The [connected closure/Core run](../../target/codex-managed-construction/verification/managed-ordinary-core-raw-1.json)
passes all 16 in 81.66 seconds without warnings, at unchanged manifest
`f442425f` (10,122 inputs and 16 tracked deletions). The actual CapturedFunction
fixture passes strict admission; the original stored-slot tail executes `43`,
and erasing the actual nonempty closure creation row rejects at that exact node.
All three common-node admissions, three ordinary closure/restoration cases,
five root controls, observation-owner refusal and two nonentry runtime controls
pass together. Before execution, review corrected an opaque Data receiver
assertion to inspect its actual Location and same-heap Hidden constructor with
payload `21`; it is not an erased newtype. Root matched receipt/log pins and the
exact 16 results. The same independent reviewer matched all recorded inputs.
Focused success does not update all-library totals or accept Step 1.

The next driver boundary has separate pre-code review: five tests, excluding
the relational and wide exact-ledger repairs. The exclusive cfg(test) native
fixture rotates its existing NativeInterpret under the actual common
RecursiveBind, preserving every node, member, initializer, type, origin and
symbol/interpretation owner. Derive the interpreter's outward row from the
original group body; retain empty initializer creation rows and recompute the
group row from them and the new body. Keep the interpreter last, strict linked
revalidation, every-short scan cost equal to node count, missing-binding refusal,
exact supplied ABI/callback once and execution after Source removal. Root owns
ignored helper scratch. The helper's next ignored driver-test patch removes only
the accidental third entry-owned ABI collision and obsolete Region initializer
query observations. Keep the two genuine defining-module collisions/aliases,
final destination equalities, physical diamond graph, Cell control, summaries
once, all three body counts `(1,0)` and results `42`. The writer owns canonical
integration/execution and the same reviewer checks patches and receipts. Current
closure/Core checks remain first; no genuine consumer is replaced by this port.

The [driver run](../../target/codex-managed-construction/verification/managed-driver-five-1.json)
passes all five in 81.90 seconds at unchanged `a90f4177` (10,122 inputs and
16 tracked deletions). Root matched receipt/log hashes and exact results; the
reviewer matched all inputs. Native relocation passes linked revalidation,
source-removed execution, missing-binding refusal and every-short discovery.
The two actual ABI/body consumers also pass. Three new warnings identify
exclusive cfg(test) orphans after their final callers were removed. Remove only
InitializerRootObservation with its TLS/recording block and sole
`global_initializer_source` helper, plus `owns_generated_variable`; preserve all
production query collection, charging and analysis. Independent review confirmed
that scope. The five-test run itself is not warning-free.

Next repair two Core transform assertions that still demand RegionBuffer
arithmetic. Keep their five original stateful Sources/results and complete Cell
relation, both transforms, strict admission, acquisition/handle correspondence
and swapped-method refusal. Check the actual common Add's ordered literals,
Int type and empty creation row: `90 + 9` in the Tick handler and `40 + 1` in the
Cell initializer. Identity retains that Add and origin; folding produces `99`
and `41` with ConstantFolding caused by the exact original Add origin. No source,
helper fixture, product transform, bounds or stateful behavior changes. The
writer owns these two tests and orphan cleanup after exact scope review; root
records the plan and the same reviewer checks the patch. Then run one fresh
all-library discovery with frozen inputs and a complete failure-name inventory.
This updates remaining work and checks the changed consumers together; it is
not the separately scheduled seven-stage acceptance gate.

A separate private-constructor probe precedes that discovery. Common Constructor
validation excludes closed Resource/Store/Network representations, while the
retained RegionTuple path also excludes Region representations. Use the existing
strictly admitted RootUnit fixture and its real Sources/relations, graft only
an exact HiddenRegionView common Constructor into a reachable typed Bind before
the original Unit body, and require Registry rejection at that constructor.
This tests admission, not a runtime safety exploit. Root prepares ignored test
scratch; the writer first runs it with the two literal-transform ports. If it
is accepted, preserve that causal failure before changing production admission,
and have the same reviewer confirm the existing private-representation contract
and smallest guard. No Source Region syntax, fabricated API or validator waiver
is permitted. A rejection for another earlier cause returns for producer review.
Only then apply a justified repair and run the frozen library discovery.

The [causal three-test run](../../target/codex-managed-construction/verification/managed-core-fold-private-probe-1.json)
reports two passes and one failure in 78.34 seconds at unchanged `d22cc87a`
(10,122 inputs, 16 tracked deletions), with no warnings. Both transform consumers
pass, including all original stateful answers and malformed-provider refusal.
The private-constructor probe fails because validation returns a checked program,
not because of an earlier owner: canonical HiddenRegionView common Constructor
node `6` is reachable through Bind `7` under the genuine Region root. Root
matched the exact receipt/log hashes and results. The reviewer checks the full
input record and existing contract before production repair. Restore the same
closed Region constructor restriction already enforced for RegionTuple in the
common Constructor guard only if that review confirms the contract; do not
alter the expected negative or claim a runtime exploit. The preceding warning
owners are gone. Follow the repair with the planned full library discovery;
Step 1 and milestone-wide acceptance remain open.

Independent review confirmed the private-constructor repair restores the
existing closed runtime contract across common construction. The exact
production change adds only the RegionApi namespace exclusion to the common
Constructor guard; the causal negative is unchanged. The
[second library discovery](../../target/codex-managed-construction/verification/managed-library-discovery-2.json)
now reports **2,444 passes and 31 failures**, no ignored/filtered tests and no
warnings, in 270.41 seconds at unchanged `d909f137` (10,122 inputs and 16 tracked
deletions). Root matched receipt/log/inventory hashes and exact final results;
the same reviewer matched every input and all 31 final failure names, sections
and [first-owner records](../../target/codex-managed-construction/verification/managed-library-discovery-2-first-owners.json).
Six nested subprocess summaries are excluded from that outer count. The new
private-constructor negative, both transform cases and all 16 preceding
connected controls pass together. There are no new failing names against the
previous 73-failure scan. This is a fresh diagnostic baseline, not a full gate
or Step 1 acceptance.

The remaining 31 divide into one capture, three transform, sixteen Core
validation, two driver, five evidence-validation and four resolution cases.
Retain genuine internal capture/layout/row/authentication checks until their
product paths leave; retire Source allocation-selection scenarios only by their
explicit dispositions. Avoid building a general legacy successor fixture merely
to keep removed Source policy alive. Static audits retain the producer/consumer
and tariff questions; their prospective outcomes are not test passes.

Next the writer ports exactly four tests after independent pre-code review.
Arrow row matching retains `relay<F,A>`: R=2, K=4, S=1 and L=0, so
`2R+K+S+L=9`. Owner/scalar matching retains `first<A,B>`/`second<C>`: R=3, K=3,
S=2, L=0, so the same equation is `11`; linked collection pays exactly two
immediate abstraction-owner insertions beyond its same-graph direct baseline.
The parameterized-newtype fixture admits only its entry Source: reserved scan
`1`, with its genuine two-parameter conversion counter still `4P+1=9`.
Keep original Source text, canonical kinds/identities/row equality, continuous
meters, limits and exact/short/prefix/fresh/ownership checks. The complete manual
Pure ledger is a separate open test: derived Source `221`, registry `4` and
execution metadata `45` do not establish its remaining subtotals.

The fourth port reuses RootUnit for `value_usage_region_source_pin_rejects_changed_bytes`,
keeping its actual Sources/relations and obtaining an unchecked identity copy.
Preserve both canonical-byte and added-newline trials, replacement Source-ID
rewiring, Validator::new_modules and the direct reserved-source authenticator:
success versus Registry. Do not full-revalidate the deliberately replaced
Source IDs or attribute adjacent linear-usage/Scope judgments to this byte test.
No new fixture mode, production accounting or bounds change is included. The
same reviewer checks the exact four-test patch; the writer runs those focused
consumers without repeating the library discovery at this boundary.

The [four-test follow-up](../../target/codex-managed-construction/verification/managed-core-ledger-source-pin-four-1.json)
passes all four without warnings in 76.93 seconds at unchanged `7d89ea78`
(10,122 inputs, 16 tracked deletions). Root matched receipt/log pins and exact
results; the reviewer matched every input, the exact four-body patch and its
unchanged remainder. Matching `9`/`11`, the two owner insertions, newtype scan
`1`/parameter fee `9`, and both direct canonical-source byte trials now execute.
The last complete library baseline remains 2,444/31; these focused results repair
four named cases from that inventory and do not constitute a new full scan.
The complete manual Pure ledger, other internal producers and remaining exact
cross-stage cases still need their own checks. Step 1 is open, followed by typed
primitive/compiler-host integration, final legacy deletion and retaining
specification/verification acceptance under the ordered plan. No commit or
main movement is included.

The remaining complete-ledger test now has a pinned
[static derivation](../../target/codex-managed-construction/core-validation-complete-tariff-v2-20261114/verdict.md)
with seventeen expected phase fields totaling `704`, including the final identity
query after an admitted prefix of `703`. This is proposed test accounting,
not an executed total or accepted proof. The audit records exact consumer-body
equality across the reviewed disjoint file changes. Independent arithmetic
review remains with the same reviewer; only after that review and a recorded
implementation boundary may the writer update the complete-ledger test and
exercise its unchanged `983040` cap, exact/short/fresh, Arc and row controls.
No code for that test changed in this batch.

Independent review now confirms the complete static ledger's seventeen fields
sum to `704`: ordinary registry `4`, Source work `221`, method authority `35`,
node types `132`, type scopes `63`, usage `100` and execution metadata `45`
include every retained consumer. The final identity query costs `1` after prefix
`703`. The next authorized patch changes only the existing complete-ledger test:
admitted Source census `2`, no obsolete builtin-byte assertions, public-header
count `1`, independently lexed Source sum `221`, and both Function (`8` each)
and TypeAbstraction (`11` each) capture projections in metadata. Keep all
seventeen phase comparisons and assert their independently derived total `704`.
The seven-node donor, Source literals, helper and production charging code stay
unchanged, as do cap `983040`, exact/short precharges `982336`/`982337`, refusal
prefix, Arc/row equality and fresh retry. The writer owns this one-test patch,
the same reviewer checks exact bytes and the writer runs its focused consumer.
No implementation or passing outcome is inferred from static arithmetic alone.

The [focused complete-ledger run](../../target/codex-managed-construction/verification/managed-complete-ledger-one-1.json)
now passes its one test without warnings in 82.86 seconds at unchanged
`c03519a6` (10,122 inputs, 16 tracked deletions). Root matched the actual receipt,
log and selection; both writer and reviewer verified every input. The exact
patch and actual receipt passed independent review. All seventeen
phase comparisons, total `704`, exact/short/fresh and Arc/row controls execute.
This focused result does not update the last complete library baseline.

The [common-control two-test boundary](../../target/codex-managed-construction/common-control-two-boundary-20261114/verdict.md)
has passed independent planning review. Keep both Source fixtures, the shared
producer and budgets unchanged. Port Continue's Some/None checks to the actual
common Apply/TypeApplication/Constructor paths, retain both transforms and erase
the actual `Drive(owner)` for the missing-requirement negative. The wrong
constructor's full rejection belongs to its leaf; call the existing private
adapter checker separately for the exact Continue refusal. Keep the Some-as-None
full rejection and a direct malformed-None check, without claiming the earlier
graph rejection proves answer scope. The focused pure-descriptor row must equal
the nonempty singleton Drive with empty operand/arm rows. The unchanged neighbor
retains descriptor-latent-row and port negatives.

For the ordinary adapter test, select the actual Adapter anchor/catalogue row
and its direct TypeAbstraction/Apply/TypeApplication/implementation-Variable
chain with its same-occurrence prerequisite edge. Full clean validation already
authenticates schemes and catalogue ownership; do not duplicate that machinery.
Keep the real declared Other-row forgery and exact body EffectRow cause.
Explicitly retire only the ordinary stored-wrapper bypass and allocation-only
row erasure, which are now canonical and a no-op respectively. Rename the two
tests to describe their retained required-row checks. The distinct authentic
Adapter-coded internal RegionClosure witness stays open until separately
supplied or retired with its actual branch. The writer integrates only these
two test bodies after exact review; common success does not cover that internal
obligation or establish Step 1 acceptance.

The next internal capture-layout boundary reuses the authenticated raw Region
producer with one test-only two-Int-capture mode. It supplies the existing
seven-case closure-layout consumer; it does not restore ordinary Source Region
lowering. Keep the existing root, nested and single-capture modes unchanged.
The new mode has outer `left = 20` and `right = 22` bindings, a Function-coded
closure whose Add operands are those same Variable nodes, request extent `3`,
the identical allocation/closure context and the retained creation row. Sharing
the Variable nodes keeps both reachable when a capture is removed. Independent
review derives the actual certified order as right then left from the current
LIFO traversal; assert those identities rather than changing the traversal.
The binder corruption changes only a capture entry to the other operand, keeping
the code unchanged; order, missing/extra, type, extent and context corruptions
remain distinct. Select and authenticate the rebuilt closure instead of assuming
identity traversal preserves its index. The writer owns integration and focused
execution after exact review. No result is claimed for this proposed fixture.

Independent review also clears retirement of exactly
`region_parameter_live_target_survives_core_reconstruction` and
`stored_adapter_capture_owner_is_checked_independently`. The first observes
only an explicit selected RegionView parameter driving allocation inside an
inner Region; the second replaces a selected outer allocation view with the
inner access. Both depend entirely on the Source region/allocation-selection
policy removed by this authorized slice. Delete those two functions without a
replacement policy or an unrelated common positive. Keep all general capture,
evidence, q/support and explicit Scope controls. Internal RegionView target-flow
and selected-owner analysis still lack their distinct authentic witnesses;
those obligations remain named until supplied or removed with their actual
branches in Step 3. Removing these Source tests neither proves those internal
checks nor waives their later disposition. The writer owns the exact deletions
and the reviewer checks their boundaries with the connected test patch.

One additional transform test has an independently cleared narrow boundary:
`row_bearing_construction_and_identity_have_exact_independent_type_work` must
admit its common Pure graph against the complete fold/main Source registry.
Replace only the obsolete implicit-allocation Registry rejection with positive
independent validation, exact same complete registry Arc/global-row shape and
seven nodes; drop that result before the isolated-registry measurements. Keep
construction `29`, identity `61`, all short/exact/fresh and Arc-owner controls,
deep origin, 256 KiB worker, Source/helper and remaining body unchanged. This
does not change admission of actual effect-bearing types. The writer owns this
one-test patch and the same reviewer checks its exact bytes. The connected
focused set now has ten tests: the three changed Continue/adapter/capture tests,
this transform test, the single-capture row and stored-slot checks, one root
and one nested raw-producer consumer, and both unchanged Continue companions.
No full library repetition is needed for this bounded integration.

The [connected ten-test run](../../target/codex-managed-construction/verification/managed-pair-common-ten-1.json)
passes all ten without warnings in 81.33 seconds at unchanged `8681425f`
(10,122 inputs, 16 tracked deletions). Root matched actual receipt/log pins and
all ten result names; writer and reviewer read every input. Independent review
also reconstructed the exact combined patches. The new pair fixture passes
strict admission and all seven exact refusal owners. Continue's full/direct
checks, real Drive requirement and pure-descriptor row, and the adapter's real
Other-row cause execute successfully. Original single-capture creation-row and
slot `43`, root/nested completion, latent-row/port controls and transform work
`29`/`61` on the 256 KiB worker also pass. The two precisely retired Source
selection functions are removed; no product tariff, cap or validation rule
changed in this batch. The last complete library result remains 2,444/31;
focused repairs and explicit retirements do not supply a new complete count.

Step 1 remains open. The [linked-method transform derivation](../../target/codex-managed-construction/transform-anchor-tariff-20261114/verdict.md)
has now passed independent arithmetic/provenance review: the authenticated
33-node graph's type cells sum to `184`; reconstruction costs `542`, payload
carriers `20`, anchors `184`, constructor records `24`, finish `4`, sidecar `4`
and embedded producer remap `1`. The actual five candidate visits belong within
anchor work, so the direct total is `754 + 20 + 5 = 779` for both transforms.
The reviewed patch changes only that existing test: replace the obsolete
residual and historical scan subtractions with these current phases. Retain
the actual payload/candidate loops and assert census `33`/`20`/`5` and total
`779`. Keep Source/helper bytes, four anchors/single Edge, cap `327680`, exact
one-short/fresh validation, registry/catalogue identity and final weak-Arc
expiry controls. The writer implemented it and the same reviewer checked exact
bytes; the focused result below verifies actual `778` refusal and `779`
admission together with the two reviewed summary tests.
Other exact cross-stage ledgers and admitted internal Region witnesses remain
unresolved, followed by typed primitive/compiler-host integration, legacy
deletion and final specification/verification acceptance. No new full gate,
commit or main movement is included.

The [determined-summary two-test boundary](../../target/codex-managed-construction/determined-summary-two-triage-20261114/verdict.md)
is independently clear before code. Correct only the removed implicit builtin
and allocation-row premises: method-seed graph `4` to `2`, defining Sources
`3` to `1`, relationship graph `3` to `1`, and the original ordinary method
arrows to strict absent effect rows. Preserve complete ModuleId/SourceId pair
correspondence, all ordered binders/Kinds, determinant positions, substitution,
method schemes and Source/helper bytes. Keep both tests' original same-summary
Type/Constraint authentication measurements, positive work, exact refusal
reasons/prefixes and two fresh exact retries unchanged. No new measured constant,
budget or production rule is selected. The writer owns exactly these two test
bodies and the obsolete canonical-services comment; the same reviewer inspects
the patch before focused execution. Actual authentication execution is recorded
below.

The broader [evidence/resolver triage](../../target/codex-managed-construction/evidence-resolve-nine-triage-20261114/verdict.md)
is read-only preparation, not authority for more edits. It separates seven
remaining cases into ordinary census corrections, direct retention/probe fees,
deep-constructor lifecycle and continuous link/validation ledgers. Two link
equations still contain an actual charged HashMap capacity; parameter count or
a copied observed total cannot replace that term. The pure recursive scheduler
also lost its only implicit row-context stimulus. Its no-scope fast path cannot
prove nonempty recursive annotation-scope retention; an authentic explicit-row
donor or precise coverage disposition remains necessary. Preserve these gaps
for the next independently agreed patch, alongside the unchanged work limits,
continuous owners and refusal/no-publication controls. No numeric candidates
from that report are approved or executed by this record.

The [focused summary/transform run](../../target/codex-managed-construction/verification/managed-summary-transform-three-1.json)
passes all three without warnings in 77.08 seconds at unchanged `d244bf36`
(10,122 inputs, 16 tracked deletions). Root matched actual receipt/log pins,
fifteen source pins and the exact three final results; writer and reviewer
verified every input and all four component pins. Both identity and folding
refuse `778` and admit `779`, freshly validate and release their registry/catalogue
owners. Both summaries execute their original Type/Constraint authentication,
short/exact and two fresh retries with actual authored Source inventories and
pure method types.

Cross-checking the last complete 31-case failure inventory against the focused
receipts now accounts for twenty-three repaired cases and two explicit retirements.
Six still need disposition: five Core validation/capture/metadata cases and
the relational driver cross-stage ledger. This is an
inventory partition, not a new test run or current failure count. The last
complete library baseline remains 2,444/31. The selected ordinary
census/direct-route cases have the focused result below. Keep map-capacity
equations, the recursive annotation-scope positive and the
admitted internal witnesses explicit. Step 1 and the later typed-host,
legacy-deletion and retaining verification steps remain open. No commit,
merge, main movement or full-gate acceptance is included.

The next selected three-test boundary has independent planning clearance. For
`linked_registry_rows_have_exact_constraint_work`, correct only the authored
census: two groups, four distinct canonical Type variables, three schemes,
two parameter rows/four parameters and no nominal/constructor/effect services.
Keep the actual pair/second owners and original measured exact validation
ledgers; do not invent a new fixed total or one-short claim. For
`hidden_interface_import_route_uses_its_exact_constraint_budget`, direct
retention derives Constraint `18` and Type `7`; Constraint `17` refuses before
Type work/publication, and Type `6` refuses with Constraint `18` before shared
retention. Preserve original defining owner, middle route and import span.
For `implementation_selector_index_probes_use_exact_constraint_budgets`, the
one real dependency route plus unchanged probes `3`/`4`/`7` gives exact totals
`4`/`5`/`8`, with short cuts `3`/`4`/`7` and original semantic outcomes. Change
only those three test bodies/constants/comments. Source/helper/production,
work limits, refusal owners and other audit cases stay outside this scope.
The writer owns implementation and the same reviewer checks exact bytes.

The [focused census/direct-route run](../../target/codex-managed-construction/verification/managed-census-direct-route-three-1.json)
passes all three without warnings in 73.99 seconds at unchanged `e482f518`
(10,122 inputs, 16 tracked deletions). Root and the same reviewer independently
matched all input bytes, modes, links and deletions, the nine canonical pins,
two component pins and exact selected results. The registry test checks exactly
two ordered parameters for each authored owner before executing its unchanged
validation ledgers. Hidden retention executes Constraint `18`/Type `7`, both
short refusal paths and no publication. All three selector cases execute their
short resource refusals and exact semantic outcomes at `4`/`5`/`8`. This closes
these three inventory cases; it is not Step 1 or full-gate acceptance. The next
evidence boundary needs independent agreement on actual map capacity and an
explicit recursive row-context positive before code. The internal String and
integer fixture work remains read-only preparation.

The remaining four evidence cases now have independent planning clearance.
Keep the deep constructor's original Sources, depth `16384`, single payload
mutation, complete layer walk, zero-Type physical comparison, checker bounds
and 256 KiB teardown worker. Replace only the implicit imported-effect demand
with an empty inventory and checked count `2`. Direct link work is
`7 + 9 + 0 + 2 + 3 = 21`; limit `20` refuses the atomic final lookup at used
`18`. Report any newly reached failure before changing another expectation.

For both link ledgers, add one test-only crate-private getter for the defining
registry's actual type-variable map capacity. Read and sum capacities on every
fresh checked module vector before moving that same vector into linking; do
not assume capacity `3` or reuse a measured meter total. Continuous link work
is `13 + C`, then validation adds `22` on the same owner for `35 + C`.
Independent linking costs Constraint `14 + C2`, with registry prefix `12 + C2`,
and Type `14`: atomic storage `6`, owner `5`, signature `3`. Preserve actual
identities, ordered binders/Kinds and inventories, exact reasons, independent
short cuts and fresh retries. Constraint one-short spends `12 + C2`; Type
limits `5` and `13` refuse at the registry prefix with used `0` and `13`.
No production API, tariff or budget changes.

Retain the scheduler's original pure Source verbatim: both header settings
cost Constraint `8`/Type `0` with no scopes. Add a second authentic Source
stimulus declaring local `Probe` with `probe : Unit -> Unit` and explicit closed `Probe` rows on both
recursive annotations. Its unscoped path remains `8`/`0`; scoped headers cost
`18`/`10` and retain exactly two original annotation pointers with ordered
heads, parents and exact closed singleton effect identity. Limit `17` refuses
the final head resize with three pending expressions, two scopes and three
heads; pure/unscoped limit `7` refuses atomically after scan work `4`.
Keep two fresh exact attempts. Scope is the existing four test consumers,
deep helper, one test-only capacity getter and this explicit Source stimulus.
The writer owns code and the same reviewer checks it before one focused run.
These equations and planning agreement do not establish execution outcomes.

The [focused evidence-four run](../../target/codex-managed-construction/verification/managed-evidence-four-1.json)
passes all four without warnings in 74.05 seconds at unchanged `194a8702`
(10,122 inputs, 16 tracked deletions). Root and the same reviewer independently
recomputed every input byte, mode, link and deletion, all six canonical pins,
three components and exact selected results. Deep constructor checking,
physical import comparison, link `21`, short refusal at `18` and small-stack
teardown execute. Both actual-capacity ledgers execute their continuous and
independent early/late refusal boundaries. The scheduler executes pure `8`/`0`
and closed-Probe `18`/`10` cases, ordered original annotation scopes, distinct
partial/atomic refusals and fresh exact retries. No new owner was exposed.
All four evidence inventory cases now have focused passes. Ten historical cases
remain unresolved, while the complete library baseline stays 2,444/31.
Step 1 and later acceptance remain open; the next code owner is the writer for
the reviewed two-buffer fixture boundary below.

The [two-buffer producer boundary](../../target/codex-managed-construction/buffer-two-producer-boundary-20261114/verdict.md)
also has independent planning clearance, queued after the four evidence tests.
Extend only the existing raw factory with `StringBuffer` and
`IntegerArithmeticBuffer`. New modes alone obtain the two original checked
Source seeds; retain every actual Source/relation, original entry identity,
origins and ordered operands. Rebuild children in the new arena. Preserve all
four existing modes' graphs, order, Sources and lazy branches. String mode
completes Region support first, then composes those completed four nominal/four
constructor records with the real checked Bytes two nominal/four constructor
records and actual parameter rows. Preserve full payload/support/origin fields,
flattened order and Storage's `R`; attach DefaultAlloc once. Do not rerun support
completion over appended Bytes with empty provenance or introduce a merge API.
Each complete donor must pass strict independent validation before mutation;
report any new baseline owner without changing a guard.

Keep the String test's six actual buffer mutations and exact outcomes: row,
context, UTF-8 and layout reject as NodeType; wrong String intrinsic module and
swapped Bytes constructor ordinals reject as Registry, all at the buffer.
Rename the integer test to
`integer_common_producers_and_internal_buffer_rows_are_checked_independently`.
Its first three common-node grafts become positive independent admissions,
preserving the original `20 + 22`, ordered operands, Pure large-literal checks
and raw/saved/Bind reachability. Its fourth case uses the separately admitted
internal arithmetic buffer and erases its genuine creation row, requiring
NodeType at that buffer. No ordinary allocation row returns.

The writer owns only the enum, exclusive factory branches and two test bodies;
the same reviewer checks the patch before execution. The focused run selects
these two plus thirteen actual existing raw-mode consumers: the nine evaluator
Region controls in the earlier raw receipt, `common_constructor_rejects_the_private_region_view`,
`raw_region_closure_requires_its_nonempty_creation_row`,
`region_closure_capture_layout_is_checked_independently` and
`value_usage_region_source_pin_rejects_changed_bytes`. This covers every old
mode without unrelated ordinary-constructor tests. No Source compatibility,
production API, rule, tariff, cap or broader gate is included. The new donor
composition and all fifteen results remain unexecuted.

The [wide-driver tariff](../../target/codex-managed-construction/driver-two-stage-tariff-20261114/verdict.md)
has independent arithmetic and provenance clearance for one existing test body.
Keep `WIDTH = 3990`, reference `327680`, both Sources, the shared generator and
the neighboring 4500-interface control unchanged. Read actual defining-map
capacity `C` from the exact checked vector consumed by linking. The six current
cumulative boundaries are `0`, `40W + 1`, `49W + 2`, `60W + 18`,
`62W + 35 + C` and `66W + 47 + C`. Direct stage debits are `0`, `40W + 1`,
`9W + 1`, `11W + 16`, `2W + 17 + C` and `4W + 12`. Preserve imported interface
counts, empty monomorphic authority discovery, the full stage flow and link
comparison below the same reference. Precisely retire the obsolete requirement
that validation cross that reference; assert the derived final total is below
it. This test owns no short/fresh or evaluation controls; the separate unchanged
4500-interface test retains those actual obligations.

The writer may add only this wide test's accounting/comments/final premise to
the pending buffer-two delivery. The same reviewer checks both components and
their combined pins before one focused sixteen-test run: fifteen buffer/raw
controls plus this wide ledger. No cap, fixture width, helper, neighboring test,
production tariff or relational constant changes. The relational ledger still
needs its actual retained capture/nominal-route and publication census; its
observed vector is not an approved tariff. Both new components remain
unexecuted at this planning record.

The [combined buffer/wide run](../../target/codex-managed-construction/verification/managed-buffer-wide-sixteen-1.json)
passes all sixteen without warnings in 82.15 seconds at unchanged `7214757d`
(10,122 inputs, 16 tracked deletions). Root and the same reviewer independently
recomputed the complete path set, bytes, modes, links and deletions, all
twenty-three canonical pins, nested component artifacts and exact results.
Both new buffer donors pass strict independent validation before mutation.
All six String cases reject at their actual buffer with the required four
NodeType/two Registry reasons. All three ordinary integer grafts admit, while
the genuine internal arithmetic creation-row erasure rejects at its buffer.
All thirteen old raw-mode controls pass, including actual completion, refusal,
disposal, supplied capture slots, private constructor ingress and Source pins.
The wide driver's six actual-capacity stages and both unchanged-reference
comparisons pass. No new owner was exposed.

The historical 31-case inventory now partitions into twenty-two focused repairs,
two explicit retirements and seven unresolved cases: exact Region-context query,
opaque Region metadata remapping, cleanup bridge/replay, private nominal
constructors, the two recursive-payload cases and the relational driver ledger.
The renamed integer test is mapped to its original inventory case; thirteen
regression passes are not additional inventory repairs. This is not a new full
run: the complete baseline remains 2,444/31. Internal Adapter/RegionView/Tuple
witness gaps already named above remain open until supplied or their actual
consumers are deleted. Step 1 and subsequent integration/typed-host/removal/
specification verification remain open. No commit, merge or main movement.

Independent review rejected the nominal migration proposed in the
[Core query/Knot audit](../../target/codex-managed-construction/core-three-query-knot-boundary-20261114/verdict.md).
An injected Bind callee fails `callable_initializer` immediately, including for
a harmless Bind. The original forgery passes callable/RegionTuple recognition
and reaches `guarded_constructor_function`'s `parameter_references` check of
the formal payload in storage. Equal `RecursiveDataRoot` reasons do not make
those verification consumers equivalent. No nominal patch or inventory repair
is authorized from that proposal. Its authentic internal wrapper/storage witness
remains required until supplied or the actual branch is deleted. The two
internal Tuple context/storage controls likewise cannot be replaced by the
separate common forcing negative. The query donor seam is independently under
review against the now-passing arithmetic buffer; no Core-three code is included
in the completed sixteen-test result.

The same reviewer clears only the query test for immediate implementation.
Reuse the actual admitted `IntegerArithmeticBuffer`, its Sources/relations and
paired root. In an identity copy, tie the unique Add buffer's context Variable
to that root's RegionView access binder and its actual distinct, reachable Unit
preceding node. Replace only the context node's kind with canonical DefaultAlloc
operation `1` Request on that Unit and its empty row with the actual singleton.
Preserve ID, type, origin, all nodes, buffer operands/row and root metadata.
Require fresh full independent validation of the changed graph before taking
its Request as the positive `region_view_query` input. This is an internal Core
donor, not ordinary Source lowering or selected-target authority. Unexpected
admission failure returns to its actual owner without changing a guard.

Keep the four existing local predicate negatives: wrong result, allocate
operation `0`, extra effect argument and unauthenticated effect/module. They
remain malformed descriptor checks, not four whole-program refusal claims.
Scope is only `retained_region_context_fact_requires_the_exact_query`; the raw
factory, shared retained-context helper, Sources, production logic and other
tests remain exact. The writer seals this one-body patch, the same reviewer
checks it, and one exact focused test follows. Both nominal and full Tuple
inventory cases remain unresolved; the common forcing component cannot retire
its two internal administrative-child trials.

The [first query run](../../target/codex-managed-construction/verification/managed-region-query-one-1.json)
stopped at compilation with E0599 after 47.43 seconds: the test called `root()`
on `UnvalidatedCoreProgram`, whose existing API is the crate-visible `root`
field. No test or fresh query admission executed. Inputs remained unchanged
at `a9900b24` (10,122 inputs, 16 deletions). Root matched the failed receipt,
log, complete manifest and candidate pins. Repair only this field access,
reseal the one-body candidate and obtain the same reviewer's readback before
one focused retry. The failure supplies no semantic admission/refusal evidence
and changes no production API or guard.

The [query retry](../../target/codex-managed-construction/verification/managed-region-query-one-2.json)
passes the exact test without warnings in 80.28 seconds at unchanged `527f0a67`
(10,122 inputs, 16 tracked deletions). Root and the same reviewer independently
matched the complete input path set, bytes, modes, links and deletions, ten
canonical pins, four components and exact result. The grafted context Request
passes fresh full independent validation before the same-ID/type/origin
positive and all four unchanged local predicate negatives. The first run
remains compile-only evidence; the sole field-access correction supplies no
new authority. The historical inventory is now twenty-three focused repairs,
two explicit retirements and six unresolved cases: opaque metadata remapping,
cleanup bridge/replay, nominal unfinished-payload wrapper, private nominal
constructors, recursive Tuple payload and the relational driver ledger.
The full library baseline remains 2,444/31. Nominal/Tuple witness gaps and all
later integration/acceptance obligations remain open. Cargo is idle; no other
product patch, commit or merge is included.

The [authentic recursive Knot donor study](../../target/codex-managed-construction/recursive-knot-raw-producer-boundary-20261114/verdict.md)
was superseded by the 2026-11-14 delete-first instruction. Its unexecuted
fixture plan and the historical six-case repair target are cancelled; delete
the retiring consumers and dedicated tests instead. The following records its
earlier planning boundary, not an active implementation prerequisite. The study
is read-only planning, not code authority. It proposes one paired-Region graph
with a common Function/query/constructor-RegionTuple wrapper and a separate
nonconstructor RegionTuple holding the actual recursive member. Both requests
have two fields: payload plus constructor tag, or two tuple fields. The nominal
negative must demonstrate that every earlier recognition step still succeeds
and only the original formal-to-storage dependency changes. The two direct
Tuple trials must preserve their actual context/storage reachability checks.
Potential transform reuse remains a separate consumer, not automatic coverage.

Source transport/local-binder extraction, the proposed outer transport binding's
scope/capture reconstruction, completed recursive metadata composition and
strict whole-graph admission remain open prerequisites. Do not silently replace
source identities, accept an earlier refusal or broaden the factory into a
legacy corpus. The same reviewer must challenge this producer boundary before
the writer receives a new mode/test assignment. Relational stage accounting
also still needs actual capture/nominal-route and publication inputs; its
observed vector remains unapproved. Six inventory cases and the separate named
internal witness gaps remain open.

The earlier external certificate-access compile failure is repaired without a
new API. Returned-closure assertions use their actual runtime Core owner with
root/node/provenance ties. The integer-result call trace uses a structural
free-binder witness, not a claim of public certificate access. All original
runtime, capture, span, nominal and ordering checks remain. These focused and
targeted results do not update the earlier workspace totals or establish slice
acceptance; remaining library and integration failure dispositions stay open.

The next owners remain the product writer and the same independent reviewer.
They repair actual production failures first, apply reviewed tests-only
migrations against exact pins, then rerun affected connected checks. Root owns
documentation and acceptance; scratch helpers cannot edit canonical product
files or run Cargo. The summary/linker checkpoint and final removal retain their
separately scheduled full gates. Managed-construction acceptance remains open.

Independent review also confirmed that internal Region validators, image records
and evaluator paths still admit their checked representations. Their payloads
and builders are crate-private, and canonical module/namespace checks remain;
this is not a registry-donor bypass. This slice requires removal of ordinary Source
allocation selection and switching every ordinary producer. It does not promise
that all old internal Region programs/images are already unrepresentable.
Those records remain explicit later-removal work. Specification drafts now state
that boundary, rather than implying stronger ingress rejection without code or
tests. No additional compatibility profile or Source provider is selected.

The Network static and runtime migrations, Scope-runtime controls, retained
fixtures and reviewed documentation are applied to the local candidate. The
workspace diagnostic preserves their actual results above; it does not convert
component review into whole-slice acceptance. The native storage suite's twelve
retained managed cases have the passing consumer evidence above. The remaining
evaluator tests still need named dispositions. In particular, split helper
checks do not replace terminal Intrinsic-consumer refusal, and observation-owner
teardown does not replace internal root entry/pair/extent authentication.
Preserve and port those obligations rather than treating removed Source fixture
setup as removal of their guarantees.

### Foundation acceptance and removal planning, 2026-11-13

After the retained foreign Scope repair at `a25d8653`, the user authorized the
foundation acceptance/legacy-removal checkpoint. Root owns the
[proposed semantic delta](../proposals/CP-0032-row-indexed-handler-contexts.md#foundation-acceptance-and-wholesale-removal-checkpoint)
and [connected plan](#archived-execution-plans).
This is a planning delivery; it does not remove product forms or accept the
whole foundation. Current specification and the previous bounded acceptance
receipts retain their scope.

The plan maps the retained F01–F23 obligations to typing producers, published
witnesses, actual consumers and positive/refusal evidence. Concrete L/A/U
capture, lexical Scope/support/Names, early close, fixed-U capture, sequential
entry/replay and actual settlement are demonstrated within their recorded
restrictions. Full calculus substitution, preservation/progress, inference
soundness and compiler/native correspondence remain proof obligations; broader
q/chi polymorphism and abnormal/concurrent control remain extensions.

The proposed removal contract gives three shared consumers explicit treatment:

- Ordinary value construction becomes implementation-managed storage, preserving
  actual field dependencies and backing through supported result observation.
  This replaces the Ash-visible DefaultAlloc/selected-region requirement without
  a successor resource builtin.
- General foreign invocation retains exact symbol/binding/Scope/phase and ABI
  authentication, without a captured caller remainder or Source handler override.
- Compiler Syntax operations retain an authenticated host-only path and existing
  macro functionality. Actual phase separation is implementation work; a
  module-name whitelist is insufficient. Broader macro DX remains TASK-0066.

Source effects/implicit control, hook/register, all builtin resource families,
cleanup and Store are explicit retirement targets. Their old behavior is not
claimed equivalent to ordinary functions. Legacy scheduling/network API consumers
are removed or deliberately rewritten; independent network data/codec and
unrelated macros survive. The live consumer audit and ordered work are in the
plan, including transformed/source-removed native acceptance and removed-feature
refusals through Core/images.

Independent audit found no live untrusted consumer relying solely on the
incomplete private summary-header correspondence helper. Repair remains due at
the combined summary/linker checkpoint, earlier if a new consumer relies on
that fact. There is no demonstrated Source/Core/image/runtime bypass.

Delivered: proposal-level removal dispositions, foundation witness/evidence map,
producer/consumer chain and named owners. Remaining: concrete lowering/host
implementation agreements and complete-chain sizing, implementation, library/spec
changes, focused connected checks, independent review and fresh checkpoints.
The last full gate remains `5d27791c`; `a25d8653` has focused verification only.
Root owns planning/integration acceptance, the product writer owns subsequent
code/builds, and the same reviewer owns independent review. All broad acceptance
criteria below remain open.

Planning review is clear. It resolved the temporary-construction-policy ambiguity
and made initial complete-chain sizing a prerequisite to implementation dispatch.
Markdown lint, local links/anchors, fence balance and authority review pass;
`git diff --check` passes. The
[planning receipt](../../target/codex-foundation-removal-plan/verification/planning-acceptance.json)
pins the reviewed documents. No product or Lean build ran for this checkpoint.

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
[plan](#archived-execution-plans) records the connected delivery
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
[plan](#archived-execution-plans) records shared interfaces, checkpoints,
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
2026-11-12. The [initial execution plan](#archived-execution-plans) records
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

- [x] Joint foundation contracts and semantic delta are accepted; the reviewed
  boundary map, complete-chain estimate, owners and checkpoints are recorded.
  [Bounded scope acceptance](#bounded-scope-acceptance-2026-11-21).
- [x] Explicit interface/function cases execute through one production path
  without new effect/resource sugar, with ordinary diagnostics and provenance.
- [x] Callable parameters, results and storage have actual ordinary types;
  mismatched answer, row, scope and evidence cases reject without conversion
  fallback, hidden polymorphism or reopening opaque bodies.
- [x] Lexical services, invocation requirements, retained installations and
  backing validity remain distinct through closures, data and imports.
- [x] Real many-allocation backing, restricted access, valid dependencies and
  negative escape cases establish the agreed resource contracts.
- [x] Memory and non-memory completion cases cover normal return, resume,
  admitted abandonment, suffix work, ordering and unfinished cleanup, with
  retained restrictions and usage gaps stated accurately.
- [x] Reuse and retirement are traced to actual consumers; crossed cleanup,
  Store and allocation obligations have explicit verified dispositions.
- [x] Imports, supported transforms, independent Core validation, required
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
