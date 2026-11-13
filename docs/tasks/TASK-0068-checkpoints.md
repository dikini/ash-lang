# TASK-0068: connected progress checkpoints

- Status: local reporting plan; snapshot on 2026-11-09.
- Owner: [TASK-0068](TASK-0068-top-level-declaration-macros.md).
- Original work: [delivery plan](../design/macros/slice2-delivery-plan.md),
  [work structure](../design/macros/slice2-work-structure.md) and
  [GitHub parent issue #206](https://github.com/dikini/ash-lang/issues/206).
- Governing transition: accepted [CP-0034](../proposals/CP-0034-top-level-declaration-macros.md).
  Current language truth remains in the [specification](../../spec/syntax-expansion.md).

This task-owned execution plan provides smaller progress marks across coupled
issues. It does not change language semantics, issue criteria, the dependency
graph, authorization, or the required acceptance gates. Remove it when
TASK-0068 finishes.

## How to use the checkpoints

Each checkpoint names a bounded result with a check. A focused producer result
can be retained while its issue remains open for a connected consumer. A
checkpoint is not a new GitHub issue and is not permission to close part of an
issue. The original issue's positive and negative cases, prerequisites, review
and acceptance still apply.

- **Retained** means the named narrow result has recorded reviewed evidence
  on the retaining branch. It does not imply that the whole issue is complete.
- **Candidate** means local work exists, but this checkpoint's exact reviewed
  result has not yet been verified and retained. It is not completed credit.
- **Open** means the result has not been established by this snapshot; useful
  partial work may exist. It does not imply that a person is actively working.

When a checkpoint changes state, record its ID, evidence, candidate and
retained commits, remaining joins, blocker and next owner. Use the existing
task and issue records when delivery resumes. A focused test cannot stand in
for a stated public-driver check. Preserve retained historical results even
if later changes refactor them; record corrective work separately.

The original 45 delivery units have **142 predicted difficulty points**. The
table partitions each original estimate exactly once into reporting checkpoints
of 1–3 points. Splits are provisional allocations to real producer, consumer
or verification boundaries, not measurements of time or remaining effort.
The earlier C1–C4 planning work accounts for a separate eight predicted points.
Do not add a checkpoint's points again when the parent issue closes.

Original issue dependencies remain in force. Where the delivery plan permits
it, a reviewed producer handoff can support a consumer while the producer's
full connected acceptance remains open. This does not remove any native
blocking link. One integration owner owns each production path; parallel work
needs agreed interfaces and disjoint file ownership. Retention, independent
QA and review, the required full gates, and acceptance readback remain separate.

## Connected milestone order

The table is grouped by issue for traceability, not a command to finish issues
one by one. Work through these connected paths:

1. **First declaration path:** D2–D8 and H1–H3, including the protected
   resource and diagnostic obligations below. D8b is the first connected D8
   checkpoint; it requires the original public-driver cases and fresh gate.
2. **Declaration capture, host and context:** D5, G1, H5 and S2–S5.
   Focused work can proceed alongside the first path with disjoint ownership.
   D3b's full I19 case needs D5/G1; D6b's procedural-output refusal needs S3/S4.
3. **Early quote and escape:** E1, E2a, S4 and D8 establish E4; E4b is the
   early quote/escape checkpoint. E2b's quote round trip uses E4 and does not
   make the E2 producer handoff wait for its later consumer.
4. **Complete macro path:** derives R1–R6, generators G1–G7, publication
   H4/H6, escape capture E3/E5 and their joins establish V1–V3.
5. **Delivery:** update documentation at V4, independently perform V5/V6,
   then V7 and V8. Main integration remains a separate gate.

The original [delivery plan](../design/macros/slice2-delivery-plan.md) and
each linked issue own the full cases and dependencies. The refreshed local
plan inspected for this snapshot was at
[/tmp/ash-task0068-delivery/docs/design/macros/slice2-delivery-plan.md](/tmp/ash-task0068-delivery/docs/design/macros/slice2-delivery-plan.md),
based on local planning commit 99e41979. That temporary checkout may move.

## Snapshot

At 2026-11-09 13:25 Sofia time, the retaining branch was
codex/task-0068-integration at 476b5ca9. Its 13 merged PRs establish D1/S1
and bounded parts of several other issues; they do not close those other
issues. D1 and S1 are the only closed child issues. The original Main
checkout's task status is older than this delivery snapshot.

The type-resource candidate at local commit 5d665407 and the local H5 and S3
candidates are not retaining-branch deliveries. Their precise pins, checks
and the unfiled nominal-signature failure must be rechecked before use.

## Original delivery checkpoints

Each row corresponds to one original issue. When the checkpoint column has
two entries, the first result and state are for a and the second are for b.
Their allocations sum to the issue's original prediction. Full case details
and hard boundaries remain in the linked issue and governing plan.

### Declaration and first driver path

| Issue | Checkpoint and points | State at snapshot | Exit evidence |
| --- | --- | --- | --- |
| [D1 #214](https://github.com/dikini/ash-lang/issues/214) | D1a 1; D1b 2 | retained; retained | a: declaration headers and expression compatibility; b: reserved word, malformed headers and uppercase captures. [PR #259](https://github.com/dikini/ash-lang/pull/259), [PR #266](https://github.com/dikini/ash-lang/pull/266). |
| [D2 #216](https://github.com/dikini/ash-lang/issues/216) | D2a 1; D2b 2 | retained; open | a: actual selection boundary preserves category, alias and owner/import span, with focused collision controls; [PR #261](https://github.com/dikini/ash-lang/pull/261). b: I21 rename and collision/own-definition cases reach their intended results through the public driver. |
| [D3 #218](https://github.com/dikini/ash-lang/issues/218) | D3a 1; D3b 2 | retained; open | a: ordered identifier/expression captures and selection handoff with contexts and frames; [PR #266](https://github.com/dikini/ash-lang/pull/266). b: connected I01/I07/I19 capture cases and I15 missing-input origins; full I19 needs D4/D5/G1 and presentation needs #265. |
| [D4 #222](https://github.com/dikini/ash-lang/issues/222) | D4a 1; D4b 2 | retained; open | a: ordinary type/pattern parser and protected capture handoff; [PR #267](https://github.com/dikini/ash-lang/pull/267). b: I07/I19 type and binder/body boundaries and invalid-category refusals through the connected path after the resource gate. |
| [D5 #223](https://github.com/dikini/ash-lang/issues/223) | D5 3 | open | Match one complete braced declaration, including I19 multiline signature/equation; reject incomplete or multiple declarations. |
| [D6 #219](https://github.com/dikini/ash-lang/issues/219) | D6a 1; D6b 2 | retained; open | a: fixed malformed/forbidden templates reject and unused unresolved free name is admitted; [PR #264](https://github.com/dikini/ash-lang/pull/264). b: connected output, truthful unbound-splice diagnosis #263, and procedural-output import refusal after S3/S4. |
| [D7 #217](https://github.com/dikini/ash-lang/issues/217) | D7a 2; D7b 2 | retained; open | a: structured handwritten I01/I07 controls and incomplete/recovery/forbidden/trailing refusals; [PR #262](https://github.com/dikini/ash-lang/pull/262). b: actual D6/D4 macro output reaches the declaration consumer with contexts and origins. |
| [D8 #232](https://github.com/dikini/ash-lang/issues/232) | D8a 1; D8b 2 | candidate; open | a: unchanged I07 reaches the public driver with a protected type and returns 42; not complete until checked and retained. b: I01/I07, ordinary generated-error cause/origins, integrated H2/H3 and the fresh D8 full-workspace checkpoint, including resource and diagnostic obligations. |

### Contexts and publication

| Issue | Checkpoint and points | State at snapshot | Exit evidence |
| --- | --- | --- | --- |
| [H1 #220](https://github.com/dikini/ash-lang/issues/220) | H1a 1; H1b 2 | retained; open | a: identifier-only I20 forward/nested and I21 rename/both run through collection with owner continuity and atomic refusal; [PR #271](https://github.com/dikini/ash-lang/pull/271). b: complete original H1 handoff/refusal, protected captures and I20 recursion with H2. |
| [H2 #224](https://github.com/dikini/ash-lang/issues/224) | H2a 1; H2b 2 | retained; open | a: focused I12 caller/introduced term contexts and same-spelling controls; [PR #273](https://github.com/dikini/ash-lang/pull/273). b: full I12 and recursion joins, with duplicate sources and macro origins after #272. |
| [H3 #229](https://github.com/dikini/ash-lang/issues/229) | H3a 1; H3b 2 | retained; open | a: identifier-only I12 private types, nominal identity and duplicate-span controls; [PR #275](https://github.com/dikini/ash-lang/pull/275). b: I19 pattern and interface contexts, full I12, and duplicate type/constructor origins after #274 and the protected resource gate. |
| [H4 #233](https://github.com/dikini/ash-lang/issues/233) | H4a 2; H4b 2 | open; open | a: preserve macro-written public term/type/constructor spelling and contexts; b: I12 invoking/importing modules and ordinary collision checks after H2/H3. |
| [H5 #225](https://github.com/dikini/ash-lang/issues/225) | H5a 1; H5b 2 | candidate; open | a: retain focused I13 owner/private-helper and renamed-facade positive/negative evidence; local ec50c41e is not retained. b: full I13 and opacity/public-driver cases after D8, including the no-caller-import nominal case. |
| [H6 #237](https://github.com/dikini/ash-lang/issues/237) | H6 2 | open | Hand generated declarations and implementations to ordinary publication; verify I03/I04/I12 importer visibility and duplicate-implementation refusal after H4. |

### Syntax service and checked host

| Issue | Checkpoint and points | State at snapshot | Exit evidence |
| --- | --- | --- | --- |
| [S1 #215](https://github.com/dikini/ash-lang/issues/215) | S1a 2; S1b 2 | retained; retained | a: closed sums and capture shapes retain old cases and metadata; b: I18/I22 exhaustive-match and token-kind controls. [PR #260](https://github.com/dikini/ash-lang/pull/260). E2/E4 own the later quote round trip. |
| [S2 #230](https://github.com/dikini/ash-lang/issues/230) | S2 3 | open | Expose protected type, pattern and declaration fragments to checked Ash; verify I11/I19 categories, contexts, origins, wrong-category and bounded-depth refusals after S1/D4/D5. |
| [S3 #221](https://github.com/dikini/ash-lang/issues/221) | S3a 2; S3b 2 | candidate; candidate | a: valid structured declaration survives root teardown and a foreign handle rejects with a valid control. b: nested/sibling transfer, parse-service and final-transfer overflow, depth and no partial publication; local 42929e9c awaits retention. Exact I16 mutation remains at V3. |
| [S4 #234](https://github.com/dikini/ash-lang/issues/234) | S4 3 | open | Connect checked procedural declaration output to staging; supplemental I16 positive returns 42 and authored rejection publishes nothing after S2/S3/H1. |
| [S5 #238](https://github.com/dikini/ash-lang/issues/238) | S5 3 | open | Run I18 expression-macro migration through the production path, including new cases and valid fallback, after S2/S4. |

### Quotation and executable escapes

| Issue | Checkpoint and points | State at snapshot | Exit evidence |
| --- | --- | --- | --- |
| [E1 #226](https://github.com/dikini/ash-lang/issues/226) | E1a 2; E1b 2 | open; open | a: parse quotes, escaped blocks and nesting without executing them. b: definition admission and I17 malformed-helper/I22 unbound-outer refusals, preserving existing splice/repetition meanings. |
| [E2 #239](https://github.com/dikini/ash-lang/issues/239) | E2a 2; E2b 2 | open; open | a: checked-Ash fragment construction, I17 helpers for states 0–5 and wrong-hole ordinary checking. b: after E4, I22 freshness and quote round trip preserve structure, contexts and origins; full I17 callers remain later. |
| [E4 #242](https://github.com/dikini/ash-lang/issues/242) | E4a 2; E4b 2 | open; open | a: connect ordinary escaped code through the checked host and syntax admission after E1/E2a/S4/D8. b: I22 early nested public driver returns 44; verify specified refusals, atomic failure and the fresh E4 checkpoint. |
| [E3 #246](https://github.com/dikini/ash-lang/issues/246) | E3 3 | open | Supply lexical capture values to escaped code; I22 early categories returns 246 and scope/illicit-helper negatives reject after E4/S2/H2/H3/H5/G1. |
| [E5 #251](https://github.com/dikini/ash-lang/issues/251) | E5 3 | open | Connect escape reads to repetition drivers and cached generator values; verify I22 44/46420 results, mismatch and zero-iteration behavior after E3/G2/G6. |

### Derives

| Issue | Checkpoint and points | State at snapshot | Exit evidence |
| --- | --- | --- | --- |
| [R1 #227](https://github.com/dikini/ash-lang/issues/227) | R1 2 | open | Parse derive definitions and type/newtype clauses; check I09 list/rename and I14/I15 definition admission after D1/D6. |
| [R2 #235](https://github.com/dikini/ash-lang/issues/235) | R2 3 | open | Supply original subject and optional name capture; preserve I09/I10 subject, caller context and origin and reject wrong categories after R1/S2. |
| [R3 #240](https://github.com/dikini/ash-lang/issues/240) | R3 3 | open | Traverse the complete derive list in source order and retain the original subject once after R2/H1/D7; later failure cases stay with R5/R6. |
| [R4 #243](https://github.com/dikini/ash-lang/issues/243) | R4 3 | open | Execute declarative type/newtype and renamed derives; ordinary checking rejects duplicate implementations after R3/H2/H5. |
| [R5 #244](https://github.com/dikini/ash-lang/issues/244) | R5 3 | open | Execute procedural one-, two- and three-constructor examples and preserve payload-rejection origin after R3/S4/H5. |
| [R6 #247](https://github.com/dikini/ash-lang/issues/247) | R6 3 | open | Verify multiple and generated-subject derive order, single subject retention, bounded nesting and specified failure/origin cases after R4/R5/H5/H3. |

### Repetition and generators

| Issue | Checkpoint and points | State at snapshot | Exit evidence |
| --- | --- | --- | --- |
| [G1 #228](https://github.com/dikini/ash-lang/issues/228) | G1a 2; G1b 2 | open; open | a: parse/match nested repetitions with zero, one and multiple captures in order. b: empty-plus, trailing-separator and ambiguous-definition negatives; connected count belongs to G2. |
| [G2 #231](https://github.com/dikini/ash-lang/issues/231) | G2 3 | open | Expand ordered equal-length drivers; reject mismatch/missing driver and run counts = 42 once G1/D6/D8 are connected. |
| [G3 #236](https://github.com/dikini/ash-lang/issues/236) | G3 3 | open | Parse generator clauses, bind unique names and preserve seed/step contexts for ordinary checking after G2/S1; checked execution remains G7. |
| [G7 #245](https://github.com/dikini/ash-lang/issues/245) | G7 3 | open | Connect state-only calls to both C3-selected fragment builders for states 0–5; test ordinary invalid steps, category/error origins and bounded divergence after G3/S4/E2. |
| [G4 #248](https://github.com/dikini/ash-lang/issues/248) | G4 3 | open | Initialize two generators with independent seeds; verify zero iterations do not create per-iteration instances after G7. |
| [G5 #249](https://github.com/dikini/ash-lang/issues/249) | G5 3 | open | Thread next state and cache one value per iteration; both fixed I17 callers produce 100, 1, 2 and return 310 after G4. |
| [G6 #250](https://github.com/dikini/ash-lang/issues/250) | G6a 2; G6b 2 | open; open | a: retain outer cached values and reset nested generator lifetime. b: fixed global/reset/mixed-depth graphs return 3210, 1010 and 546210 after G5. |

### Connected verification and delivery

| Issue | Checkpoint and points | State at snapshot | Exit evidence |
| --- | --- | --- | --- |
| [V1 #241](https://github.com/dikini/ash-lang/issues/241) | V1 3 | open | Exercise original I01–I08 and handwritten controls through the driver, including malformed, duplicate and opacity failures after D8/D4/D5/H3. |
| [V2 #252](https://github.com/dikini/ash-lang/issues/252) | V2a 2; V2b 2 | open; open | a: I14/I15 human/JSON causes, macro frames, recursion and atomic failure. b: I22 quote/escape origins and bounded failures after the required derive/generator/escape joins. |
| [V3 #253](https://github.com/dikini/ash-lang/issues/253) | V3a 2; V3b 2 | open; open | a: full real library/caller/importer I16–I22 graphs and exact I16 controls through the public driver. b: interpreter, supported build/image consumers and existing host limits, transfer and teardown on that integrated candidate. |
| [V4 #254](https://github.com/dikini/ash-lang/issues/254) | V4 3 | open | Update specification and syntax-service documentation for the implemented delta after V3; verify links and authority. |
| [V5 #255](https://github.com/dikini/ash-lang/issues/255) | V5 3 | open | Independent QA maps I01–I22 and retained slice 1 regressions to the exact V3/V4 candidate and records gaps. |
| [V6 #256](https://github.com/dikini/ash-lang/issues/256) | V6 3 | open | Independent integrated review checks boundaries, real consumers and pinned evidence; repair and re-review findings after V3/V4. |
| [V7 #257](https://github.com/dikini/ash-lang/issues/257) | V7 2 | open | Run the fresh agreed full workspace and native/image gate on the exact candidate after V5/V6; retain matching-input receipts. |
| [V8 #258](https://github.com/dikini/ash-lang/issues/258) | V8 2 | open | Verify retained inputs against V7, record task acceptance and independently check/read back acceptance; Main remains separate. |

## Separately identified work and blockers

These checkpoints are local provisional predictions outside the original
142-point estimate. They do not authorize downstream changes within the
macro assignment. Assign a separate owner for each downstream repair.

| Checkpoint | Points | State | Exit evidence and owner |
| --- | ---: | --- | --- |
| X1 | 2 | candidate | Retain the protected-copy accounting repair. |
| X2 | 1 | candidate | Retain public resource and cleanup evidence. |
| Q263 | 2 | open | [#263](https://github.com/dikini/ash-lang/issues/263): unbound splice reports its real cause/location in human and JSON output, with compatibility and review. Separate syntax-diagnostic owner. |
| Q265 | 2 | open | [#265](https://github.com/dikini/ash-lang/issues/265): fixed I15 keeps its parser cause and shows authentic invocation and selected definition in human/JSON. Separate diagnostic owner. |
| Q272 | 2 | open | [#272](https://github.com/dikini/ash-lang/issues/272): duplicate-global diagnostics retain both real locations and generated frames, with handwritten controls. Separate downstream owner. |
| Q274 | 2 | open | [#274](https://github.com/dikini/ash-lang/issues/274): duplicate-type/constructor diagnostics retain both locations and generated frames, with handwritten controls. Separate downstream owner. |
| N1 | 1 | candidate | Independently pin and review the minimal definition-context nominal failure, controls and resolved handoff from the [local draft](/tmp/ash-task0068-protected-types-evidence/nominal-context-downstream-issue.md). No GitHub issue exists at this snapshot. |
| N2 | 2 | open | Repair and re-run the downstream nominal graph. |

For X1, the D8 owner retains the protected-copy, raw type-leaf metadata and
span-walk accounting repair with exact/one-short and composed-depth checks,
using the existing budget. X2 follows X1 and retains public repeated-copy,
mixed-depth, late-failure, no-publication and small-stack cleanup evidence for
that same pin. N2 follows N1: a separately authorized downstream repair must
run the no-import graph and controls without an internal typing failure, then
the original affected graph. Its owner and exact trigger remain unresolved.

X1/X2 allocate a **three-point proposed increase** for the resource-accounting
work discovered while executing D8. The original D8 prediction remains three;
this local re-estimate is six. X1/X2 own the newly identified repair and its
evidence; D8a/D8b own the normal and connected results and reuse that evidence
without counting its points again. Reconcile against the retained candidate.

The four Q checkpoints total eight provisional points; N1/N2 total three,
matching the local draft's 3/5 prediction. Together with X1/X2 they add
**14 provisional points** to the original 142-point delivery prediction:
a **156-point local forecast**, or **164 including the previously recorded
eight planning points**. This does not replace the original prediction,
estimate elapsed time, prove all scope, or authorize downstream work. The
diagnostic estimates are preliminary and need their repair owners' review.
Record later changes or corrective work separately with evidence; do not
rewrite completed historical marks.

## Reporting rule and limitations

At this snapshot the original 45 units are split into **66 checkpoints**:
**12 retained**, **4 local candidates**, and **50 open**. The retained marks
carry 16 of the original 142 allocated points; the candidates carry six and
the other open marks carry 120. These are reporting allocations, not measured
effort. Original issue closure is still **2 of 45**; the retained marks also
include partial results for issues that remain open. The separate X, Q and N
checkpoints are excluded from those counts.

Report retained checkpoint count and points separately from original issue
closures. List changed IDs with their exact evidence, candidate/retained
state, blocker and next owner; then name the next connected milestone. Never
claim a checkpoint complete from a PR merge alone if its stated verification
or retained readback is missing. Do not turn the local estimates into an ETA.

The local checkout and delivery chat can move while this plan is read. Recheck
the GitHub states, retaining ref, candidate pins and unfiled issue when
reporting current progress. Current specification describes expression syntax;
CP-0034 is an accepted transition and this plan does not report it as current
Main behavior. The full I01–I22 graphs remain required when focused earlier
cases pass.
