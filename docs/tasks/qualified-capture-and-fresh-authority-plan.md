# Qualified capture and fresh authority implementation plan

This temporary plan belongs to
[TASK-0065](TASK-0065-effects-through-ordinary-interface-composition.md).
Its semantic authority is the
[authorized CP-0032 extension](../proposals/CP-0032-row-indexed-handler-contexts.md#authorized-qualified-capture-and-fresh-authority-slice),
with the detailed [design contract](../design/effects-logic/qualified-capture-and-fresh-authority.md).
The user authorized implementation on 2026-11-12. This plan does not define
semantics or authorize publication/integration.

Goal: derive capture permissions, lexical validity and authority transitions
through ordinary types, and execute actual native-backed early close and
completion through an imported opaque interface. Keep existing Core expression
forms; no resource/token name gains compiler authority.

## Owners, retaining tree and checkpoints

- Root owns orchestration, proposal/specification integration, the isolated
  native C fixture, pointer-pair ABI, pure environment projection, fresh Scope
  runtime snapshots, the finite Core authority-context kernel and acceptance.
- `worktree_experiments` owns canonical types, Source/Core typing, native
  authority, driver/image integration and all Cargo commands.
- `design_proof_catalogue` supplied the qualified-capture Lean experiments,
  parser/surface extension, source qualification resolution, nominal support
  inference and checked foreign-abstract pointer erasure. It now owns the
  disjoint `src/core/authority_inference.rs` candidate extractor. The canonical
  writer owns its callsites and source-declaration reconstruction. Native
  boundary/runtime/image consumers stay with the canonical writer.
- `qualified_walker` owns `src/core/qualified.rs`: the iterative per-occurrence
  framed judgment and its focused controls. It consumes the finite authority
  kernel and native-contract hook; the canonical writer owns callsites and
  Source/Core publication. The framed judgment independently checks each
  inferred candidate after the caller forms the full contract.
- Root owns `src/resolved/summary_qualification.rs`, a transient header-only
  inventory for existing summary kind checks. It carries no representation,
  constructor or native authority; the canonical writer owns its callsite.
- Root also owns paid discovery of nested native interpreters in
  `src/driver/native_entry.rs` and its driver consumers. Discovery grants no
  executable callback authority; existing sealed binding admission remains
  responsible for that association.
- Root supplied the usage-check activation repair and its isolated controls.
  Ordinary `support(A)` declarations alone retain the existing control path;
  actual Scope binders and qualified metadata still select the framed checker.
  The canonical writer now owns this frozen integration and all reruns.
- Root supplied constructor-contract queries and their exact-schema controls,
  qualified nominal discovery, the Source constructor suite and deferred
  restriction controls. The canonical writer owns the parent callsites,
  publication boundaries and integration; no query grants native authority.
- Root supplied the flat image extensions for foreign abstract representations,
  lexical Scope nodes, authored qualification/authority provenance and exact
  method-formal inventories. `design_proof_catalogue` supplies the staged
  implementation-evidence codec and its controls. The canonical writer owns
  their integration and connected execution gates.
- Root supplied Scope-context metadata reformation and its isolated controls;
  `design_proof_catalogue` supplies adversarial whole-Core controls. The
  canonical writer owns routing actual binder kinds through Core validation.
  These queries establish kind formation, not lexical validity, fresh identity
  or live authority. Existing scope and binder checks remain mandatory.
- `current_effects_resources` owns independent plan/implementation review.
- Developer, reviewer and orchestration settings inherit this session; numeric
  effective model/effort settings are not exposed.

Continue in `codex/explicit-linear-tokens`, based on main
`23cd784809422f1551ddeb91e1b4f564dc6b7dbc`. Preserve all existing changes and
the frozen effects worktree. The previously verified nominal-use subset is a
checkpoint, not a receipt for these new changes. Do not commit, publish, merge,
or clean worktrees. Product builds are serialized. Lean runs independently.
Freeze every `src/` file during Cargo, including test-only modules: `build.rs`
hashes them into the private compiler identity even when Rust excludes their
module from the current target. Stage parallel test edits outside the tree until
the build owner releases the snapshot.

Freeze and review the canonical type/metadata contract before applying the
parser/surface extension. Parser and ABI staging use disjoint files and agreed
interfaces; only the canonical writer runs Cargo or integrates a staged patch.
Run the first focused checkpoint after that type algebra is wired through its
consumers; the full fresh workspace gate follows the connected resource path,
adversarial checks and independent review.

The full workspace diagnostic exposed an error-ordering boundary: support
formation can encounter an ordinary malformed type before the existing Kind
gate. The agreed repair retains a non-resource contract refusal in a private
rejected candidate. Diagnostic-only structural Kind checking runs the existing
representation prefix, cycle barrier and remaining checks. It can select a
Source Kind error or propagate actual resource exhaustion; a semantic cycle
failure stops diagnosis and returns the retained contract refusal. Structural
success also returns that refusal. This path cannot publish a resolved module,
summary or native contract. It checks shape, provenance, Scope kinds and written
rows while deferring derived q/support/authority equality. The normal formation
and strict admission path, including its work costs, stays unchanged. The
canonical writer implements this seam; the independent reviewer checks mixed
qualified/malformed types, an isolated contract refusal, the cycle barrier and
the original Kind-diagnostic controls before the fresh gate.

## Shared contracts

| Producer → consumer | Agreement and acceptance owner |
| --- | --- |
| Declarations/capture inference → canonical types | One Qualified layer with q and support; ComputationType retains chi even with empty rows. Actual capture/evidence/backing facts establish bounds. Product developer, root semantic review. |
| Generic source contracts → schemes/imports | Scope formals, support-of-type/evidence projections and nominal support transformers substitute without losing dependencies. Unsupported polymorphic capture cases reject explicitly. Developer; independent reviewer checks negative controls. |
| Body typing → published callable | Infer/check sequential phases and same-state branch joins. No named-function-only sidecar; stored/opaque callables retain chi. Source/Core validate actual bodies. |
| Finite authority context → framed walker | Root supplies charged, failure-atomic phase/apartness operations without AST or native trust. The canonical writer supplies actual held support, remaining mandatory linear work, lexical Names/ownership checks and native authentication; distinct formal names never prove separation. |
| Lexical scope → runtime activation | Constructorless Scope opening is distinct from ordinary local newtype. Each execution is fresh outside history; frozen substitution prevents re-entrant rebinding. Developer implementation, proof developer model, reviewer correspondence audit. |
| Foreign declaration → safe ordinary value | Constructorless foreign abstract type even in defining module; authenticated pointer erasure, q/support and native chi. Native assumptions explicit, not claimed proved by Ash. |
| Native callable → scoped boundary → bridge | Explicit ordinary callable export preserves original OperationId; scope-owned exact protected NativeInterpret discharges local requirements. Discover authenticated nested boundaries, preserve passive unused declarations, reject source override. |
| Closure construction → invocation | Transfer each actual restricted capture once; protect evaluated callee during argument evaluation; open into moved fields and active backing. Host-only managed allocation/no managed native arguments keeps backing independent of foreign scopes. |
| Validated capture facts → pure environment | Canonical writer derives the actual value/evidence binder table once using the shared authenticated capture fold; transforms/images recompute it. Root's evaluator consumer projects a fresh value environment and preserves its frozen type-instantiation snapshot. Runtime projection charges the cumulative machine ledger; recursive reconstruction remains outside this projection claim. |
| C result → ordinary reply | Flat pointer-pair ABI; preflight all fallible work required to accept/publish owned reply before invoke. Later source allocation/abort is separately excluded. |
| Wrappers/interface → early close | Pending contains actual scoped L action plus unique authority; settle invokes action before Ready; release consumes authority. Live support plus held-frame typing prevents close-before-action. |
| Core/transforms → images/native | Independently authenticate all new metadata and actual captures, scope substitution, boundary membership and transition composition. Source-removed execution uses published contracts. |
| Lean → implementation claim | Prove selected finite rules, report theorem/native assumptions and unproved correspondence explicitly. Old count-based token theorem is not the new action/frame proof. |

## 1. Canonical qualified contract and first failing controls

Files: `src/types.rs`, `src/kind.rs`, `src/resolved.rs`, `src/interface.rs`,
`src/evidence.rs`, `src/build/image.rs`, type-operation consumers and
`tests/architecture.rs`; start the source tests in `tests/value_usage.rs` and
`tests/fixtures/value-usage/`.

1. Add focused failing controls for qualified-function identity, support
   substitution and nonidentity chi surviving an empty requirement row.
2. Introduce canonical `Qualified(shape,q,support)` and general Scope kind.
   Define normalization, equality/hash, kind formation and iterative traversal.
   Preserve fixed nominal permission validation.
3. Extend computation contracts with finite monotone phase pre/post maps and
   finite apartness obligations; empty is unconstrained identity. Live-to-Live
   preconditions are retained. Retain old Function compatibility only for an empty row
   **and** identity chi. All names/contracts are traversed and charged.
4. Preserve qualifiers, support expressions/projections and chi through type
   substitution, unification, instantiation, summaries, relocation and codec.
   Add authenticated nominal support transformers; reject unsupported cases.
   Compiler-only Scope metavariables use existing inference identities with
   checked Scope kinds. Solve/zonk their metadata and recheck deferred
   qualification, support, transition and apartness constraints after shape
   equations settle. They establish no freshness or apartness and cannot remain
   at Source publication, independent Core or image admission. Runtime activation
   erasure is a separate use of the internal type representation.
5. Run focused type/codec/architecture controls. Mutating or omitting any field
   must reject or change the canonical type, never silently produce U/empty.
   Independent review checks this contract before expanding source support.
   Include S/T alias substitution: incompatible endpoints and self-apartness
   reject. Equal acquire endpoints cannot deduplicate away the body's required
   apartness. Peeling Qualified for shape access cannot erase it in unification.

## 2. Source formation and actual capture inference

Files: `src/parser/{grammar,project}.rs`, `src/surface.rs`, `src/surface/foreign.rs`,
`src/resolve.rs`, `src/resolved.rs`, `src/kind.rs`, `src/elaborate.rs`,
`src/message.rs`, `locales/{en-US,bg}.ftl` and source fixtures.

1. Add missing-feature tests for `linear (A -> B) @ {S}`, affine capture,
   ordinary callable `state` contracts, and `scope<S> { ... }`. q/support on
   that grouped arrow describe the callable; domains/results group separately.
2. Resolve Scope parameters and constructorless lexical binder metadata.
   Resolve foreign-abstract declarations without constructors or elimination.
   Existing foreign symbols gain explicit `callable` export and Scope parameters.
3. Infer actual free capture/evidence fields. Solve delayed q/support constraints
   after ordinary substitutions stabilize; annotations bound the inferred facts.
   Closure creation contributes one move per restricted capture; latent body
   demand is checked separately. Preserve branch and DAG-edge accounting.
4. Check field/support transformers and selected evidence through publication.
   Never infer support solely from a witness's interface head. Reject restricted
   recursive/polymorphic capture not covered by this slice's rules.
5. Verify L capture/transfer once, A capture/discard and U View capture/replay;
   reject duplicate/drop L, A owning L, support-erasing annotation, restricted
   generic actuals and hidden evidence support loss. Supported unrestricted
   actuals such as `View<S>` must retain their support through generic wrappers.
   Unsupported support projections must have
   an explicit source rejection, not an accepted dependency-erasing contract.

## 3. General framed typing and independent Core

Files: `src/core/usage.rs`, `src/core/{validate,dialect}.rs`,
`src/core/validate/source_declarations.rs`, `src/core/effect/value_usage.rs`,
`src/core/type_ops.rs`, `src/elaborate.rs` and `tests/core_validation.rs`.

1. Extend the normal-return judgment with support, phases and held operands.
   Activate it from all q/support/chi/Scope metadata, including U-only programs
   with no restricted nominal declaration; preserve old no-feature fast paths.
2. Check live support at read/move/projection/capture/pass/invoke/return.
   Protect the callee while evaluating its argument. Move captured authority
   into the body at opening; keep active backing protected through return.
3. Infer/check ordinary body chi, compose sequentially, and require equal branch
   poststates. Unmentioned scope phases stay unchanged. Required outside L work
   cannot survive a retirement of its support; unused U names can remain inert.
   Infer/publish any needed apartness, and check all supported uses' live
   requirements without assuming different Scope formals denote different scopes.
4. Source-owned prepublication and linked control admission and independent
   Pure/Effect validation repeat the same rules over actual Core/declarations.
   Preserve host-only managed construction and no-implicit-capture fences.
5. Add malformed Core and import mutations for q, actual capture, support, chi,
   scope kinds, native memberships and unsupported primitive combinations.
   Verify held-callee invalidation, stale U alias use and close-with-completion
   reject for the intended typing reason.

## 4. Fresh lexical opening and runtime representation

Files: `src/core/type_ops.rs`, `src/eval/{machine,value,region}.rs`, scope
instantiation consumers, driver tests and supported transform tests.

1. Give authenticated Scope-owned LocalNominalScope the fresh opening rule.
   Exit permits never-issued or Closed, forbids Live, and checks full outward
   names in all types/contracts/evidence/requirements and support roots.
2. Introduce a fresh activation per execution and freeze substitutions in
   closures/calls/native boundaries. Test same-site repeated and nested opening,
   including older captured activation vs the next execution of that site.
3. Project actual free pure closure environments, including evidence captures.
   Materialize effectful stored fields at consuming dispatch without duplicating
   usable authority; keep backing live under the bounded host-allocation policy.
4. Reject acquire twice, reacquire after close, dormant acquire closure escape,
   forged Scope-owner metadata, live scope exit and divergent branch phases.

## 5. Foreign abstract types and scoped native calls

Files: `src/foreign/{checked_source,source_contract,source_bindings,source_runtime}.rs`,
`src/build/{bridge,image}.rs`, `src/driver.rs`, `src/eval/machine.rs`, native
fixtures and `tests/program_build.rs`.

1. Authenticate constructorless native nominal pointer erasure and Scope-only
   symbol generics. Defining-module wrap/pattern/unwrapping must reject too.
   Native signatures cannot accept/retain managed Ash values or callbacks.
2. Generate the ordinary callable's exact native Request leaf; preserve the
   original symbol identity and χ. Install protected scope-owned NativeInterpret
   for exact locally instantiated native requirements; no source handler override.
3. Extend host binding/bridge discovery to authenticated nested boundaries.
   Keep unused symbols passive. Authenticate exact frozen Scope substitutions
   across build/image/Core rather than trusting row labels or collection alone.
4. Add `repr(C)` flat pointer-pair return ABI. Preflight ordinary tuple/native
   adaptation storage for acquire, allocate **and read successor** before native invocation;
   publish the reply without further fallible work.
5. Exercise real C acquire/allocate/read/release with one handle and two mutable
   payloads: acquire creates the first, allocate threads authority and creates
   the distinct second payload/view under Live-to-Live chi. A copied first View
   is not the second allocation's producer.
   Instrument normal completion to verify actual action and release order and
   single release. Record all-or-nothing acquisition/native ABI assumptions and
   later engine-abort/unwind exclusions in fixture/docs.
   Root owns the disjoint `tests/fixtures/value-usage/scoped-native-resource.c`,
   sibling header and `scoped-native-resource-test.c`. Their standalone C gate
   checks repeated/nested owners, release isolation and the real completion
   probe under address/undefined-behavior/leak instrumentation. It is supporting
   native evidence, not the connected Ash acceptance path.

## 6. Connected opaque resource, proof and retaining gate

Files: new native/resource fixtures under `tests/fixtures/value-usage/`,
`tests/value_usage.rs`, `tests/program_build.rs`, `tests/core_validation.rs`,
new Lean experiment under `docs/design/effects-logic/`, affected specification
and TASK-0065 evidence records.

1. Native primitives produce opaque Authority/View, thread authority on read,
   return an independent sentinel/snapshot, and consume authority on release.
   Ordinary source Ready/Pending wrappers and an interface implement completion.
2. Client uses two native-backed views, U replay twice, an actual scoped L
   action in Pending, settlement, early close and post-close snapshot work
   returning 21. A runner capturing Pending infers L. Include concrete A
   discard and L one-shot/transfer cases without usage-polymorphic generics.
3. Forged Ready/close-before-action, stale returned/passed/captured U views,
   outside L completion and argument invalidation must reject. Opaque import
   checking uses contracts without dependency-body reconstruction.
4. Independently validate and execute a supported transform and source-removed
   private image; run the generated native binary. Check lossless preservation
   of qualifier/support/chi/erasure/boundary metadata, exact generated expected
   facts, and refusal of malformed records. Independent Core validation precedes
   encoding. Under [AD-0013](../decisions/AD-0013-generated-native-bridges-and-program-builds.md),
   this private representation is trusted; startup does not repeat the complete
   source/Core proof or authenticate arbitrary well-formed executable-graph edits.
5. Proof developer compiles new Lean rules/examples with warnings as errors,
   no sorry or custom axioms; lists theorem assumptions and correspondence limits.
   Root checks recorded pins and source-to-rule claims; reviewer challenges them.
6. Root updates specification to demonstrated behavior, checks Markdown/links/
   notation/fixture layout, and resolves independent review. Freeze product
   files; sole Cargo operator runs the fresh full gate:

   ```sh
   CARGO_INCREMENTAL=0 CARGO_PROFILE_DEV_DEBUG=0 CARGO_PROFILE_TEST_DEBUG=0 CARGO_TARGET_DIR="$PWD/target/codex-qualified-capture" cargo xtask verify --receipt-dir "$PWD/target/codex-qualified-capture/verification"
   ```

   Expected: all seven stages fresh and successful, `complete_gate: true` and
   `success: true`. Root independently reads receipt/logs and records current
   source hashes. A later product edit invalidates the retaining gate.

## Estimate and outcome boundary

Developer's initial unmeasured estimate is 12–24 active Codex hours for the
whole six-unit chain, including serial builds, review and verification. Support
and evidence constraints are the largest uncertainty. Replace this estimate
with observed type-algebra throughput; do not use the previous nominal-use
gate's approximately 14 minutes as the implementation estimate. Unknown native
or inference integration time is not completed effort.

Completion means the bounded connected path and its independent evidence are
delivered locally. It does not mean whole-foundation soundness, all-outcome
resource cleanup, legacy builtin removal, main integration or permission to
publish. Preserve remaining broader TASK-0065 obligations separately.
