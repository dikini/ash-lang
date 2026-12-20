# Tasks

Tasks plan and record work, including exploratory assignments and implementation
authorized by an accepted change proposal or architectural decision. They may
record dependencies, work, progress, verification, discoveries, and deviations.
They never define language semantics.

Use [the template](template.md) and allocate the next `TASK-NNNN` ID.

## Pending deliveries

### Stage-1 bootstrap and Stage-0 parity

Post-bootstrap Stage-0 feature and tooling parity:

- [TASK-0120: Stage-1 `test` runner, property testing, checked holes, and MCP services](TASK-0120-stage-1-test-runner-holes-and-mcp-services.md)
  adds `ash1 test` (`--spec-input` replay), checked `?hole` synthesis, `ash1 mcp`, and `ash1 doctor`.
- [TASK-0121: Stage-1 verified Core cache, incremental native modules, and localized diagnostics](TASK-0121-stage-1-cache-incremental-native-and-diagnostics-parity.md)
  adds verified Core caching, source-free Core admission, incremental ELF `.o` builds, and localized (`en`/`bg`) diagnostics.

### Other pending deliveries

- [TASK-0066: Effects and Resources Syntax Sugar and DX](TASK-0066-effects-resources-syntax-and-dx.md)
  plans a separate source proposal over the accepted ordinary foundation.
- [TASK-0069: Effects and Resources Foundation Proofs](TASK-0069-effects-foundation-proof-correspondence.md)
  tracks wider call and frame proofs, soundness, and compiler correspondence.

### Incremental Core and native module follow-ups

[TASK-0082: Invocation-owned native module globals](TASK-0082-invocation-owned-native-module-globals.md)
is deferred until a concrete library shows a need for implicit initialization.

The evidence and control designs establish which callable contracts they need
before scheduling product delivery:

- [TASK-0083: Design the native polymorphic evidence profile](TASK-0083-native-polymorphic-evidence-profile.md)
  records a candidate for caller-owned evidence with a single pure method.
- [TASK-0084: Design the native handler and continuation profile](TASK-0084-native-handler-and-continuation-profile.md)
  records cross-object pure continuation evidence and the remaining fixed-handler premises.

[TASK-0086: Explore standard library boundaries and packaging](TASK-0086-standard-library-boundaries-and-packaging.md)
records the first toolchain-shipped source slice, its installation layout,
and the remaining requirements for compiled members.
[TASK-0089: Design tooling for packages and third-party libraries](TASK-0089-design-package-and-library-tooling.md)
uses that boundary in the proposed workspace and installed standard-library
workflow. Both records identify the decisions needed for product delivery.

## Retained delivery evidence

[TASK-0119](TASK-0119-stage-1-algebraic-indices-and-machine-numerics.md)
completed ordered trace and dimension indices, bounded index normalization and
inference, and canonical machine numerics across Stage-1 checking, evaluation
and standalone native emission. Both `ash1` and direct `ash2` passed 94/94
index and numeric parity checks and all five existing parity suites.
Bootstrap converged at `c0ba72d276f3cba8741750aca42b3919d0baa5a1e57012716c6b22e3c6d81a71`.
All 85 pure fixture entries passed under the existing per-entry work limit.
The differential corpora matched in all cases, including the former syntax-run
integer-wrap deviation. All seven Rust gate stages passed and the independent
review conditions were satisfied.

[TASK-0118](TASK-0118-stage-1-qualified-captures-scope-and-continuations.md)
completed qualified captures, lexical `Scope`, value usage, authority and
continuation parity across source checking, independent Core validation,
evaluation, and standalone native emission. The final `ash1` and direct `ash2`
passed 49/49 qualification comparisons and all four existing regression
suites. Bootstrap converged at `4e72f69f3876b1f9c7658b35591fc1482c2d9bcb5787c6bba7458e6d407d2f6b`.
All 70 final pure entries passed, the Stage-0 differential corpora retained only
the documented syntax-run deviation, `cargo xtask verify` passed all seven
stages, and independent review approved the implementation.

[TASK-0117](TASK-0117-stage-1-self-hosting-bootstrap.md)
completed Stage-1 self-hosting (`ash1 -> ash2 -> ash3`) with bit-for-bit binary
convergence (`sha256(ash2) == sha256(ash3) == 8639154afe827673bb2cdecbd7302aaef1f82512c31acaafd66ee0bd36522e89`),
direct `ash2` execution without `ASH1_ARGC`, `stage1/scripts/bootstrap.py`
(`bootstrap-rynnltlj.jsonl`), and Stage-1 workflow documentation in
[stage-1-guide.md](../project/stage-1-guide.md); verified with `65/65`
`stage1/scripts/test.py` (`fixtures-dwi9428n.jsonl`), `42/42` `test_check.py`,
`25/25` `test_build.py`, `81/81` `test_run_parity.py`, `26/26` `test_effects.py`,
`767/767` lex/parse/tree, `23/23` curated run, `156/157` `syntax.json`
(documented `int64_t` wrap limitation on `entry_acceptance_host_ops`), and
`cargo xtask verify`.

[TASK-0116](TASK-0116-stage-1-standalone-native-codegen-backend.md)
delivered Stage-1's pure Core-to-LLVM-IR standalone native backend
(`stage1/src/emit/{ir,lower,driver}.ash`), standalone C11 runtime
(`stage1/native/ash1_rt.c`), and `ash1 build` CLI with native `argv`, exit
codes, and `@cabi.posix_sys` linkage; verified with 25/25 `test_build.py`
(23/23 curated run corpus + native POSIX probe + `--deny-assumed`), 42/42
`test_check.py`, 81/81 run parity, 26/26 effects, 767/767 lex/parse/tree,
23/23 run, and 157/157 syntax run parity.

[TASK-0115](TASK-0115-stage-1-propositions-laws-contracts-and-trust-audit.md)
delivered Stage-1 first-order propositions, `law`/`prove` bounded static
checking, callable `requires`/`ensures` contract verification, `impl` and block
`unsafe assume` well-formedness checking, and transitive `--deny-assumed` trust
auditing so `ash1 check --manifest stage1/Ash.toml --deny-assumed` passes
alongside 42/42 `test_check.py`, 64/64 pure fixtures, 81/81 run parity, 26/26
effects, 767/767 lex/parse/tree, 23/23 curated run, and 157/157 syntax run
parity.

[TASK-0114](TASK-0114-stage-1-manifests-check-and-foreign-foundations.md)
delivered `Ash.toml` manifest parsing and ancestor discovery, `ash1 check`,
passive `foreign library` checking and Core inventory, `@builtin.foreign.Address`,
extra `@builtin.machine` scalar conversions, and Stage-1 projection/lexer/coverage
allocation fixes so `ash1 check --manifest stage1/Ash.toml` passes alongside
26/26 `test_check.py`, 62/62 pure fixtures, 81/81 run parity, 26/26 effects,
767/767 lex/parse/tree, 23/23 curated run, and 157/157 syntax run parity.

[TASK-0110](TASK-0110-stage-1-scoped-lexical-evidence.md),
[TASK-0111](TASK-0111-stage-1-generated-type-parameter-contexts.md),
[TASK-0112](TASK-0112-stage-1-syntax-diagnostic-provenance.md), and
[TASK-0113](TASK-0113-stage-1-transformer-failure-and-quotation-parity.md)
closed all 32 remaining surface-macro corpus differences, bringing Stage-1 to
157/157 exact syntax parity against Stage-0 `0.1.5` while retaining 767/767
lexer, parser, and concrete-tree parity and 23/23 curated run parity.

[TASK-0109](TASK-0109-stage-1-procedural-syntax.md) delivered the Stage-1
procedural syntax execution required by the five remaining curated run cases.
All 23 cases now match Stage-0 `0.1.4`. The task records the broader syntax
replay and remaining parity gaps.

[TASK-0108](TASK-0108-stage-1-u32-for-sha256.md#progress) delivered the
Stage-1 U32 operations used by SHA-256. The Tier-3 fixture matches Stage-0,
bringing the curated run corpus at that checkpoint to 18 of 23.

[TASK-0106](TASK-0106-stage-1-run-parity-repairs.md#progress) repaired Stage-1
entry and pattern admission, polymorphic method evidence, determined handler
keys, and canonical observations. [TASK-0107](TASK-0107-stage-1-import-visibility-and-trace-diagnostics.md#progress)
fixed implementation visibility and added human type diagnostics. Both landed
on local `main` in `a71dc96c`. See the [Stage-1 trajectory](../trajectory.md#stage-1-run-coverage)
for the verified corpus and remaining gaps.

[TASK-0099: Stage-1 surface projection and name resolution](TASK-0099-stage-1-surface-projection-and-name-resolution.md)
delivered the spanned recovery-free surface AST and CST projection
(`stage1/src/surface/`), fixed module-header discovery and acyclic dependency
ordering (`stage1/src/module/`), immutable `MatcherEnv` and pre-resolution
template expansion boundary (`stage1/src/expand/`), stable binder identities,
`@builtin.*` summaries, and name resolution (`stage1/src/resolve/`), with
`24/24` passing pure tests under `--deny-assumed` and `767/767` parity on
`ash-diff compare lex`, `parse`, and `parse --tree`
([AD-0005](../decisions/AD-0005-parser-architecture.md),
[AD-0006](../decisions/AD-0006-front-end-semantic-boundaries.md)).

[TASK-0098: Stage-1 parser milestone](TASK-0098-stage-1-parser.md#verification-results)
delivered the token-complete, error-bearing CST parser (`stage1/src/parse/`),
`parse [--tree]` CLI/JSON output, seventeen registered pure test entries, and
`767/767` parity on `ash-diff compare parse`, `parse --tree`, and `lex` on
`main` at `1c2220ad` (source `dbcea2d9`, Stage-0 `0.1.2`,
[AD-0005](../decisions/AD-0005-parser-architecture.md),
[AD-0024](../decisions/AD-0024-stage-1-workspace-layout-and-scaffolding.md)).

[TASK-0097: Stage-1 workspace scaffolding, documentation, and lexer milestone](TASK-0097-stage-1-scaffolding-and-lexer.md)
established the `stage1/` compiler workspace, `stage1/Ash.toml`, agent
maintenance guide, and Stage-1 lexer verified at `767/767` against
`ash-diff compare lex` ([AD-0024](../decisions/AD-0024-stage-1-workspace-layout-and-scaffolding.md)).

[TASK-0096: Stage-1 environment preparation and Stage-0 CLI services](TASK-0096-stage-1-environment-and-cli-services.md)
froze the Stage-0 `0.1.0` baseline (`stage-0-v0.1.0` / `a5b26b18`) with
`cargo xtask install-stage0`, `ash doctor`, Cargo-like CLI services, minimal
`Ash.toml` manifests, and oracle identity in `ash-diff` ([AD-0023](../decisions/AD-0023-stage-0-baseline-and-cli-services.md)).

[TASK-0095: Foreign `Bytes` results](TASK-0095-foreign-bytes-results.md)
implemented CP-0046 foreign `Bytes` results (`5af1e33f`, retired in `e172699d`).

[TASK-0094: MCP authoring ergonomics](TASK-0094-mcp-authoring-ergonomics.md)
delivered the five MCP hole-authoring and property-failure ergonomics slices
(`8a209582`, `eb853ee9`).

[TASK-0093: Repair Stage-0 audit findings](TASK-0093-stage-0-audit-fixes.md)
landed the parser, export diagnostic, and contract checker repairs (`12cf3247`,
`2d04c08d`).

[TASK-0092: Late Stage-0 delivery](TASK-0092-late-stage-0-delivery.md#main-qualification)
records the workspace gate, Inspector workflow, and paired Core and
standalone ELF qualification on `main` at `f95540a2`.

[TASK-0091 (history)](https://github.com/dikini/ash-lang/blob/a73a327a4c038ad23987b798ca752f57bc86a660/docs/tasks/TASK-0091-algebraic-index-checking.md#acceptance-evidence)
delivered [algebraic index checking](../../spec/static-semantics.md#algebraic-indices)
under [CP-0044 (history)](https://github.com/dikini/ash-lang/blob/2b6a97dcd738a33485a4ab0ba34af392c06072d1/docs/proposals/CP-0044-algebraic-index-checking.md)
in [2b6a97dc](https://github.com/dikini/ash-lang/commit/2b6a97dcd738a33485a4ab0ba34af392c06072d1).
The matching candidate [e17c723e](https://github.com/dikini/ash-lang/commit/e17c723e1fb7aa656c983fb120d135aa2ef7b9e7)
passed all seven stages of `cargo xtask verify` with 3,784 passing tests,
zero failures, and 81 ignored.

TASK-0090 delivered checked source-hole synthesis in `959d777a`. Independent
review covered contextual tuple fields and the candidate-trial boundary. The
CLI and standalone executable replayed checked selections from review. The
full workspace gate for that implementation passed all seven stages with
3,749 passing tests, and Git retains the proposal and task records in the
delivery history. [Source-hole review](../tools/ash.md#source-hole-synthesis)

The four incremental-build follow-ups below are complete on `main`. The
combined tree at [20b3631f](https://github.com/dikini/ash-lang/commit/20b3631fb8d1b907ccf7fa41f121663a211a58cf)
passed all seven stages of `cargo xtask verify` with 3,729 passing tests.
`python3 tools/verify_warm_native.py` passed 33 standalone tests and 12 native
tests, with 116 warm links and zero warm runtime C compilations.

- [TASK-0080: Cross-module native closures](TASK-0080-cross-module-native-closures.md)
  and [TASK-0081: Native observers for module nominals](TASK-0081-native-observers-for-module-nominals.md)
  landed in `333f9cb4`.
- [TASK-0085: Independent source-free Core admission](TASK-0085-independent-source-free-core-admission.md)
  and [TASK-0087: Default cache rollout](TASK-0087-default-cache-rollout.md)
  landed in `13652281`. Commit `20b3631f` preserves source calibration when no
  cache directory is explicitly selected.
- [TASK-0088: Reconcile the incremental build trajectory](TASK-0088-reconcile-incremental-build-trajectory.md)
  records shipped incremental build support and the outstanding packaging work.
- [TASK-0078: Verified Core modules and incremental cache](TASK-0078-verified-core-modules-and-incremental-cache.md#acceptance-evidence)
  is complete on `main`. [AD-0019](../decisions/AD-0019-verified-core-modules-and-incremental-cache.md)
  governs the Verified Module Summary, module-local Core validation,
  per-module `ExecutionMetadata`, and the initial opt-in Core cache.
- [TASK-0079: Incremental standalone native modules](TASK-0079-incremental-standalone-native-modules.md#local-evidence)
  is complete on `main`. [AD-0020](../decisions/AD-0020-incremental-standalone-native-modules.md)
  governs the toolchain-cached runtime archive, executable glue, per-module
  scalar `.o` profile, Native Binding Records, and ELF admission.
- [TASK-0077: Standalone LLVM builds](TASK-0077-standalone-llvm-builds.md#retained-integration)
  is complete on `main` at `bc80b087`. [AD-0018](../decisions/AD-0018-standalone-llvm-builds.md)
  governs the build path and [DN-0077](../design/DN-0077-standalone-llvm-core-parity.md#parity-target)
  keeps the standing parity requirement.
- [TASK-0076: Interface-level prerequisites (history)](https://github.com/dikini/ash-lang/blob/8760aa25d000a6b234b71e3aed865e5cde128cab/docs/tasks/TASK-0076-interface-level-prerequisites.md)
  is complete on `main` at `8760aa25`. The task records independent review,
  1,812 library tests, 194 focused integration tests, and formatting and
  documentation checks for the delivery candidate. [DN-0069](../design/DN-0069-interface-level-prerequisites.md)
  records the retained tree match and links the implemented rules.
- [TASK-0068: Top-Level Declaration and Derive Macros](TASK-0068-top-level-declaration-macros.md#main-integration-and-acceptance)
  is complete on `main` at `368d9ca4`. The task retains the acceptance evidence
  and scope of the image proof.
- [TASK-0060: Frame Composition Work (history)](https://github.com/dikini/ash-lang/blob/3f4def15076981f293aba9652f63d3852b5bff46/docs/tasks/TASK-0060-frame-composition-work.md)
  closed [issue #196](https://github.com/dikini/ash-lang/issues/196) with
  the reviewed capacity repair retained by
  [PR #199](https://github.com/dikini/ash-lang/pull/199) at `3f4def15`.
  The retained commit matches the reviewed candidate's tree. The PR records
  focused verification for the repair.
- [TASK-0059: Nested Cell Validation (history)](https://github.com/dikini/ash-lang/blob/c1b61c40a9ec78a6eeaaaaaf5d681ff16d294dfc/docs/tasks/TASK-0059-nested-cell-validation.md)
  closed [issue #195](https://github.com/dikini/ash-lang/issues/195) with
  the reviewed nested validation repair retained by
  [PR #198](https://github.com/dikini/ash-lang/pull/198) at `c1b61c40`.
  The PR records the focused checks and candidate's seven-stage gate.
  Both cell tasks predate the [wholesale legacy removal](TASK-0065-effects-through-ordinary-interface-composition.md#retained-integration-and-acceptance-2026-11-21).

TASK-0070 through TASK-0075 are complete on local `main`. The combined
implementation at `edd3da34` passed all seven stages of
`cargo xtask verify` with 3,547 passing tests. Independent review covered
macro hygiene, canonical scalar validation, checked `I32` failure, floating-point
status, contextual float literals, and division notation. The closed task
records and the CP-0035 through CP-0040 transitions are preserved in Git.
The retained descriptions and evidence are in [DN-0066](../design/DN-0066-c-machine-numerics.md),
[DN-0067](../design/DN-0067-operand-first-expression-macros.md), and
[DN-0068](../design/DN-0068-standard-library-prelude.md).

[TASK-0065](TASK-0065-effects-through-ordinary-interface-composition.md#bounded-scope-acceptance-2026-11-21)
is complete on local `main` for the bounded foundation, with the reviewed Lean
proof and executable evidence. Its execution plans are preserved in Git.
[TASK-0063](TASK-0063-effects-as-interfaces.md) and
[TASK-0064](TASK-0064-retire-redundant-effects-contracts.md) are superseded by
the accepted replacement and retirement.

The expression-macro milestone was retained at `387fdc96` and QA confirmed
M01–M14. The completed TASK-0067 and its execution plan are preserved in Git at
`d0b1bf68`:

```sh
git show d0b1bf68:docs/tasks/TASK-0067-expression-macros.md
git show d0b1bf68:docs/plans/2026-11-05-expression-macros.md
```

The retained-control [specification](../../spec/README.md) and
[bounded evidence](../design/retained-control/README.md) are integrated on
Main through [PR #167](https://github.com/dikini/ash-lang/pull/167) at
`67c79ddc32a813cc0c9ddab2962f9e2aa849b028`. The C5 and Main handoffs are
complete. [Issue #165](https://github.com/dikini/ash-lang/issues/165) records
two analysis limitations without adding language restrictions.

The lexical-region product's language rules are in the
[specification](../../spec/README.md); its existing
[model evidence](../design/lexical-regions/evidence.md) retains the bounded proof
scope. [R5 #70](https://github.com/dikini/ash-lang/issues/70) records product
acceptance. The lexical-region implementation is integrated into Main through
[PR #157](https://github.com/dikini/ash-lang/pull/157).

[TASK-0053](https://github.com/dikini/ash-lang/blob/2766e8260e2590d9ebdca7abd699115b3cd02a8a/docs/tasks/TASK-0053-checked-owner-core-execution.md) and
[TASK-0054](https://github.com/dikini/ash-lang/blob/2766e8260e2590d9ebdca7abd699115b3cd02a8a/docs/tasks/TASK-0054-checked-sqlite-source-policy.md) are superseded
assignments, not completed delivery gates. Their history remains in Git.

The generic cell product checkpoint is integrated into local `main`. Its
[case map, verification and local history](../design/generic-cell/evidence.md)
record the completed transition, Main integration and exact scope.
[DN-0054](../design/DN-0054-base-lexical-region-memory-contracts.md)
retains informative questions about broader ownership and reclamation schemes.

## Historical source/static work

[TASK-0051: Checked FFI Contract Carriers](https://github.com/dikini/ash-lang/blob/2766e8260e2590d9ebdca7abd699115b3cd02a8a/docs/tasks/TASK-0051-checked-ffi-contract-carriers.md)
records the original F3 source/summary/Core/private-image work. That checked-host
programme is superseded and its specialized execution routes are retired. The
[obligation map](evidence/checked-ffi-original-acceptance/README.md) retains the
historical acceptance scope; it is not current product functionality.

## Historical ffi-ash closure coordination

The [original issue #7 handoff](https://github.com/dikini/ash-lang/issues/7#issuecomment-6234064548)
and [TASK-0041 history](https://github.com/dikini/ash-lang/blob/7471200efb1bd90782fcad81be54b992fbd92982/docs/tasks/TASK-0041-ffi-ash-milestone-closure.md)
retain the earlier foreign-policy milestone's coordination and acceptance
record. The accepted current `ffi-ash` scope is recorded in
[DN-0037](../design/DN-0037-ash-authored-foreign-library-interfaces.md) and the
[feature inventory](../project/implemented-features.md). The original library
and checked-host assignments are not active requirements of that current scope.

The [TASK-0042 performance record](../project/verification-performance-2026-10-20.md)
retains the completed controlled comparison and tooling findings. Its completed
task and execution plan are retired.
