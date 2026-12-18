# Development trajectory

This view records dependencies and implementation status. `ffi-ash` names
the current dialect on `main`. The [specification](../spec/README.md)
defines its language rules. The [feature inventory](project/implemented-features.md)
links capabilities to implementation evidence.

The Rust Stage-0 compiler and tools qualified on `main` at
`f95540a226cebb86c7d02738969c373e75b765fd`
([TASK-0092](tasks/TASK-0092-late-stage-0-delivery.md#main-qualification)) and
are frozen at `0.1.0` (`stage-0-v0.1.0` / `a5b26b18`) for Stage-1 development
and differential testing
([AD-0023](decisions/AD-0023-stage-0-baseline-and-cli-services.md),
[TASK-0096](tasks/TASK-0096-stage-1-environment-and-cli-services.md)).

## Current ffi-ash

| Work | Current status | Accepted design and evidence |
| --- | --- | --- |
| Passive modules, interfaces, explicit kinds, method parameters and relational determination | Implemented | [Modular closure](design/modular-ash/closure.md) and [Lib Ash evidence](design/lib-ash/relational-interfaces-evidence.md) |
| Interface-level `implies` prerequisites alongside relational determination | Implemented | [Static rules](../spec/static-semantics.md#interfaces-and-constrained-schemes), [DN-0069](design/DN-0069-interface-level-prerequisites.md) |
| Algebraic indices | Ordered traces and dimensions support bounded inference, including residual index equations in checked source holes. | [Static rules](../spec/static-semantics.md#algebraic-indices), [TASK-0091 retained evidence](tasks/README.md#retained-delivery-evidence) |
| First-order propositions, laws, and callable contracts | Bounded local checking supports explicit `forall`, laws bound to exact selected evidence, and caller and normal-return obligations. Strict admission checks transitive explicit assumptions. | [Propositions and laws](../spec/static-semantics.md#propositions-and-laws), [Callable contracts](../spec/static-semantics.md#callable-contracts), [TASK-0092](tasks/TASK-0092-late-stage-0-delivery.md#acceptance-evidence) |
| Revision-bound hole inspection, candidate checking, and replay | The CLI and stdio MCP services share ordinary compiler checking. Bounded concurrent trials select the first accepted candidate in input order. Exact replay repeats ordinary checking and independent Core validation. | [AD-0021](decisions/AD-0021-revision-bound-compiler-services.md), [Compiler services](tools/ash.md#revision-bound-compiler-services) |
| On-demand fixture and property testing | Explicit requests run typed cases through a validated entry. The runner records the seed, retains typed counterexamples, supports seeded and concrete replay, and checks current admission and executable inputs before result reuse. | [AD-0022](decisions/AD-0022-on-demand-property-testing.md), [Property manifests](tools/ash.md#property-manifests) |
| Module/local newtypes, scoped evidence and exact primitive requirements | Implemented | [Specification](../spec/README.md) |
| Human/localized diagnostics and JSON output | Implemented | [AD-0010](decisions/AD-0010-human-diagnostic-presentation-and-localization.md) and [tool guide](tools/ash.md) |
| Passive pointer/void foreign declarations, Address, synchronous readonly `Bytes` arguments, and `Bytes` slice results (CP-0046) | Accepted and implemented | [Foreign rules](../spec/static-semantics.md#source-foreign-declarations), [TASK-0095](tasks/TASK-0095-foreign-bytes-results.md); [M1 Main integration](https://github.com/dikini/ash-lang/pull/143) |
| Source comments (`//`, `///`, `//!`, nested `/* ... */`, CP-0047) | Implemented | [Lexical structure](../spec/lexical-structure.md#tokens); `90863dad`, `0e6f81d3` |
| `@std` Tiers 1–4 (`core`, `algebra`, `control`, `data`, `bytes`, `text`, `parse`, `codec`, `crypto`, `effects`, `sys`) and Linux x86-64 POSIX adapter | Implemented | [Libraries guide](../libraries/README.md#standard-library-std), [DN-0088](design/DN-0088-standard-library-hierarchy-and-stage-1-cut.md) |
| Stage-0 `0.1.x` baseline, toolchain installer, Cargo-like CLI services, minimal `Ash.toml`, and `ash-diff` differential oracle | Implemented | [AD-0023](decisions/AD-0023-stage-0-baseline-and-cli-services.md), [TASK-0096](tasks/TASK-0096-stage-1-environment-and-cli-services.md), [Differential testing](tools/differential-testing.md) |
| Stage-1 compiler workspace (`stage1/`), POSIX host boundary, and lexer milestone (`767/767` `ash-diff compare lex`) | Implemented | [AD-0024](decisions/AD-0024-stage-1-workspace-layout-and-scaffolding.md), [TASK-0097](tasks/TASK-0097-stage-1-scaffolding-and-lexer.md), [Stage-1 guide](project/stage-1-guide.md) |
| Stage-1 CST parser milestone (`stage1/src/parse/`, `parse [--tree]` CLI/JSON, `767/767` `ash-diff compare parse` and `parse --tree`) | Implemented | [AD-0005](decisions/AD-0005-parser-architecture.md), [AD-0024](decisions/AD-0024-stage-1-workspace-layout-and-scaffolding.md), [TASK-0098](tasks/TASK-0098-stage-1-parser.md#verification-results) |
| Stage-1 surface projection, header/expansion boundary, and name resolution (`stage1/src/{surface,module,expand,resolve}/`, `24/24` strict pure tests) | Implemented | [AD-0005](decisions/AD-0005-parser-architecture.md), [AD-0006](decisions/AD-0006-front-end-semantic-boundaries.md), [AD-0024](decisions/AD-0024-stage-1-workspace-layout-and-scaffolding.md), [TASK-0099](tasks/TASK-0099-stage-1-surface-projection-and-name-resolution.md#progress) |
| Stage-1 bidirectional typechecking, typed Core dialect, independent validator, and live module linking (`stage1/src/{types,core}/`, `33/33` strict pure tests) | Implemented | [AD-0006](decisions/AD-0006-front-end-semantic-boundaries.md), [AD-0007](decisions/AD-0007-typed-core-dialects.md), [AD-0024](decisions/AD-0024-stage-1-workspace-layout-and-scaffolding.md), [TASK-0100](tasks/TASK-0100-stage-1-typechecking-and-typed-core.md#progress) |
| Stage-1 explicit first-order evaluator machine, `@std.sys.fs` module loader, and `ash1 run` / `ash-diff compare run` (`stage1/src/{eval,module}/`, `43/43` strict pure tests) | Implemented | [AD-0004](decisions/AD-0004-small-step-semantic-method.md), [AD-0008](decisions/AD-0008-explicit-evaluator-machine.md), [AD-0024](decisions/AD-0024-stage-1-workspace-layout-and-scaffolding.md), [TASK-0101](tasks/TASK-0101-stage-1-evaluator-and-run-cli.md#progress) |
| Stage-1 `@builtin.machine` I32 scalars, `I32Failure` effect, trace-indexed polymorphism, and concrete interface method dispatch (`47/47` strict pure tests, `11/23` `ash-diff compare run`) | Implemented | [AD-0006](decisions/AD-0006-front-end-semantic-boundaries.md), [AD-0007](decisions/AD-0007-typed-core-dialects.md), [AD-0008](decisions/AD-0008-explicit-evaluator-machine.md), [TASK-0102](tasks/TASK-0102-stage-1-machine-scalars-indices-and-methods.md#progress) |
| Stage-1 polymorphic interface evidence lowering (`$ev` lambdas, `implies`), higher-kinded type constructors (`TyApp`), `pub import` re-exports, and multi-arg constructor patterns (`54/54` strict pure tests, `15/23` `ash-diff compare run`) | Implemented | [AD-0006](decisions/AD-0006-front-end-semantic-boundaries.md), [AD-0007](decisions/AD-0007-typed-core-dialects.md), [AD-0008](decisions/AD-0008-explicit-evaluator-machine.md), [TASK-0103](tasks/TASK-0103-stage-1-polymorphic-evidence-and-higher-kinded-types.md#progress) |
| Stage-1 interface-backed requests, local handlers, and fixed effectful callables lowered to ordinary Core (`17/23` `ash-diff compare run`) | Implemented | [TASK-0104](tasks/TASK-0104-stage-1-interface-backed-effects-and-handlers.md#verification-results) |
| Stage-1 run parity repairs, implementation visibility, and human type diagnostics | Implemented on local `main` in `a71dc96c` | [TASK-0106](tasks/TASK-0106-stage-1-run-parity-repairs.md#progress), [TASK-0107](tasks/TASK-0107-stage-1-import-visibility-and-trace-diagnostics.md#progress) |
| Canonical machine scalars, by-value C scalar slots on x86-64 GNU, contextual `F32`/`F64` literals and per-operation float status | Implemented | [Machine scalars](../spec/static-semantics.md#machine-scalars), [foreign slots](../spec/static-semantics.md#source-foreign-declarations), [Linux float status](../libraries/README.md#floating-point-status-on-linux-x86-64), [DN-0066](design/DN-0066-c-machine-numerics.md) |
| Generated Rust bridges and evaluator hosts with explicit static/shared linkage | Accepted and implemented | [AD-0013](decisions/AD-0013-generated-native-bridges-and-program-builds.md); [native tests](../tests/program_build_native.rs) |
| Standalone LLVM executable builds on x86-64 GNU | Implemented through the opt-in `standalone` backend. Evaluator builds remain the default. | [AD-0018](decisions/AD-0018-standalone-llvm-builds.md), [TASK-0077](tasks/TASK-0077-standalone-llvm-builds.md#retained-integration) |
| Verified Core module cache | Private cache enabled by default for CLI evaluation and builds. `--no-cache` bypasses it. | [AD-0019](decisions/AD-0019-verified-core-modules-and-incremental-cache.md), [TASK-0078](tasks/TASK-0078-verified-core-modules-and-incremental-cache.md#acceptance-evidence), [TASK-0087](tasks/TASK-0087-default-cache-rollout.md) |
| Source-free Core admission | Explicit export and independent admission support a bounded monomorphic runtime profile on the matching toolchain. Strict admission and proof-bearing use require authenticated producer provenance. | [TASK-0085](tasks/TASK-0085-independent-source-free-core-admission.md), [CLI guide](tools/ash.md#explicit-core-artifacts) |
| Incremental standalone native modules on x86-64 GNU | Eligible modules link as separate same-toolchain ELF objects. Warm builds reuse the runtime archive. The native object profile includes scalar entries, eligible closures, and defining-module observers for nominal results. | [AD-0020](decisions/AD-0020-incremental-standalone-native-modules.md), [TASK-0079](tasks/TASK-0079-incremental-standalone-native-modules.md#local-evidence), [TASK-0080](tasks/TASK-0080-cross-module-native-closures.md), [TASK-0081](tasks/TASK-0081-native-observers-for-module-nominals.md) |
| Ordinary managed construction, actual closure/evidence environments, recursive graphs, Bytes/String and unbounded integer backing | Implemented | [Specification](../spec/README.md); [construction tests](../tests/region_scope_runtime.rs), [managed/native storage](../tests/region_native_storage.rs) |
| Qualified captures, fresh lexical Scope, live authority and explicit continuation protocols | Bounded foundation and legacy removal accepted on local `main` | [TASK-0065 acceptance](tasks/TASK-0065-effects-through-ordinary-interface-composition.md#bounded-scope-acceptance-2026-11-21), [TASK-0069 proof follow-up](tasks/TASK-0069-effects-foundation-proof-correspondence.md) |
| Resource-free network data and codec | Implemented | [Source libraries](../libraries/README.md); [codec tests](../tests/network_codec.rs) |

Source-native interpretation supports the complete current dialect with admitted
native callbacks. Generated executable images support ordinary managed
construction, explicit continuation protocols and the supported
pointer, void, pair and scalar bridges. Checked Pure and Effect images have
their admitted paths. Effect images retain supported generic and method-evidence
metadata. Legacy cells, Store, workers, handlers, hooks and automatic cleanup are
retired by the integrated wholesale removal checkpoint.

## Stage-1 run coverage

The Stage-1 checkpoint at `a71dc96c` passed 57 strict manifest tests, 39
focused run regressions, and 26 effect checks. Against the Stage-0 `0.1.3`
oracle, lexing, parsing, and concrete parse trees each matched 767 of 767
cases. The curated run corpus matched 17 of 23.
[Verification record](tasks/TASK-0107-stage-1-import-visibility-and-trace-diagnostics.md#progress)

The [TASK-0108 checkpoint](tasks/TASK-0108-stage-1-u32-for-sha256.md#progress)
adds the Stage-1 `U32` conversions, division, and remainder that
[`@std.crypto.sha256`](../libraries/std/crypto/sha256.ash) uses in
`std-tier3/entry`. That case matched exactly, bringing the curated run corpus
to 18 of 23. [TASK-0109](tasks/TASK-0109-stage-1-procedural-syntax.md)
adds checking and execution of procedural transformers during expansion. The
curated run corpus now matches all 23 cases against Stage-0 `0.1.4`, and the
lexer, parser and concrete-tree corpora each retain all 767 matches. The
[broader syntax replay](tasks/TASK-0109-stage-1-procedural-syntax.md#broader-stage-1-syntax-work)
records remaining gaps outside the curated corpus. The ordered syntax parity deliveries
([TASK-0110](tasks/TASK-0110-stage-1-scoped-lexical-evidence.md) through
[TASK-0113](tasks/TASK-0113-stage-1-transformer-failure-and-quotation-parity.md))
closed all 32 remaining differences in the fixed
[157-case run manifest](../tests/stage1-diff/syntax.json), reaching 157/157
exact matches against Stage-0 `0.1.5` while retaining 767/767 lexer, parser,
and concrete-tree parity and 23/23 curated run parity. The
[differential testing guide](tools/differential-testing.md#same-spelled-trace-events)
records the intentional diagnostic differences.

## Not implemented

| Work | Current status | Design owner |
| --- | --- | --- |
| Usage/lifetime-based automatic placement, nonlexical ownership, alternative object reclamation and moving collection | Not implemented | [DN-0054](design/DN-0054-base-lexical-region-memory-contracts.md), [DN-0055](design/DN-0055-algebra-of-regions-lifetimes-and-ownership.md) |
| General borrowing, region ownership transfer and shared ordinary graphs | Not implemented | [DN-0035](design/DN-0035-region-memory-management-and-verified-providers.md), [DN-0055](design/DN-0055-algebra-of-regions-lifetimes-and-ownership.md) |
| Worker migration, shared Stores, general cancellation and automatic checkpoint insertion | Not implemented | [DN-0051](design/DN-0051-userspace-concurrency-and-scheduling.md), [DN-0056](design/DN-0056-scoped-continuation-retention-and-library-scheduling.md) |
| Full SQLite, out-pointers, callbacks, variadics, general structs by value, and raw `Address`/NUL-terminated C string dereference | Not implemented | [Foreign slot limits](../spec/static-semantics.md#source-foreign-declarations), [DN-0037](design/DN-0037-ash-authored-foreign-library-interfaces.md) |
| Protected or isolated FFI execution and checked-host deployment | Not implemented; earlier programme superseded | [DN-0057](design/DN-0057-checked-ffi-module-boundaries.md) |
| Source proof terms, proof-plan integration, and automatic derivation of test generators from laws | Not implemented | [Proof direction](design/DN-0001-reboot-foundations.md#14-propositions-laws-and-proofs) |
| Broader numerical contracts, ambient floating-point environment controls, and richer filesystem/serialization pipelines beyond `@std.sys` and `@std.codec` | Not implemented | [DN-0040](design/DN-0040-floating-point-semantics-and-representation.md), [DN-0039](design/DN-0039-files-and-filesystem-resources.md), [DN-0041](design/DN-0041-typed-serialization-and-data-pipelines.md) |
| Selectable runtime services and interactive native execution | Not implemented | [DN-0044](design/DN-0044-no-default-runtime.md), [DN-0045](design/DN-0045-native-compilation-and-interactive-execution.md) |
| Language Server Protocol support and broader agent orchestration | Not implemented | [DN-0046](design/DN-0046-agent-semantic-exploration-and-feedback.md) |
| Lockfiles, workspace UUID identity, and third-party package registries | Minimal `Ash.toml` and `cargo xtask install-stage0` (`@std` installation) are implemented ([AD-0023](decisions/AD-0023-stage-0-baseline-and-cli-services.md)). Lockfiles, relocation identity, and third-party package delivery await decisions. | [TASK-0086](tasks/TASK-0086-standard-library-boundaries-and-packaging.md), [TASK-0089](tasks/TASK-0089-design-package-and-library-tooling.md), [DN-0025](design/DN-0025-library-and-package-milestones.md) |
| Wider source-free Core profiles and package distribution | Initial admission covers explicit runtime artifacts. Source-dependent syntax and interface evidence require additional admission work. | [TASK-0085](tasks/TASK-0085-independent-source-free-core-admission.md), [TASK-0089](tasks/TASK-0089-design-package-and-library-tooling.md) |
| Native module ABI for polymorphic evidence and caller-provided control | Design evidence is recorded. Ordinary pure continuations already cross objects. Polymorphic evidence and effect-bearing control await separate profile decisions. | [TASK-0083](tasks/TASK-0083-native-polymorphic-evidence-profile.md), [TASK-0084](tasks/TASK-0084-native-handler-and-continuation-profile.md) |
| Invocation-owned native module globals | Deferred pending a concrete use case for implicit initialization. | [TASK-0082](tasks/TASK-0082-invocation-owned-native-module-globals.md) |

These extensions have no implied execution order. A later change names its
dependencies and updates implementation, tests and specification together.

## Retired and superseded work

Hosted LLVM (`ash build --backend llvm`) was retired by
[PR #334](https://github.com/dikini/ash-lang/pull/334). Historical benchmarks
retain their original backend and compiler revision. [AD-0018](decisions/AD-0018-standalone-llvm-builds.md#hosted-llvm-retirement)
records the replacement.

M2 lexical regions were completed and integrated in
[PR #157](https://github.com/dikini/ash-lang/pull/157), with
[R5 product evidence](https://github.com/dikini/ash-lang/issues/70). Source
`region`, allocation-selection `using`, public `@builtin.regions` and implicit
`DefaultAlloc` requirements are now retired in favor of ordinary managed
backing. [DN-0054](design/DN-0054-base-lexical-region-memory-contracts.md) and
its finite model retain that historical scope; M2 is not pending work. Actual
fields/captures and explicit foreign Scope facts retain their dependencies.
The integrated [TASK-0065 checkpoint](tasks/TASK-0065-effects-through-ordinary-interface-composition.md#retained-integration-and-acceptance-2026-11-21)
also retired the legacy Cell, Store, control, cleanup and Network APIs. Exact
native calls and typed compiler Syntax remain supported.

The earlier ffi-ash programme delivered a wider foreign policy API and copying
SQLite, native-buffer and Arena libraries. Its
[original scope](https://github.com/dikini/ash-lang/blob/adddeffe5d135bd03bf5fc30051965e5da70ed24/docs/proposals/CP-0022-ash-authored-foreign-interfaces.md)
and [closure task](https://github.com/dikini/ash-lang/blob/7471200efb1bd90782fcad81be54b992fbd92982/docs/tasks/TASK-0041-ffi-ash-milestone-closure.md)
are historical. Those libraries and compiler-managed foreign owner/provider,
status, window, codec and manifest/adapter execution routes are retired. The
accepted pointer/void design supersedes that description of current Ash.

The checked-host F1-F8 assignments, whole-image AD-0015/AD-0016 choices,
protected-launch programme and isolated/full-SQLite requirements are superseded.
Their recorded probes remain historical evidence. The protocol-specific network
checker and one-way completion checker are retired; ordinary Ash implements the
current Work/Ack protocol and handles its errors.

## Historical checkpoints and proof evidence

`mini-ash`, `modular-ash`, `lib-ash`, `effect-ash`, `diag-ash` and `ffi-base`
retain earlier checkpoints. The signed annotated `ffi-ash` tag preserves
the earlier ffi-ash milestone. Its [closure report](design/ffi-ash/closure.md)
records that checkpoint's scope and verification.
There is no current compiler dialect selector or compatibility grammar.
The historical Mini-Ash and Modular Ash closure reports retain their original
inventories and verification. The [migration repair evidence](design/migration-repair-evidence.md)
records subsequent Main repairs; the external ash-doc project owns its migration.

The [lexical-region model](design/lexical-regions/README.md),
[retained-control models](design/retained-control/README.md) and
[one-shot formalization](design/direct-effects/one-shot/README.md) are implemented
proof models with their own theorem scopes. They are not extra source-language
features. Historical worker/ledger and one-way checker results retain their
original conditions; the current ordinary protocol does not use those checkers.
