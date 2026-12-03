# Development trajectory

This is a dependency and implementation-status view. `ffi-ash` names the
accepted current dialect on `main`. The [specification](../spec/README.md)
defines its language rules; the [feature inventory](project/implemented-features.md)
records implementation and execution support.

## Current ffi-ash

| Work | Current status | Accepted design and evidence |
| --- | --- | --- |
| Passive modules, interfaces, explicit kinds, method parameters and relational determination | Implemented | [Modular closure](design/modular-ash/closure.md) and [Lib Ash evidence](design/lib-ash/relational-interfaces-evidence.md) |
| Interface-level `implies` prerequisites alongside relational determination | Implemented | [Static rules](../spec/static-semantics.md#interfaces-and-constrained-schemes), [DN-0069](design/DN-0069-interface-level-prerequisites.md) |
| Module/local newtypes, scoped evidence and exact primitive requirements | Implemented | [Specification](../spec/README.md) |
| Human/localized diagnostics and JSON output | Implemented | [AD-0010](decisions/AD-0010-human-diagnostic-presentation-and-localization.md) and [tool guide](tools/ash.md) |
| Passive pointer/void foreign declarations, Address and synchronous readonly Bytes | Accepted and implemented | [DN-0037](design/DN-0037-ash-authored-foreign-library-interfaces.md); [M1 Main integration](https://github.com/dikini/ash-lang/pull/143) |
| Canonical machine scalars, by-value C scalar slots on x86-64 GNU, contextual `F32`/`F64` literals and per-operation float status | Implemented | [Machine scalars](../spec/static-semantics.md#machine-scalars), [foreign slots](../spec/static-semantics.md#source-foreign-declarations), [Linux float status](../libraries/README.md#floating-point-status-on-linux-x86-64), [DN-0066](design/DN-0066-c-machine-numerics.md) |
| Generated Rust bridges and evaluator hosts with explicit static/shared linkage | Accepted and implemented | [AD-0013](decisions/AD-0013-generated-native-bridges-and-program-builds.md); [native tests](../tests/program_build_native.rs) |
| Standalone LLVM executable builds on x86-64 GNU | Implemented through the opt-in `standalone` backend. Evaluator builds remain the default. | [AD-0018](decisions/AD-0018-standalone-llvm-builds.md), [TASK-0077](tasks/TASK-0077-standalone-llvm-builds.md#retained-integration) |
| Verified Core module cache | Private cache enabled by default for CLI evaluation and builds. `--no-cache` bypasses it. | [AD-0019](decisions/AD-0019-verified-core-modules-and-incremental-cache.md), [TASK-0078](tasks/TASK-0078-verified-core-modules-and-incremental-cache.md#acceptance-evidence), [TASK-0087](tasks/TASK-0087-default-cache-rollout.md) |
| Source-free Core admission | Explicit export and independent admission support a bounded monomorphic runtime profile on the matching toolchain. | [TASK-0085](tasks/TASK-0085-independent-source-free-core-admission.md), [CLI guide](tools/ash.md#explicit-core-artifacts) |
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

## Not implemented

| Work | Current status | Design owner |
| --- | --- | --- |
| Usage/lifetime-based automatic placement, nonlexical ownership, alternative object reclamation and moving collection | Not implemented | [DN-0054](design/DN-0054-base-lexical-region-memory-contracts.md), [DN-0055](design/DN-0055-algebra-of-regions-lifetimes-and-ownership.md) |
| General borrowing, region ownership transfer and shared ordinary graphs | Not implemented | [DN-0035](design/DN-0035-region-memory-management-and-verified-providers.md), [DN-0055](design/DN-0055-algebra-of-regions-lifetimes-and-ownership.md) |
| Worker migration, shared Stores, general cancellation and automatic checkpoint insertion | Not implemented | [DN-0051](design/DN-0051-userspace-concurrency-and-scheduling.md), [DN-0056](design/DN-0056-scoped-continuation-retention-and-library-scheduling.md) |
| Full SQLite, out-pointers, callbacks, variadics, general structs by value and foreign text readback | Not implemented | [Foreign slot limits](../spec/static-semantics.md#source-foreign-declarations), [DN-0037](design/DN-0037-ash-authored-foreign-library-interfaces.md) |
| Protected or isolated FFI execution and checked-host deployment | Not implemented; earlier programme superseded | [DN-0057](design/DN-0057-checked-ffi-module-boundaries.md) |
| Source propositions/proofs, proof-plan integration and law-derived test generation | Not implemented | [Proof direction](design/DN-0001-reboot-foundations.md#14-propositions-laws-and-proofs), [DN-0056](design/DN-0056-scoped-continuation-retention-and-library-scheduling.md) |
| Broader numerical contracts and ambient floating-point environment controls, filesystem and serialization APIs | Not implemented | [DN-0040](design/DN-0040-floating-point-semantics-and-representation.md), [DN-0039](design/DN-0039-files-and-filesystem-resources.md), [DN-0041](design/DN-0041-typed-serialization-and-data-pipelines.md) |
| Selectable runtime services and interactive native execution | Not implemented | [DN-0044](design/DN-0044-no-default-runtime.md), [DN-0045](design/DN-0045-native-compilation-and-interactive-execution.md) |
| LSP and agent semantic exploration interface | Not implemented | [DN-0046](design/DN-0046-agent-semantic-exploration-and-feedback.md) |
| Standard-library packaging and tooling for packages and third-party libraries | A source-backed standard-library installation and a workspace package workflow have been worked through. Product delivery awaits decisions on identity, discovery, and the compiler handoff. | [TASK-0086](tasks/TASK-0086-standard-library-boundaries-and-packaging.md), [TASK-0089](tasks/TASK-0089-design-package-and-library-tooling.md), [DN-0025](design/DN-0025-library-and-package-milestones.md) |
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
retain earlier checkpoints. Their names and contents are unchanged. The signed
annotated `ffi-ash` tag retains the official current checkpoint; its
[closure report](design/ffi-ash/closure.md) records scope and verification.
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
