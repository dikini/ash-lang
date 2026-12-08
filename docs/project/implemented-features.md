# Implemented features

This inventory describes the accepted, implemented `ffi-ash` dialect on `main`. The [specification](../../spec/README.md) governs language semantics;
accepted [decisions](../decisions/README.md) govern non-language architecture.
Test links identify regression obligations, not a new execution receipt.

Ordinary managed construction, qualified lexical authority and explicit typed
continuation protocols are implemented. The status of unimplemented and retired
features is listed explicitly below. Earlier milestone tags retain their
original contents; `ffi-ash` adds no selectable compiler mode.

The Rust Stage-0 compiler and tools qualified at `f95540a2`
([TASK-0092](../tasks/TASK-0092-late-stage-0-delivery.md#main-qualification)) and
are frozen at `0.1.0` (`stage-0-v0.1.0` / `a5b26b18`) for Stage-1 development
([AD-0023](../decisions/AD-0023-stage-0-baseline-and-cli-services.md)).

## Specified language features

Each row describes a capability present in the implementation and specified in
`spec/`. Design references explain its development; they do not replace the
specification. The evidence column identifies executable regression suites or
retained evidence, rather than reporting a new test run.

| Feature and implemented boundary | Specification and design references | Implementation evidence |
| --- | --- | --- |
| Mathematical `Int`, `Bool` and `Unit`. The standard prelude selects addition, multiplication and equality syntax and `Int` evidence. A module can opt out. Standard operands evaluate left to right and integer arithmetic does not overflow. | [Prelude](../../spec/name-resolution.md#standard-library-prelude), [typing](../../spec/static-semantics.md#primitive-operations), [execution](../../spec/dynamic-semantics.md#primitive-operations); [DN-0068](../design/DN-0068-standard-library-prelude.md). | [Prelude tests](../../tests/prelude.rs), [integer tests](../../tests/integer.rs). |
| Functions: equational and operational definitions, anonymous functions, curried application and lexical closures. | [Function presentations](../../spec/syntax.md#global-function-presentations), [application](../../spec/dynamic-semantics.md#application); [DN-0005](../design/DN-0005-surface-function-definitions.md). | [Functions](../../tests/functions.rs), [semantic cases](../../tests/semantics.rs). |
| Algebraic Trace and Dimension indices with bounded normalization and inference. Hole inspection can report residual index equations. | [Algebraic indices](../../spec/static-semantics.md#algebraic-indices), [DN-0074](../design/DN-0074-algebraic-indices-laws-and-program-calculation.md). | [Index regressions](../../tests/algebraic_indices.rs), [connected Plan case](../tasks/TASK-0092-late-stage-0-delivery.md#main-qualification). |
| First-order propositions with explicit `forall`, total operation parameters, laws bound to exact selected interface evidence, and callable preconditions and normal-return postconditions. Checked provenance records assumptions for reuse and strict admission. | [Propositions and laws](../../spec/static-semantics.md#propositions-and-laws), [callable contracts](../../spec/static-semantics.md#callable-contracts), [contract erasure](../../spec/dynamic-semantics.md#contract-erasure-and-observations). | [Module CLI tests](../../tests/module_cli.rs), [connected qualification](../tasks/TASK-0092-late-stage-0-delivery.md#main-qualification), [known checker issues](../tools/ash.md#known-checker-issue-with-opaque-logical-sorts). |
| Sequential bindings and lexical shadowing, including typed local bindings and blocks. | [Blocks](../../spec/static-semantics.md#blocks), [local scope](../../spec/name-resolution.md#local-scope); [DN-0006](../design/DN-0006-initial-type-system.md). | [Bindings](../../tests/bindings.rs), [resolution](../../tests/resolution.rs). |
| Global and explicit local recursion, including checked recursive groups. Guarded cyclic data has finite observation. | [Recursive groups](../../spec/static-semantics.md#recursive-block-groups), [execution](../../spec/dynamic-semantics.md#recursive-bindings), [observation](../../spec/dynamic-semantics.md#observation); [DN-0008](../design/DN-0008-typed-core-and-elaboration.md). | [Recursion](../../tests/recursion.rs), [specification examples](../../tests/spec_examples.rs). |
| Rank-1 polymorphism, inference, explicit declaration parameters and ordinary monomorphic value positions. No first-class source schemes or polymorphic recursion. | [Inference and restrictions](../../spec/static-semantics.md#inference-and-rank-1-restrictions), [explicit Core operations](../../spec/elaboration.md#explicit-rank-1-operations); [rank-1 evidence](../design/mini-ash/rank-1-polymorphism/evidence.md). | [Polymorphism](../../tests/polymorphism.rs). |
| Structural tuples, nominal algebraic data, constructor values, typed patterns and exhaustive matches/equations. | [Data typing](../../spec/static-semantics.md#tuples-and-constructors), [coverage](../../spec/static-semantics.md#patterns-matches-and-coverage); [DN-0007](../design/DN-0007-data-and-pattern-typing.md). | [Data and ADTs](../../tests/data_and_adts.rs), [corpus](../../tests/corpus.rs). |
| Module `newtype`: distinct nominal identity over one representation, explicit construction/matching, and allocation-free erasure after validation. | [Type/constructor scope](../../spec/name-resolution.md#type-and-constructor-scope), [type erasure](../../spec/dynamic-semantics.md#type-instantiation-and-erasure); [module newtype evidence](../design/effect-ash/module-newtype-evidence.md). | [Module newtypes](../../tests/module_newtypes.rs). |
| Local `newtype`: lexical compile-time identity, escape rejection, and closures that retain values without exposing the local identity. No runtime-fresh nominal identity. | [Local nominal scope](../../spec/static-semantics.md#local-nominal-scope); [local newtype evidence](../design/effect-ash/local-newtype-evidence.md). | [Local newtypes](../../tests/local_newtypes.rs). |
| Passive modules: acyclic dependencies, rooted and relative imports, one canonical load per source, dependency-ordered checking and a closed entry `main`. No module initialization or runtime module objects. | [Module identity](../../spec/name-resolution.md#module-paths-and-identity), [globals/modules](../../spec/static-semantics.md#globals-and-modules); [DN-0022](../design/DN-0022-passive-static-modules.md). | [Loading](../../tests/module_loading.rs), [entry checking](../../tests/module_entry.rs), [module linking](../../tests/module_elaboration.rs). |
| Visibility and facades: public/private declarations, qualified and targeted imports, renaming, targeted re-exports, opaque types and hidden carriers. Defining identities survive import routes. | [Imports](../../spec/name-resolution.md#imports-and-namespaces), [visibility](../../spec/name-resolution.md#public-private-and-opaque-declarations); [DN-0022](../design/DN-0022-passive-static-modules.md). | [Module visibility](../../tests/module_visibility.rs), [library imports](../../tests/library_imports.rs). |
| Fixed kinds, including higher-kinded parameters and kind-correct bare or partial type applications. Ash does not infer function kinds from use. | [Kinds](../../spec/static-semantics.md#kinds-monotypes-and-schemes); [kind evidence](../design/lib-ash/kinds-evidence.md). | [Kinds](../../tests/kinds.rs), [kinded modules](../../tests/kind_modules.rs), [resource bounds](../../tests/kind_resources.rs). |
| Method-only interfaces, constrained rank-1 globals, anonymous implementations, prerequisites and explicit implementation import/re-export. Selected evidence lowers to ordinary functions. | [Interfaces](../../spec/static-semantics.md#interfaces-and-constrained-schemes), [implementations](../../spec/static-semantics.md#implementations), [evidence](../../spec/elaboration.md#interface-evidence-lowering); [DN-0023](../design/DN-0023-interfaces-and-implementations.md). | [Interfaces](../../tests/interfaces.rs), [selection](../../tests/interface_selection.rs), [interface modules](../../tests/interface_modules.rs). |
| Interface-level `implies` prerequisites. Complete applications expand to ordinary requirements, with shared coherent witnesses and declaration-cycle rejection. | [Static rules](../../spec/static-semantics.md#interfaces-and-constrained-schemes), [evidence lowering](../../spec/elaboration.md#interface-evidence-lowering); [DN-0069](../design/DN-0069-interface-level-prerequisites.md). | [Interface regressions](../../tests/interfaces.rs). |
| Explicit method-local type parameters: one authenticated method scheme can be instantiated at different types. | [Interfaces and constrained schemes](../../spec/static-semantics.md#interfaces-and-constrained-schemes); [method-parameter evidence](../design/lib-ash/method-parameters-evidence.md). | [Interface corpus](../../tests/interface_corpus.rs), [method resource bounds](../../tests/method_parameter_resources.rs). |
| Multi-parameter relational interfaces with one total forward determination edge, coherence checks and dependent-argument improvement. No associated-type projections or arbitrary dependency graphs. | [Constraint satisfaction](../../spec/static-semantics.md#constraint-satisfaction-and-checked-evidence); [relational-interface evidence](../design/lib-ash/relational-interfaces-evidence.md). | [Implementations](../../tests/implementations.rs), [selection](../../tests/interface_selection.rs), [summary authentication](../../tests/interface_generic_summary.rs). |
| Scoped exact interface evidence through lexical `with`, tied to an active local nominal. Supplied methods may capture earlier values; this is not local implementation search or proof evidence. | [Scoped exact evidence](../../spec/static-semantics.md#scoped-exact-evidence); [scoped evidence report](../design/effect-ash/scoped-evidence-evidence.md). | [Scoped evidence](../../tests/scoped_evidence.rs), [interactions](../../tests/scoped_evidence_interactions.rs). |
| Computation rows with authenticated primitive requirements, generic row tails, exact effect identities and checked row exclusions. Ordinary construction adds no allocation requirement. Source main may require admitted native symbols; exact native interpretation discharges them, leaving the linked outer row empty. | [Computation rows](../../spec/static-semantics.md#computation-types-and-effect-rows); [DN-0009](../design/DN-0009-effects-handlers-and-continuations.md). | [Foreign admission](../../tests/foreign_source_admission.rs), [qualified Core](../../tests/core_qualified_capture.rs). |
| Interface-backed effects, checked `perform` and `handle`, and fixed effectful callables across modules. Source-backed `@std` Tiers 1–4 supply `core`, `algebra`, `control`, `data`, `bytes`, `text`, `parse`, `codec`, `crypto`, `@std.effects.*` (`with`, `try`, `catch`, choice, search), and `@std.sys.*` with in-memory handlers and a Linux x86-64 POSIX adapter. | [Static rules](../../spec/static-semantics.md#local-interface-backed-requests-and-handlers), [elaboration](../../spec/elaboration.md#interface-backed-requests-and-fixed-callables), [standard library](../../libraries/README.md#standard-library-std). | [Continuation tests](../../tests/continuation_control.rs), [search fixtures](../../tests/fixtures/std-search), [Tier 1–4 suites](../../tests/std_tier4_posix.rs). |
| Source comments: `//` line comments (including `///` and `//!` doc comments) and nested `/* ... */` block comments (CP-0047). | [Lexical structure](../../spec/lexical-structure.md#tokens). | [Lexer tests](../../tests/lexer.rs), [std doc-comment coverage](../../tests/std_docs.rs). |
| Managed immutable `Bytes`, UTF-8 `String`, string literals and ordinary construction, access, equality and UTF-8 conversion functions. No native binding is needed for these operations. | [Primitive expressions](../../spec/static-semantics.md#primitive-expressions), [byte/string modules](../../spec/name-resolution.md#independent-byte-and-string-modules). | [Byte/string tests](../../tests/bytes_strings.rs), [string literals](../../tests/string_literals.rs), [packed Core](../../tests/packed_core.rs). |
| Ordinary managed construction of tuples, nominals, closure and evidence environments, recursive graphs, Bytes, String and unbounded integer backing. Actual fields and captures retain their dependencies; supported evaluation/observation ownership keeps result backing valid after evaluation. | [Static semantics](../../spec/static-semantics.md), [execution](../../spec/dynamic-semantics.md), [lowering](../../spec/elaboration.md). | [Construction runtime](../../tests/region_scope_runtime.rs), [managed/native storage](../../tests/region_native_storage.rs), [packed values](../../tests/packed_core.rs). |
| Canonical byte codec for Work/Ack frames, without a worker runtime or application completion guarantee. | [Codec](../../libraries/network_codec.ash). | [Codec cases](../../tests/network_codec.rs). |
| Unbounded base-256 integer split with managed quotient, pair and result-envelope backing. | [Integer API](../../spec/name-resolution.md#compiler-owned-integer-module), [execution](../../spec/dynamic-semantics.md#primitive-operations). | [Integer split](../../tests/integer_split.rs), [managed storage stages](../../tests/region_native_storage.rs). |
| Canonical fixed-width scalars, explicit conversions, named integer operations, an aborting checked I32 expression boundary, and by-value C scalar slots on GNU/Linux x86-64. Contextual decimal literals use the expected F32 or F64 width. The Linux math library exposes per-operation floating-point status and imported division notation. | [Machine scalars](../../spec/static-semantics.md#machine-scalars), [Linux math bindings](../../libraries/README.md). | [Machine numerics](../../tests/machine_numerics.rs). |
| Passive foreign symbols and canonical opaque Address with pure null/equality, readonly synchronous `Bytes` arguments, `Bytes` slice results (CP-0046), actual C void, canonical machine scalars, and flat Address-pair replies with prepared managed result storage. Each symbol has an exact primitive requirement and synchronous native binding. Module-authored checks and cleanup supply policy. Raw Address adds no ownership, memory-access or resource escape authority. | [Foreign declarations](../../spec/static-semantics.md#source-foreign-declarations), [execution](../../spec/dynamic-semantics.md#native-symbol-execution), [TASK-0095](../tasks/TASK-0095-foreign-bytes-results.md). | [Slim FFI](../../tests/ffi_slim.rs), [source admission](../../tests/foreign_source_admission.rs), [Bytes results](../../tests/foreign_bytes_results.rs), [native host cases](../../tests/program_build_native.rs). |

## Compiler and execution tools

These are implemented engineering capabilities. Their references are accepted
decisions, tool documentation and source, rather than additional source-language
semantics.

| Feature and implemented boundary | Governing reference | Implementation evidence |
| --- | --- | --- |
| One modular pipeline, with separate parsing, resolution, checking, linking, Core validation and evaluation boundaries. Failures retain their owning stage. | [AD-0005](../decisions/AD-0005-parser-architecture.md), [AD-0006](../decisions/AD-0006-front-end-semantic-boundaries.md), [validation boundary](../../spec/elaboration.md#validation-boundary). | [Driver](../../src/driver.rs), [architecture checks](../../tests/architecture.rs). |
| Typed Pure and Effect Core dialects, explicit evidence/type operations, independently checked transformed Core and ordered resolved-global binder authority. | [AD-0007](../decisions/AD-0007-typed-core-dialects.md), [AD-0009](../decisions/AD-0009-ordered-resolved-global-binder-authority.md); [DN-0008](../design/DN-0008-typed-core-and-elaboration.md). | [Core validation](../../tests/core_validation.rs), [interface validation](../../tests/interface_validation.rs), [validator](../../src/core/validate.rs), [transforms](../../src/core/transform.rs). |
| Explicit evaluator machine with ordered frames and owned completion state, bounded work, fallible allocation and iterative disposal. | [AD-0008](../decisions/AD-0008-explicit-evaluator-machine.md), [dynamic semantics](../../spec/dynamic-semantics.md). | [Machine](../../src/eval/machine.rs), [runtime diagnostics](../../tests/runtime_diagnostics.rs), [effect milestone review](../design/effect-ash/milestone-closure-evidence.md). |
| CLI execution (`ash <entry>`, `ash run`), checking (`ash check`), linking (`ash link`), suite testing (`ash test`), host diagnostics (`ash doctor`), versioning (`ash --version`), minimal `Ash.toml` manifests, and pinned release toolchain installation (`cargo xtask install-stage0`). | [AD-0023](../decisions/AD-0023-stage-0-baseline-and-cli-services.md), [`ash` tool guide](../tools/ash.md). | [CLI](../../tests/cli.rs), [module CLI](../../tests/module_cli.rs), [Stage-1 CLI services](../../tests/stage1_cli_services.rs), [public driver](../../src/driver.rs). |
| Differential testing oracle and corpus runner (`ash-diff`) comparing Stage-0 against candidate compilers across `lex`, `parse`, and `run` with version/commit/fingerprint identity. | [Differential testing](../tools/differential-testing.md), [AD-0023](../decisions/AD-0023-stage-0-baseline-and-cli-services.md). | [Stage-1 diff suite](../../tests/stage1_diff.rs), [`ash-diff`](../../src/bin/ash-diff.rs). |
| CLI and stdio MCP share revision-bound hole inspection, bounded concurrent candidate checks with input-order selection, and exact replay through ordinary checking and independent Core validation. | [AD-0021](../decisions/AD-0021-revision-bound-compiler-services.md), [compiler services](../tools/ash.md#revision-bound-compiler-services). | [Service regressions](../../tests/revision_services.rs), [MCP Inspector qualification](../tasks/TASK-0092-late-stage-0-delivery.md#main-qualification). |
| Explicit fixture and property execution through a validated entry. The property runner records the seed before the first case, retains typed failures, supports seeded and concrete replay, and checks current policy and executable inputs before result reuse. | [AD-0022](../decisions/AD-0022-on-demand-property-testing.md), [property manifests](../tools/ash.md#property-manifests). | [Service regressions](../../tests/revision_services.rs), [paired qualification](../tasks/TASK-0092-late-stage-0-delivery.md#main-qualification). |
| Structured diagnostics, causal source labels, human/short/JSON presentation and English/Bulgarian localization. | [AD-0010](../decisions/AD-0010-human-diagnostic-presentation-and-localization.md), [diagnostic options](../tools/ash.md#diagnostic-formats-and-locales). | [Presentation](../../tests/diagnostic_presentation.rs), [JSON](../../tests/diagnostic_json.rs), [catalogues](../../tests/diagnostic_catalogues.rs). |
| Generated whole-program Rust hosts with typed bridges, explicit static/shared inputs and runtime reconstruction of trusted compiler-validated Core. No stable Core wire format or implicit native compilation during ordinary run. | [AD-0013](../decisions/AD-0013-generated-native-bridges-and-program-builds.md), [build guide](../tools/ash.md#building-an-executable). | [Native hosts](../../tests/program_build_native.rs), [program builds](../../tests/program_build.rs), [normal preparation](../../tests/foreign_native_program_preparation.rs). |
| Opt-in standalone LLVM builds for independently validated executable Pure and Effect Core on x86-64 GNU. Executables link generated objects with platform startup and declared native inputs. | [AD-0018](../decisions/AD-0018-standalone-llvm-builds.md), [standalone build guide](../tools/ash.md#standalone-llvm-builds). | [Linked tests](../../tests/program_build_standalone.rs), [retained verification](../tasks/TASK-0077-standalone-llvm-builds.md#retained-integration). |
| Cumulative input-derived compiler, rewrite, preparation and startup work allowances, paid sizing, overflow/exhaustion checks and separate depth limits. An allowance is no universal complexity or native correctness guarantee. | [AD-0013 gas policy](../decisions/AD-0013-generated-native-bridges-and-program-builds.md#native-preparation-and-startup-gas), [failure/work rules](../../spec/static-semantics.md#failure-ownership-and-constraint-resources). | [Work reporting](../../tests/compiler_work_reporting.rs), [preparation regressions](../../tests/foreign_native_program_preparation.rs). |
| Root Cargo workspace containing the compiler and verification tooling. Native calls reside in explicitly generated linked hosts. | [Dependency policy](dependencies.md), [generated builds](../decisions/AD-0013-generated-native-bridges-and-program-builds.md). | [Workspace](../../Cargo.toml), [bridge generation](../../src/build/bridge.rs), [verification tool](../../xtask/src/main.rs). |

## Foreign boundary and historical evidence

The [supported mapping](../../spec/static-semantics.md#source-foreign-declarations)
includes whole `Unit` as no C arguments or an actual C void result,
Address-like pointers, flat pairs of Address-like results, and flat argument
tuples of admitted slots in source order. Unscoped symbols with an empty phase contract can take readonly `Bytes`
pointers, return `Bytes` via a two-word C slice `{ const uint8_t *ptr; size_t len; }`
copied synchronously into managed `Bytes`, and pass or return canonical machine
scalars by value, including `F32` and `F64` as C `float` and `double`. For
`Bytes` arguments, managed backing is held through the synchronous call, without
hidden length, NUL or encoding. Native code must not mutate or free managed
backing. A retained or returned pointer requires the module to keep the original
`Bytes` alive for later use; `Address` does not infer that relation.

The direct SQLite version/source-id getter canary checks non-null and repeat
pointer equality. It does not read text or establish full SQLite coverage.
Mathematical `Int` slots, out-pointers, callbacks, variadics, general structs by
value, nested tuples and Address-to-Bytes/String or arbitrary memory-read/write
operations remain unsupported. Ordinary functions express binding policy;
foreign behavior remains assumed rather than ensured.

[DN-0036](../design/DN-0036-foreign-library-and-memory-provider-experiments.md)
and its pinned evidence preserve earlier provider, SQLite and Arena experiments.
Those experiments do not establish current product APIs. Their native owner,
status, window, host, quarantine, codec and manifest/adapter execution routes are
retired. Ordinary captures, exact rows and general compiler validation remain product
mechanisms. Legacy resource providers and implicit control are retired. No current full SQLite, arena
storage or compiler-managed foreign resource lifecycle is claimed.

## Execution support

| Execution path | Supported features | Current limitation |
| --- | --- | --- |
| Source interpreter | Ordinary managed values, typed continuations and exact native calls | Native calls need admitted host callbacks; the ordinary CLI does not build native bindings implicitly. |
| Evaluator host (default) | Typed C bridges and [checked Core image](../tools/ash.md#building-an-executable) | Exact signatures and supported image metadata. |
| Standalone LLVM | [`ash build --backend standalone`](../tools/ash.md#standalone-llvm-builds) | x86-64 GNU and the qualified LLVM toolchain. |

Hosted LLVM is retired. The [retirement decision](../decisions/AD-0018-standalone-llvm-builds.md#hosted-llvm-retirement)
preserves the evaluator as the default build.

Legacy effects, implicit handlers, cells, allocation providers, cleanup, Store,
hooks and pinned workers are retired. The lexical-region finite model remains
[historical evidence](../design/DN-0054-base-lexical-region-memory-contracts.md).
Ordinary permissions, Scope, support, Names, phase contracts and native authority
remain checked.

## Not implemented

General source borrowing, usage/lifetime-based automatic placement, region
ownership transfer and moving collection,
general cancellation and automatic checkpoint insertion are not implemented.
Neither are full SQLite bindings, richer ABI mappings, protected or isolated
foreign execution, ambient floating-point environment controls, richer
filesystem/serialization pipelines beyond `@std.sys` and `@std.codec`,
selectable runtime services, interactive native execution,
source proof terms, general associated projections, existential
packaging or first-class polymorphic source values.

## Verification

The source language remains rank-1. Explicit continuation protocols follow the
permissions of their actual captured values; implicit stack capture and cloning
are not implemented. The retained Float prototype and finite proof models are experiments,
not additional source features.

Examples and regression references must match the connected implementation.
The [normal verification guide](verification.md), final-head independent review
and transition acceptance remain separate requirements. Neither this inventory,
a larger work allowance nor historical native receipts completes them. Finite
native observations establish only the exercised calls and ordinary invariants;
they do not certify a native binary, foreign lifetimes or complete compiler
correctness.
