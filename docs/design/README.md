# Design notes

Design notes record accepted designs, alternatives, experiments and unimplemented
extensions. An `accepted` note identifies its accepted scope and implementation
status. The specification defines current language rules; architectural decisions
define accepted non-language choices. A note may also govern a bounded prototype
whose results remain experimental evidence.

Use [the template](template.md), allocate the next `DN-NNNN` ID, and link related artifacts. When a non-language choice converges, record it in an architectural decision. When a language-semantic change becomes concrete, write a change proposal.

## Accepted and implemented designs

The [ffi-ash closure report](ffi-ash/closure.md) records the historical tagged
checkpoint, its execution support and verification method.

| Note | Accepted and implemented scope | Not implemented or retired |
| --- | --- | --- |
| [DN-0037](DN-0037-ash-authored-foreign-library-interfaces.md) | Passive pointer/void FFI, readonly synchronous Bytes and generated evaluator hosts | Full SQLite and richer ABI mappings are not implemented; earlier foreign owner/provider routes are retired. |
| [DN-0066](DN-0066-c-machine-numerics.md) | Canonical machine scalars, C scalar slots, contextual `F32`/`F64` literals and per-operation float status | Ambient floating-point environment control and the broader numerical design remain open. |
| [DN-0069](DN-0069-interface-level-prerequisites.md) | Ordinary interface prerequisites through `implies`, alongside the existing determination rule | The accepted scope covers ordinary interface constraints. |
| [DN-0077](DN-0077-standalone-llvm-core-parity.md) | Standalone LLVM on x86-64 GNU under [AD-0018](../decisions/AD-0018-standalone-llvm-builds.md) | Hosted LLVM is retired. Interactive native execution and selectable runtime services remain design work. |

[DN-0055](DN-0055-algebra-of-regions-lifetimes-and-ownership.md) retains the
broader, unimplemented ownership algebra. [DN-0057](DN-0057-checked-ffi-module-boundaries.md)
records the superseded checked-host programme. [DN-0051](DN-0051-userspace-concurrency-and-scheduling.md)
retains the wider scheduling study. The earlier
[generic cells](DN-0053-scoped-generic-cells-without-native-owners.md),
[lexical regions](DN-0054-base-lexical-region-memory-contracts.md),
[Store and scheduling](DN-0056-scoped-continuation-retention-and-library-scheduling.md),
and [pinned workers](DN-0058-pinned-worker-host-and-channel.md) retain historical
design evidence. The [TASK-0065 checkpoint](../tasks/TASK-0065-effects-through-ordinary-interface-composition.md#retained-integration-and-acceptance-2026-11-21)
records the ordinary foundation and legacy removal.

Native storage, access, and packed data shapes are explored in
[DN-0049](DN-0049-native-storage-access-and-packed-data-shapes.md).
[DN-0052](DN-0052-diag-ash-case-studies-and-teaching.md) proposes teaching studies
for its pinned historical Diag Ash checkpoint; it does not describe current Ash.

## Implementation and evidence boundaries

Use explicit implementation status for each scope:

- **Implemented** means a specified product slice, or an accepted architectural
  choice present in the implementation. It does not accept the rest of a note.
- **Experimental** means a bounded prototype, formal model, or comparison with
  stated assumptions. Retention on `main` does not make it product semantics.
- **Not implemented** means the feature is absent from current Main.
- **Retired** means an earlier implementation is absent from current Main.
- **Superseded** means an earlier design or assignment has been replaced.

The [specification](../../spec/README.md) owns language truth; accepted
[decisions](../decisions/README.md) own non-language architecture. The
[feature inventory](../project/implemented-features.md) describes product
boundaries and distinguishes historical experimental evidence, while the [trajectory](../trajectory.md)
records milestone maturity. The following summary identifies scope rather
than assigning new artifact statuses or authorizing work. Detailed evidence
and exclusions remain at their linked owners.

| Notes | Implemented or retained evidence | Not implemented and other limits |
| --- | --- | --- |
| DN-0001–0003: foundations, Core, parser | Accepted implementation, parser, front-end, Core, and evaluator choices are recorded in the [decisions](../decisions/README.md). | Broader foundation goals and unselected representation alternatives remain informative. |
| DN-0005–0008: functions, typing, data, elaboration | Functions, rank-1 typing, tuples, nominal ADTs, patterns, and typed Core are specified. [Mini-Ash closure](mini-ash/closure.md) retains the bounded result. | Record forms and other unselected candidates are not current Ash. |
| DN-0009–0013: effects, identities, composition, hooks, protocols | The [Effect Ash closure](effect-ash/milestone-closure-evidence.md) records the historical milestone. Current effects and handlers follow [DN-0070](DN-0070-interface-backed-effects-and-handlers.md) and the [specification](../../spec/static-semantics.md#local-interface-backed-requests-and-handlers). | Legacy implicit control, hooks and fixed-worker APIs are retired. General protocols, dynamic composition and multi-shot source continuations remain open. |
| DN-0014: finite kinds and promotion | Current fixed higher kinds are distinct from this proposal. | Nominal finite kinds and datatype promotion are not implemented. |
| DN-0015–0016, DN-0020: corpus and milestones | Mini-Ash and Modular Ash are complete; their [closure reports](modular-ash/closure.md) and tags retain evidence. | Historical milestone grammar is not a selectable current dialect. |
| DN-0017–0018: storage and runtime-established evidence | Current resources supply scoped dependency and completion checks. | General storage policies, ownership transfer, and runtime-established proof evidence remain exploratory. |
| DN-0019: primitive feature composition | A separate [Float prototype and comparison](DN-0019-primitive-feature-composition.md#retained-experiment) retain maintenance findings. | The prototype is historical. [DN-0066](DN-0066-c-machine-numerics.md) records the later machine numerics design. |
| DN-0022–0023: modules and interfaces | Passive modules and method-only interfaces are implemented; [Modular Ash closure](modular-ash/closure.md) retains evidence. | Runtime module loading and interface lookup are not supplied by these increments. |
| DN-0024: executable learning | [Migration evidence](migration-repair-evidence.md) records concrete compiler repairs and source outcomes. | The external learning programme is outlined; its adoption belongs to the external project. |
| DN-0025: libraries and packages | Four bounded library increments are complete, with the final [relational-interface evidence](lib-ash/relational-interfaces-evidence.md). | Package resolution, persistent compiled modules, and separate object linking remain exploratory. |
| DN-0026–0028: Effect Ash programme | The selected milestone is [complete and integrated](effect-ash/milestone-closure-evidence.md). | General foreign acquisition, suspension and concurrency were excluded from that historical checkpoint. The later Store and fixed-worker APIs are retired. |
| DN-0029: diagnostics | [AD-0010](../decisions/AD-0010-human-diagnostic-presentation-and-localization.md) and the [tool guide](../tools/ash.md) record implemented human/localized and JSON output. | Editor protocols and interactive correction remain excluded from that checkpoint. |
| DN-0030: compiler macros and hooks | Expression, declaration and derive macros are implemented under [DN-0062](DN-0062-hygienic-surface-macros.md) and the [specification](../../spec/syntax-expansion.md). | Compiler-phase hooks, staged handlers, registration/selection, and specialized kernels remain exploratory. |
| DN-0031–0032: resource composition | Concept maps and [bounded algebraic derivations](DN-0032-algebra-of-scoped-resource-composition.md) relate candidates to current sequencing and scopes. | General contextual provision, composition laws, and combined soundness remain open. |
| DN-0033–0034: direct effects and verification | The [one-shot formalization](direct-effects/one-shot/README.md#current-proof-status) establishes stated annotated-model admission, preservation, progress, and bounded execution results. | It is not a complete Ash compiler-correctness proof. Core alignment evidence remains branch-local and incomplete. |
| DN-0035: regions and verified providers | Current resource dependency rules and historical scalar Arena experiments supply distinct evidence. | Arena experiments establish no current storage API. DN-0054 records completed M2 lexical region storage and fixed allocator pairs, now retired for ordinary managed construction. General borrowing, alternative ownership and native provider verification are not implemented. |
| DN-0036: foreign/provider experiments | The [earlier delivery record](provider-experiments/main-delivery-2026-10-08/README.md) preserves its pinned SQLite/scalar Arena observations. The experimental provider/owner execution routes are retired from the smaller foreign boundary. | Retention was not product adoption. Historical results supply no current lifecycle/storage API or wider borrowing/graph support. |
| DN-0037: Ash-authored foreign interfaces | The [foreign boundary](../../spec/static-semantics.md#source-foreign-declarations) uses passive symbols, opaque Address, readonly synchronous Bytes pointers, void and flat pointer-pair replies. DN-0066 adds canonical by-value scalar slots on x86-64 GNU. | Out-pointers, general structs by value, foreign text readback, arbitrary memory access and full SQLite remain gaps. |
| [DN-0038](DN-0038-resource-properties-and-mutable-variable-usage.md) | Historical scoped cells distinguished reusable access from scope-owned release. | General linear/unique usage, borrowing, disposal permissions, and mutable syntax remain candidates. |
| DN-0039–0041: files, Float, serialization | [Machine scalars](../../spec/static-semantics.md#machine-scalars) and the [Linux float status library](../../libraries/README.md#floating-point-status-on-linux-x86-64) supply a bounded floating-point slice. | Filesystem contracts, broader numerical contracts, ambient float environment control and serialization APIs remain open. |
| DN-0042–0043: native/data direction and shorter syntax | Synthesis and syntax comparisons reuse existing checked forms. | The summaries add no implementation; shorter forms need parsing, elaboration, and equivalence evidence. |
| DN-0044–0046: runtime services, native execution, agent tooling | Standalone AOT builds are implemented under [AD-0018](../decisions/AD-0018-standalone-llvm-builds.md). | Selectable runtime services, interactive native execution, LSP, and the agent semantic interface remain design work. |
| DN-0047: ECS and heterogeneous stores | [Checked source fragments](DN-0047-ecs-and-open-heterogeneous-stores.md#evidence-and-experiments) validate limited current-language encodings. | No ECS implementation or measured performance follows; open stores and existential packaging remain candidates. |
| DN-0048: parallel kernels | Current Pure Core and strict evaluation supply reference obligations. | Kernel extraction, a kernel IR, interaction-net translation, and SIMD/GPU lowering are not implemented by this note. |

## Current notes

### Late Stage-0 readiness

- [DN-0080: Late Stage-0 readiness](DN-0080-late-stage-0-readiness.md)
  records the plan audit, the delivery target, and the connected acceptance
  cases qualified on `main`.
- [DN-0081: Stage-0 laws and contracts](DN-0081-stage-0-laws-and-contracts.md)
  explores a total specification fragment, bounded discharge, and assumption
  provenance across modules.
- [DN-0082: Source-hole snapshots and candidate checking](DN-0082-source-hole-snapshots-and-candidate-checking.md)
  extends current hole review with revision-bound inspection and trial results.
- [DN-0083: A stdio compiler harness](DN-0083-stdio-compiler-harness.md)
  proposes four compiler tools for use from existing clients.
- [DN-0084: Stage-0 qualification](DN-0084-stage-0-bootstrap-qualification.md)
  describes the qualification evidence for the Rust compiler and its tools.

### Standard library

- [DN-0085: Standard library abstractions](DN-0085-standard-library-abstractions.md)
  records which algebraic and functional interfaces Stage-1 can use in
  current Ash and where grammar, evidence, and laws limit their design.
- [DN-0086: Methodless interfaces](DN-0086-methodless-interfaces.md)
  explores marker evidence, law-only interfaces, and the binding between a
  law and the operation it describes.

### Foundations

- [DN-0001: Ash Reboot Foundations](DN-0001-reboot-foundations.md)

### Immediate architecture

- [DN-0002: Core Representation](DN-0002-core-representation.md)
- [DN-0003: Parser Architecture](DN-0003-parser-architecture.md)
- [DN-0019: Primitive Feature Composition](DN-0019-primitive-feature-composition.md)
  — transferable findings from the retained Float composition experiment.
- [DN-0015: Mini-Ash Phase](DN-0015-mini-ash-phase.md) — completed evaluation
  corpus, component experiments, and retained product increments.
- [DN-0016: First Mini-Ash Corpus Stratum](DN-0016-first-mini-ash-corpus.md) —
  shared evidence for the initial monomorphic functional nucleus.
- [DN-0020: Ash Dialect Milestones](DN-0020-ash-dialect-milestones.md) — retained
  Mini-Ash history, the completed passive-module and method-only interface
  increments, and the completed Modular Ash audit and closure checkpoint.
- [DN-0022: Passive Static Modules](DN-0022-passive-static-modules.md) —
  retained design exploration for the implemented declarations-only modules,
  rooted imports, visibility, opacity, generated export summaries, and
  single-program Core assembly.
- [DN-0023: Interfaces and Implementations](DN-0023-interfaces-and-implementations.md)
  — retained exploration for the completed method-only type-class-like
  interfaces, scoped implementations, constrained rank-1 schemes, and explicit
  Core evidence.
- [DN-0024: Executable Learning and Evidence Stream](DN-0024-executable-learning-and-evidence-stream.md)
  — a version-pinned external learning corpus, forward migration, and
  cooperative design-evidence flow.
- [DN-0025: Library and Package Milestones](DN-0025-library-and-package-milestones.md)
  — the completed `modular-ash` closure boundary, four completed bounded
  `lib-ash` increments retained by the import, kind, method-parameter, and
  relational-interface evidence reports, and later exploratory package-
  artifact work.
- [Explicit implementation import and re-export evidence](lib-ash/imports-evidence.md)
  — selector and facade behavior, identities, summaries, diagnostics,
  resources, linked authentication, Core locality, migration, and exclusions
  for the first `lib-ash` increment.
- [Migration repair evidence](migration-repair-evidence.md) — current-main
  reproduction, verified main integration and original-source outcomes.
- [Explicit kinds and higher-kinded parameter evidence](lib-ash/kinds-evidence.md)
  — fixed kinds, canonical application, inference and evidence preservation,
  body-free and linked authentication, Core authority, resources, migration,
  and exclusions for the second bounded `lib-ash` increment.
- [Method-local type-parameter evidence](lib-ash/method-parameters-evidence.md)
  — canonical method schemes, occurrence instantiation, rigid implementation
  checking, body-free and linked authentication, generated Core adapters,
  resources, migration, runtime erasure, and exclusions for the third bounded
  `lib-ash` increment.
- [Multi-parameter relational-interface evidence](lib-ash/relational-interfaces-evidence.md)
  — complete ordered applications, one total forward edge, method and
  requirement determinacy, implementation coherence, one-pass improvement,
  linked and Core authentication, exact resources, migration, runtime erasure,
  and downstream exclusions for the fourth bounded `lib-ash` increment.
- [Passive-module evidence](modular-ash/evidence.md) — implementation,
  resource, locality, historical-comparison, and verification evidence for the
  first Modular Ash increment.
- [Interface implementation evidence](modular-ash/interfaces-evidence.md) —
  implementation, diagnostic, resource, Core locality, runtime, and
  unspecialized trace evidence for the method-only interface increment.
- [Core and library equality evidence](modular-ash/core-library-evidence.md) —
  paired admission, typing, diagnostic, Core, evaluation, maintenance, and
  lifetime evidence for the final Modular Ash audit.
- [Modular Ash closure report](modular-ash/closure.md) — retained dialect,
  stage boundaries, simplification conclusions, resources, ownership,
  verification, and exclusions at the final checkpoint.
- [Mini-Ash closure report](mini-ash/closure.md) — retained dialect inventory,
  simplification audit, budgets, ownership boundaries, and exclusions.
- [Rank-1 integration evidence](mini-ash/rank-1-polymorphism/evidence.md) —
  cross-stage evidence for Mini-Ash's final semantic increment.

### Separate compilation

- [DN-0078: Verified Core Modules](DN-0078-verified-core-modules.md)
  records the accepted (not yet implemented) design for the shared Verified
  Module Summary, sectioned flat-table binary cache, module-local Core
  verification, fast-path linking, and later source-free Core distribution.
- [DN-0079: Compiled Native Modules](DN-0079-compiled-native-modules.md)
  records the accepted (not yet implemented) design for incremental standalone
  `.o` compilation, Native Binding Records, cached runtime slices, canonical
  ELF symbol mangling, and planned ABI extensions.

### Compiler transformations and backends

- [DN-0077: Standalone LLVM parity with Core and retirement of hosted LLVM](DN-0077-standalone-llvm-core-parity.md)
  defines the Core admission and execution parity target and the evidence
  used to qualify the retirement of hosted LLVM.
- [DN-0076: Core continuation resumption](DN-0076-core-continuation-resumption.md)
  sets the profiling and retention criteria for a bounded evaluator experiment
  on ordinary match resumption.
- [DN-0072: Stage-0 native executable requirements][stage-0]
  defines the Rust-free link boundary, post-Core lowering, and qualification.
- [DN-0071: Block lowering for calls, failures, and continuations](DN-0071-block-lowering-experiment.md)
  records the opt-in LLVM profile and follow-on slices, and defines a gate
  for tagged returns. It retains the fold, checked arithmetic, and handler
  experiments as evidence.
- [DN-0050: Native program gas estimates](DN-0050-native-program-gas-estimates.md)
  — calibration and prediction errors for the input-derived gas policies adopted
  in AD-0013; predecessor diagnostics remain scoped evidence, not full-port verification.
- [DN-0048: Pure Core Kernels and Parallel Lowering](DN-0048-pure-core-kernels-and-parallel-lowering.md)
  — Pure Core first, a typed Ash-owned kernel IR with strict completion,
  optional interaction-net dependencies and sharing, and SIMD/GPU lowering;
  exploratory contracts, law obligations and bounded comparison criteria.
- [DN-0045: Native Compilation and Interactive Execution](DN-0045-native-compilation-and-interactive-execution.md)
  — AOT and interactive paths, human and AI feedback needs, shared lowering,
  LLVM/MLIR/Cranelift alternatives, continuation representations and CPS;
  [AD-0018](../decisions/AD-0018-standalone-llvm-builds.md) governs the implemented
  standalone AOT path.
- [DN-0044: No Default Runtime](DN-0044-no-default-runtime.md)
  — working exploration of library-supplied services, compiler defaults,
  ordinary construction and storage lowering, constrained targets, and foreign
  callers; no ready design or accepted backend.
- [DN-0030: Typed Compiler Macros and Declarative Hooks](DN-0030-typed-compiler-macros-and-hooks.md)
  — work-in-progress exploration of typed compiler transformations,
  declarative phase hooks, registration scopes, unresolved selection policy,
  staged handlers and providers, and library-defined specialized kernels.

### Tooling and feedback

- [DN-0046: Agent Semantic Exploration and Feedback](DN-0046-agent-semantic-exploration-and-feedback.md)
  — an agent interface combining semantic navigation, search and executable
  probes alongside intended LSP support; depends on DN-0045's shared compiler
  and execution boundaries, without requiring completed optimizing AOT or JIT.

### Surface language, typing, and elaboration

- [DN-0070: Interface-backed effects and handlers](DN-0070-interface-backed-effects-and-handlers.md)
  — abstract effect declarations and library syntax for installing handlers.
- [DN-0069: Interface-level prerequisites](DN-0069-interface-level-prerequisites.md)
  — implemented `implies` prerequisites alongside the existing determination rule.
- [DN-0068: Standard library prelude](DN-0068-standard-library-prelude.md)
  — the accepted source of default integer syntax and evidence, with explicit
  import composition, macro hygiene, and a module-local opt-out.
- [DN-0066: C machine numerics](DN-0066-c-machine-numerics.md)
  — fixed-width scalars, checked integer arithmetic, C scalar calls and
  per-operation floating-point status.
- [DN-0063: Effects and Resources through Typed Interfaces](DN-0063-resources-through-typed-capabilities-and-handlers.md)
  — the shared design for ordinary CPS interfaces, lexical services, typed
  resource dependencies, access decomposition and completion. [CP-0032](../proposals/CP-0032-row-indexed-handler-contexts.md)
  follows this exploring design; syntax sugar and DX have a separate follow-up,
  and general usage remains a known gap.
- [DN-0062: Hygienic Surface Macros](DN-0062-hygienic-surface-macros.md)
  — a smaller surface and Core, Ash-authored DSLs, hygienic expansion,
  compiler interfaces and diagnostics. The accepted expression, declaration,
  and derive macro slices are implemented. The [TASK-0068 closeout](../tasks/TASK-0068-top-level-declaration-macros.md#main-integration-and-acceptance)
  records declaration and derive acceptance. Broader ideas remain exploratory.
- [DN-0061: Effects and Resources as the First Typed Slice](DN-0061-effects-and-resources-first-slice.md)
  — the first semantic slice and its opaque data and function boundaries; its
  shared foundation now follows DN-0063 and proposed CP-0032. The
  [syntax and DX follow-up](effects-resources/effect-interface-elaboration-proposal.md)
  is separate; the frozen worker delivery remains paused.
- [DN-0060: A Roadmap Concept for Typed Data and Control](DN-0060-typed-data-and-control-roadmap.md)
  — a proposed delivery method for semantic fragments, connecting logical
  control judgments and replacing shared analysis with typed evidence.
- [DN-0059: Compositional Contracts and Evidence](DN-0059-compositional-contracts-and-evidence.md)
  — successive replacement of behavioral reconstruction with explicit contracts;
  support and continuation composition, axiomatic laws, evidence and inference.
- [DN-0005: Surface Function Definitions](DN-0005-surface-function-definitions.md) — equational and operational function presentations and their elaboration.
- [DN-0006: Initial Type System](DN-0006-initial-type-system.md) — candidate first-nucleus kinds, types, polymorphism, inference, and unification.
- [DN-0007: Data and Pattern Typing](DN-0007-data-and-pattern-typing.md) — products, ADTs, visibility, patterns, irrefutability, and coverage.
- [DN-0008: Typed Core and Elaboration](DN-0008-typed-core-and-elaboration.md) — explicit typed Core, representation contracts, execution, and semantic policy seams.

### Effects and dynamic composition

- [DN-0064: A Logical Account of Ash Effects and Delimited Control](DN-0064-logical-account-of-ash-effects.md)
  — bounded effect and context derivations, executable handler observations,
  candidate logical accounts and their correspondence obligations.
- [Effects and resources redesign catalogue](effects-logic/redesign-catalogue-and-proof-plan.md)
  — current designs and worktrees, evidence limits, linear and affine captures,
  and proof obligations for one-shot, multi-shot and discardable control.
- [Common effects/resource typing judgments](effects-logic/common-typing-judgments.md)
  — candidate usage, capture, live-authority and early-close rules, worked
  derivations and current-check dispositions; general soundness remains open.
- [Explicit linear token evaluation](effects-logic/explicit-linear-token-evaluation.md)
  — checked sequential authority/completion protocol, exact demand algebra and
  control-policy traces, with source/native realization limits.
- [Qualified capture and fresh lexical authority](effects-logic/qualified-capture-and-fresh-authority.md)
  — selected bounded contracts, checked capture/action/frame models, Scope
  aliasing controls and the connected native realization boundary.
- [DN-0043: Shorter Surface Alternatives](DN-0043-shorter-surface-alternatives.md)
  — requests and mutable-resource access; a catalogue of scope, handler,
  function, evidence and type-notation alternatives with checked authority.
- [DN-0033: Direct Effects and Continuation Capabilities](DN-0033-direct-effects-and-continuation-capabilities.md)
  — direct operational calculus, ordered interpretation frames, ownership and
  continuation checks, mixed-handler derivations, and scoped async exploration.
- [DN-0032: Algebra of Scoped Resource Composition](DN-0032-algebra-of-scoped-resource-composition.md)
  — literature-based derivation of binding, resource/body composition,
  provider interpretation and conditional lifetime laws.
- [DN-0031: Resource Composition Concept Map](DN-0031-resource-composition-concept-map.md)
  — maintained concept, identity, implementation-coverage and overlap maps for
  the exploratory algebra of resources, effects, providers and handlers.
- [Milestone closure evidence](effect-ash/milestone-closure-evidence.md) —
  combined conformance, downstream-pressure and simplification audit; final
  merged-main verification passed after signed integration.
- [Narrow checked foreign-provider evidence](effect-ash/narrow-foreign-provider-evidence.md)
  — native allocation, checked access, scoped ownership, fail-stop resource
  reports, independent validation and verified local integration.
- [Reliable cleanup evidence](effect-ash/reliable-cleanup-evidence.md) —
  verified normal completion, owned abandonment, typed reporting and local
  integration of the complete cleanup contract.
- [Synchronous hook evidence](effect-ash/synchronous-hooks-evidence.md) —
  verified hook roots, registration, runtime composition and local integration
  of the complete hook contract.
- [Safe resource scope evidence](effect-ash/resource-scope-evidence.md) —
  cell ownership, dependency, activation, runtime and full verification
  evidence; the product checkpoint is complete and locally integrated with
  merged-checkout verification.
- [Scoped exact evidence](effect-ash/scoped-evidence-evidence.md) — verified
  pure relation, method/selection interactions, authentication and local merge.
- [Local `newtype` evidence](effect-ash/local-newtype-evidence.md) — lexical
  identity, escape, scope authentication, erasure, and exact resources for the
  local nominal checkpoint.
- [Resume-required effect kernel evidence](effect-ash/resume-required-effect-kernel-evidence.md)
  — retained source, Core, runtime, diagnostic, resource, and predecessor
  observations for the first effect kernel.
- [DN-0026: Effect Ash Resource-First Milestones](DN-0026-effect-ash-resource-first-milestones.md)
  — a partial-order decomposition through shared generative identity, scoped
  evidence, resources, synchronous hooks, foreign providers, suspension, and
  concurrency.
- [DN-0029: Human Diagnostic Presentation](DN-0029-human-diagnostic-presentation.md)
  — human-first source rendering, machine output, structured internal causes,
  and localized message catalogues.
- [DN-0027: Effect Ash Program Design](DN-0027-effect-ash-program-design.md) —
  the current informative closure boundary, causal checkpoint program,
  authority gates, implementation seams, and downstream extension pressures.
- [DN-0028: Effect Ash Milestone Plan](DN-0028-effect-ash-milestone-plan.md) —
  proposal-gated execution protocol, relative budget forecast, exact first
  proposal work, post-acceptance TDD skeleton, and later checkpoint gates.
- [Module `newtype` evidence](effect-ash/module-newtype-evidence.md) — retained
  cross-stage product evidence for the first bounded `effect-ash` input.
- [DN-0009: Effects, Handlers, and Continuations](DN-0009-effects-handlers-and-continuations.md) — effect APIs and rows, handler composition, and continuation contracts.
- [DN-0010: Identities and Resource Lifetimes](DN-0010-identities-and-resource-lifetimes.md) — static/runtime identity, ownership, withdrawal, and captured resources.
- [DN-0011: Modules, Providers, and Resolution](DN-0011-modules-providers-and-resolution.md) — passive modules and typed composition at static-link and runtime-load stages.
- [DN-0012: Coeffects and Hooks](DN-0012-coeffects-and-hooks.md) — typed handler hook points, subscription, composition, effects, and lifetime.

- [DN-0034: Verification Foundation for Ash Semantics and Implementation](DN-0034-one-shot-kernel-soundness-and-practicality.md)
  — one-shot and Core correspondence as a base for soundness and correctness,
  parallel development, tooling, and lightweight verification artifacts.

### Downstream type-system and resource exploration

- [DN-0102: Algebras as static values](DN-0102-algebras-as-static-values.md)
  compares ordinary library algebras, the extended Boom hierarchy, static
  values, index conversion, inference and singleton witnesses in a thought experiment.
- [DN-0101: Interpreted resource judgment and composition laws](DN-0101-interpreted-resource-judgment-and-composition-laws.md)
  formalizes exact context composition, world-relative validity and conditional
  computation laws, and tests them against the six foundations in DN-0100.
- [DN-0100: Resource and effect algebra as a foundation for verification](DN-0100-resource-and-effect-algebra-semantic-foundations.md)
  synthesizes the borrowing, concurrency, transaction and trust derivations
  and identifies their common algebraic and additional semantic foundations.
- [DN-0099: Mobile adversaries and proactive trust renewal](DN-0099-mobile-adversaries-and-proactive-trust-renewal.md)
  derives conditional agreement across certified renewal windows and examines
  recovery, credential refresh and historical trust.
- [DN-0098: Byzantine reconfiguration and trust](DN-0098-byzantine-reconfiguration-and-trust.md)
  derives conditional configuration handoff, cross-epoch quorum obligations
  and the historical trust requirements of changing membership.
- [DN-0097: Byzantine agreement and replication](DN-0097-byzantine-agreement-and-replication.md)
  derives conditional agreement from correct quorum intersection and durable
  locking, and examines trust-aware replication.
- [DN-0096: Consensus and replicated state machines](DN-0096-consensus-and-replicated-state-machines.md)
  derives conditional quorum agreement and replica state consistency, with
  a reproducible bounded protocol model.
- [DN-0095: Distributed transactions under partial failure](DN-0095-distributed-transactions-under-partial-failure.md)
  derives conditional atomic commit and isolation over durable participant
  responsibilities and examines recovery, agreement and progress.
- [DN-0094: Multi-resource transactions under weak memory](DN-0094-multi-resource-transactions-under-weak-memory.md)
  derives conditional transactional atomicity and serializability from
  retained participant guards and compares immutable version publication.
- [DN-0093: Concurrent mutation and memory coherence](DN-0093-concurrent-mutation-and-memory-coherence.md)
  derives ordinary race freedom from footprint compatibility and handoff,
  and explores coherent atomic access and composition.
- [DN-0092: Weak memory and resource composition](DN-0092-weak-memory-and-resource-composition.md)
  derives ordering and visibility obligations for synchronized publication,
  settlement and recovery.
- [DN-0091: Concurrent borrowing and synchronization](DN-0091-concurrent-borrowing-and-synchronization.md)
  compares synchronized provider commits, distributed completion accounting,
  and separate memory-visibility proof obligations.
- [DN-0090: Borrowing through the resource algebra](DN-0090-borrowing-through-resource-algebra.md)
  derives a bounded shared and exclusive loan protocol, including restoration
  of access and the remaining lifetime, provider and proof obligations.
- [DN-0089: Rattle resource semantics and verification](DN-0089-rattle-resource-semantics-and-verification.md)
  compares Rattle's ownership, resource logic, provider proofs, and verified
  compilation with Ash's developing theory of low-level and high-level programming.
- [DN-0075: Resource Guarantees from Use Cases][resource-guarantees]
  — memory, file, network, and UI cases that test compiler guarantees
  and the boundary with libraries and hosts.
- [DN-0074: Algebraic Indices, Laws, and Program Calculation][algebraic-indices]
  — bounded index theories, checked laws, contextual holes, and
  semantics-preserving rewrites.
- [DN-0073: Refinement Types and Local Entailment][local-entailment]
  — limited value predicates, per-query hypotheses, and optimizer reuse.
- [DN-0047: ECS and Open Heterogeneous Stores](DN-0047-ecs-and-open-heterogeneous-stores.md)
  — ECS as a stress case for typed immutable worlds, generic queries, static
  heterogeneous schemas, authenticated type-key composition, checked lookup
  and future existential packaging; theoretical costs without measurements.
- [DN-0042: Native Interaction and Efficient Data](DN-0042-native-interaction-and-efficient-data.md)
  — a summary connecting FFI, resources, regions, native use cases, numeric
  representations and data processing, with missing collection and SIMD
  concerns for planning and tracking.
- [DN-0041: Typed Serialization and Data Pipelines](DN-0041-typed-serialization-and-data-pipelines.md)
  — an Ash adaptation of Serde's architecture, first-class JSON/YAML/CSV/TOML/BSON
  contracts, owned and incremental processing, scoped storage and attributable
  type/runtime costs.
- [DN-0040: Floating-Point Semantics and Representation](DN-0040-floating-point-semantics-and-representation.md)
  — a minimal binary64 language direction, source/Core/operational obligations,
  numerical conversions and format contracts, with proposed representation-cost
  comparisons.
- [DN-0039: Files and Filesystem Resources](DN-0039-files-and-filesystem-resources.md)
  — scoped file access and filesystem authority, copying I/O, partial progress,
  fallible completion, host profiles and later arena/buffer integration.
- [DN-0038: Resource Properties and Mutable Variable Usage](DN-0038-resource-properties-and-mutable-variable-usage.md)
  — separate usage, uniqueness, access, lifetime, payload and completion
  properties; compare Rust-like regimes, semantics, Core, proofs, surface forms
  and memory/performance opportunities before choosing a design.
- [DN-0037: Ash-Authored Foreign-Library Interfaces](DN-0037-ash-authored-foreign-library-interfaces.md)
  — accepted pointer/void foreign calls, ordinary Ash binding policy and
  generated evaluator hosts; full SQLite and richer ABI mappings are not implemented.
- [DN-0036: Foreign Library and Memory Provider Experiments](DN-0036-foreign-library-and-memory-provider-experiments.md)
  — coordinated SQLite and scoped-arena experiments, type-checking contracts,
  surface syntax and Core semantics, a foreign-library authoring blueprint,
  tooling, and an adoption path into Ash and its standard library.
- [DN-0035: Region Memory Management and Verified Providers](DN-0035-region-memory-management-and-verified-providers.md)
  — historical lexical-region placement and provider designs, immutable sharing,
  provider-verification questions and a memory-management reference corpus.
- [DN-0013: Session and Resource Protocol Stress Tests](DN-0013-session-and-resource-protocol-stress-tests.md) — tests for protocol, multiplicity, continuation, and handler composition machinery.
- [DN-0014: Finite Kinds and Promotion](DN-0014-finite-kinds-and-promotion.md) — finite nominal static domains and restricted datatype promotion.
- [DN-0017: Resource Management and Storage Policy](DN-0017-resource-management-and-storage-policy.md) — deterministic cleanup, plural storage policies, transfer, sharing, and cost visibility.
- [DN-0018: Runtime-Established Static Evidence](DN-0018-runtime-established-static-evidence.md) — generative evidence for checked values and relationships, with possible place decomposition.

`DN-0005` through `DN-0014` adapt user-supplied explorations preserved in Git history at commit `abd793c`. Their placement here records useful design context; it does not add them to the development trajectory.

## Generic Cell follow-up

- [DN-0053: Scoped Generic Cells Without Native Owners](DN-0053-scoped-generic-cells-without-native-owners.md)
  records the retired generic-cell design and its historical
  [Main checkpoint evidence](generic-cell/evidence.md).
- [DN-0054: Base Lexical Region Memory Contracts](DN-0054-base-lexical-region-memory-contracts.md)
  records the completed M2 lexical-region design and finite model, now historical
  after ordinary managed construction retired Source region/allocation-provider selection
  and implicit allocation rows. Alternative ownership and reclamation
  extensions remain exploratory.

[stage-0]: DN-0072-stage-0-native-executable-requirements.md
[resource-guarantees]: DN-0075-resource-guarantees-from-use-cases.md
[algebraic-indices]: DN-0074-algebraic-indices-laws-and-program-calculation.md
[local-entailment]: DN-0073-refinement-types-and-local-entailment.md
