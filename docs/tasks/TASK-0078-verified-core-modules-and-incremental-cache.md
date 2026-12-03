# TASK-0078: Verified Core modules and incremental cache

- ID: `TASK-0078`
- Status: complete on `main`
- Related: [AD-0019](../decisions/AD-0019-verified-core-modules-and-incremental-cache.md),
  [DN-0078](../design/DN-0078-verified-core-modules.md),
  [AD-0007](../decisions/AD-0007-typed-core-dialects.md),
  [AD-0010](../decisions/AD-0010-human-diagnostic-presentation-and-localization.md),
  [AD-0013](../decisions/AD-0013-generated-native-bridges-and-program-builds.md),
  [TASK-0079](TASK-0079-incremental-standalone-native-modules.md)

> This task organizes work. It does not define Ash semantics.

## Dependencies

- Authorizing decision:
  [AD-0019](../decisions/AD-0019-verified-core-modules-and-incremental-cache.md).
- Existing Core validator (`src/core/validate.rs`), execution metadata
  derivation (`src/core/capture.rs`, `src/core/integer_calls.rs`,
  `src/core/lexical_slots.rs`), flat-table binary image codec
  (`src/build/image.rs`), and diagnostic presentation (`src/presentation.rs`).
- Connected consumer:
  [TASK-0079](TASK-0079-incremental-standalone-native-modules.md) consumes the
  shared `Verified Module Summary`, `semantic_hash`, external verified
  definition boundary, flat-table binary codec, and `--cache-dir` layout
  delivered here.

## Work

1. **Increment A1 — Canonical identities and source-optional diagnostics:**
   - Implement pre-package canonical module identity (`Builtin(logical_path)`,
     `Prelude`, `CanonicalPath(canonical_fs_path)`) mapped to graph-local
     `ModuleId`s at load time while preserving owning-root containment and
     deduplication checks in `src/module.rs`.
   - Define compact `SourceId`-independent declaration provenance coordinates
     `(canonical ModuleId, logical path, line:col start/end, byte range)`.
   - Update `src/presentation.rs` so `related` labels without a loaded
     `SourceFile` produce byte-identical `json`/`short` output and render
     `path:line:col` + localized label message without source-line gutters in
     `human` mode (with lazy disk reads on error when source exists).
2. **Increment A2 — Module-local Core validation and per-module `ExecutionMetadata`:**
   - Define the shared **Verified Module Summary** (including per-definition
     `@builtin.compiler.syntax` runtime-safety flags, verified direct-intrinsic
     forwarder aliases, and separate non-semantic provenance table; leaving
     `CaptureValueSummary` outside this increment).
   - Split `src/core/validate.rs` into producer-side module validation (with
     producer `SourceFile`, imported summaries, and external verified
     definitions) and summary-only link validation (`ImplId` routes, coherence,
     adapters, diamond identity agreement, runtime-reachable compiler-host
     exclusion, entry `NativeInterpret`).
   - Derive per-module `ExecutionMetadata` using module-local node offsets and
     published direct-intrinsic forwarder aliases so fast-path linking
     relocates tables without re-walking unchanged bodies while whole-program
     optimization can still load Core IR and re-derive fresh metadata.
3. **Increment A3 — Binary container, fingerprints, cache, and work budgets:**
   - Implement the sectioned flat-table binary container (`Header` + `Summary`,
     `Syntax`, `Provenance`, `CoreIR`, `ExecMeta`) extending
     `src/build/image.rs` (`unsafe_code = "forbid"`, iterative, pre-allocation
     budget-charged, SHA-256 section hashes).
   - Compute `semantic_hash` (excluding provenance), per-syntax-item
     `syntax_hash` (including procedural transformer helper closures), and
     `artifact_hash`.
   - Wire opt-in `--cache-dir <DIR>` / `ASH_CACHE_DIR` with content-addressed
     lock-free same-directory temp-to-rename publication, corrupt-entry
     quarantine/rebuild, and `@ash.prelude` caching.
   - Implement uniform resident-input work budgets
     (`max(FLOOR, k_phase * (S_M + B_imports))`, `k_decode * B_section`,
     `max(FLOOR, k_link * B_summaries)`), run diagnostic-ceiling measurements
     across the corpus, calibrate coefficients under `AD-0013`'s 25% reserve
     rule, and update `docs/tools/ash.md` for `--cache-dir` / `ASH_CACHE_DIR`.

## Progress

- Design accepted in [DN-0078](../design/DN-0078-verified-core-modules.md) and
  architecture locked in [AD-0019](../decisions/AD-0019-verified-core-modules-and-incremental-cache.md).
- Increment A1 completed:
  - Added pre-package `CanonicalModuleId` (`Builtin(String)`, `Prelude`,
    `CanonicalPath(PathBuf)`) with deterministic, self-delimiting canonical byte
    encoding (`write_canonical_bytes`/`canonical_bytes`), total ordering, and
    `ModuleGraph` lookup/deduplication in `src/module.rs` while preserving
    graph-local `ModuleId`s and owning-root containment checks.
  - Added `SourceId`-independent `DeclarationProvenance` coordinates in
    `src/source.rs` (with `DeclarationProvenance::from_source` and invariant
    checks) and optional provenance retention on `SourceLabel` in
    `src/diagnostic.rs`.
  - Updated `src/presentation.rs` for source-optional `related` labels with
    byte-identical `json`/`short` output, coordinate-only `human` rendering,
    and lazy disk fallback on error for `CanonicalPath` modules.
- Increment A2 completed:
  - Added the shared `VerifiedModuleSummary` and link-assembly types in
    `src/core/verified_module.rs` (canonical and local identities, nominals,
    newtypes, constructors, interfaces, implementations, authorization routes,
    effects, callable schemes, latent rows, captures, scope contracts,
    per-definition `@builtin.compiler.syntax` runtime-safety flags, verified
    `DirectIntrinsicAlias` records, imported premises, external assumptions,
    and a separate non-semantic `DeclarationProvenanceTable` excluded from the
    semantic payload; `CaptureValueSummary` and `ExecutionMetadata` stay
    outside the summary).
  - Split producer-side module-local Core validation into
    `src/core/validate/module_producer.rs` and `src/core/validate.rs`
    (`validate_effect_module`, `validate_pure_module`, and `_with_options`
    accepting `ExternalVerifiedDefinition`s and claimed direct intrinsics)
    against the producer `SourceFile` and direct imported summaries.
  - Derived per-module `ExecutionMetadata` (`capture`, `integer_calls`,
    `lexical_slots`) using module-local node offsets and published
    `DirectIntrinsicAlias` facts without peeking into dependency bodies, and
    implemented summary-only link validation (`validate_verified_link`) plus
    fast-path assembly (`link_verified_effect_modules`,
    `link_verified_pure_modules`, and `driver::compile_path_verified_modular`)
    usable by both the Core evaluator and `stage0` standalone lowering.
  - Verified Increment A2 with unit tests in `src/core/verified_module_tests.rs`
    (corpus equivalence across modules, facades, interfaces/higher-kinded/
    method-parameters/determination/implications/effects, newtypes, qualified
    values/scopes, generic capture, `@ash.prelude`/checked `I32`, foreign
    callables, and `stage0` standalone lowering; instrumented zero
    producer-body visits during importer checking and fast-path linking; Pure
    dialect validation; and negative tests for forged summaries, broken
    `ImplId` authorization routes, runtime-reachable `@builtin.compiler.syntax`
    calls vs. unreachable host definitions, false `DirectIntrinsicAlias`
    claims, and external verified definition type/effect-row mismatches), plus
    `corpus` and module/interface/effect/macro/core-validation integration
    suites, `cargo fmt --check`, `cargo clippy --locked --lib --tests -- -D warnings`,
    and `cargo doc --locked --no-deps --lib`.
  - Hardened Increment A2 after independent review: added `determination_positions`
    key slicing and public-export coherence checks; compacted dead `!runtime_safe`
    nodes, anchors, catalog entries, and `ExecutionMetadata` out of mixed modules
    while keeping the zero-walk fast path for all-`runtime_safe` modules;
    completed entry `main` / `NativeInterpret` validation (core-type equality,
    `AuthorityContract::is_identity`, native effect arity/operation/uniqueness,
    and `visit_type_structure_with_budget`); closed external-effect, re-export,
    and conflicting `extra_external_definitions` validation gaps; added bounds
    checks, budgeted loops, and `O(1)` provider-variable lookup; and expanded
    negative tests to cover determination-key overlap, diamond canonical-ID
    mismatch, `MethodId`/`ImplMethodId` adapter mismatch, forged transitive
    `runtime_safe`, invalid entry `main`/effects, and zero whole-program
    `execution_metadata` calls during fast-path linking.
- Increment A3 completed:
  - Canonicalized `VerifiedModuleSummary::compute_semantic_hash` (v2) to hash
    graph-order-independent `CanonicalModuleId`s and public semantic facts only
    (excluding `DeclarationProvenanceTable`, private bodies, internal call-graph
    edges, adapter references, and `ExecutionMetadata`), and switched
    `CheckedForeignSymbol` equality to structural `same_contract` equality with
    remapper-level contract interning across deserialized cached modules.
  - Implemented the sectioned flat-table binary container (`ASHVMOD\0`) in
    `src/core/module_container/` (`mod.rs`, `codec.rs`, `summary_codec.rs`,
    `syntax_codec.rs`, `core_codec.rs`) under `unsafe_code = "forbid"`, with
    iterative DAG decoding, pre-allocation `TypeWorkBudget` charges, SHA-256
    section checksums, canonical-to-local `ModuleId` remapping
    (`ModuleRemapper`), per-syntax-item `syntax_hash` (including procedural
    transformer transitive Core IR helper closures), `artifact_hash` over
    `CoreIR` + `ExecMeta`, and selective section reading (`Summary`, `Syntax`,
    `Provenance`, `CoreIR`, `ExecMeta`).
  - Added opt-in private incremental caching (`--cache-dir <DIR>` /
    `ASH_CACHE_DIR`) in `src/build/module_cache.rs`,
    `src/driver/incremental_cache.rs`, `src/driver.rs`, and `src/main.rs` with
    content-addressed lock-free same-directory temp-to-rename publication,
    `@ash.prelude` caching, corrupt/mismatched entry quarantine and source
    rebuild, strict source-absent prebuilt admission
    (`PrebuiltModuleProvider`, `compile_path_with_prebuilt_modules`), and
    side-effect-free defaults; updated `docs/tools/ash.md`, `locales/en-US.ftl`,
    and `locales/bg.ftl`.
  - Implemented and calibrated `AD-0019` resident-input work budgets in
    `src/compiler_work.rs` across 13 representative multi-module corpus entries
    (interfaces/implications, recursion-schemes, continuation-control,
    generic-capture, backtracking-graph, managed-construction, value-usage,
    surface-macros, `@std.search` + `@std.effects`, `stm`, `amb`) under
    `AD-0013`'s 25% reserve rule:
    - per-module checking: observed peak `16.993 units/byte` (`max_used = 61,093`,
      at `S_M + B_imports = 304`); calibrated `max(65_536, 10_000 * (S_M + B_imports))`
      (aligned with `AD-0013`'s `SourceChecking` coefficient `10_000`);
    - producer Core validation: observed peak `55.615 units/byte`
      (`max_used = 146,489`, at `S_M + B_imports = 2,634`); calibrated
      `max(65_536, 25_000 * (S_M + B_imports))` (aligned with `AD-0013`'s
      `IndependentCore` coefficient `25_000`);
    - untrusted section decoding: observed peak `1.211 units/byte`
      (`max_used = 17,205`, at `B_section = 459`, 25% reserve minimum `2`);
      calibrated `32 * B_section` (strictly linear, no floor);
    - summary-only fast-path linking: observed peak `0.104 units/byte`
      (`max_used = 6,568`, at `B_summaries = 22,059`, 25% reserve minimum `1`);
      calibrated `max(65_536, 64 * B_summaries)`.
  - Review hardening pass (following independent review of `7c3946c2`):
    - hashed full canonical semantic contracts (`binder`, `core_type`, `scheme`,
      `runtime_safe`, `is_implementation_method`, `foreign_constant`,
      `direct_intrinsic`) of hygienic private `owner_bindings.terms` targets and
      private implementation methods into `syntax_hash` without spans;
    - folded live transitive dependency `artifact_hash`es (sorted by
      `CanonicalModuleId`) into consumer cache keys for procedural transformers
      and templates with `template_escapes`, and sorted external helper binders
      by canonical `(module_id, local)` key;
    - added private cache quarantine-and-rebuild recovery across `Syntax`,
      `CoreIR`, and `ExecMeta` decodes (with retry guard), while preserving
      strict `PrebuiltModuleError::Corrupt` rejection for prebuilt containers;
    - added checked node+span weight tracking and budgeted iterative `Origin`
      cloning in `decode_origin_table`, `SectionDecoder::read_origin`, and
      `summary_codec`;
    - validated `ExecMeta` `Activation` slot/jump bounds and per-node slice
      lengths, `Summary` header-dialect/format-version agreement, acyclic DAG
      bounds in `ResolvedTypeProvenance`, strict `write_slot_key`, full
      `native_contract` parity in `semantic_hash`, and `contains_generators`
      rejection on decode;
    - validated full entry `main` contracts on cache hits via
      `VerifiedModuleSummary::definition_by_spelling("main")`, wired 2-pass
      `template_escapes` probing and verified-module-backed generator-adapter
      expansion for cached templates, preserved opaque/hidden nominal
      `constructor_count` in `CheckedModule::from_cached_summary`, and encoded
      `@builtin.compiler.syntax` `SyntaxOwnerBindings` into `SectionTag::Syntax`.
  - Container v2 records the complete private-cache lookup key. The reader
    checks the key before decoding Summary, and the stale-entry regression
    confirms that a misplaced container is discarded and rebuilt from source.
  - Container v3 retains checked quote sites in CoreIR and generator clauses in
    Syntax. The macro linker relocates the checked node IDs, and the incremental
    driver supplies their source and syntax owner for execution. The fresh
    consumer regression requires that the producer stays a cache hit.

## Acceptance evidence

Independent review of `caa9be87` against `9c38b196` found the following
obligations before integration. A1–A3 describe the implementation increments.
Whole-task acceptance covers the same-toolchain scope below.

- **Private cache input binding.** The regression on `caa9be87` returned `21`
  for source that returns `42`. After the v2 change, it observed quarantine
  and returned `42`. All 19 module-container tests passed.
- **Corpus parity.** The cold and warm CLI runs matched the uncached exit
  status and exact standard streams for the 17 valid and 25 invalid primary
  corpus cases. The executable verified-module corpus also showed warm hits
  with zero misses and matching values and types.
- **Quotation and generators.** Runtime guards survive cold and warm cache
  runs. The evaluator and standalone fixtures reject reached quotations and
  return `42` when a quotation stays unused. After a whitespace-only edit,
  `quote_roundtrip.ash` returns `42` and `early_nested.ash` returns `44`.
  The edited consumers recheck and the quoting producers skip checking.
  The generator fixtures return `310` and `1010` across an entry edit, and a
  same-width quote edit changes the nested result from `44` to `84`.
- **Mixed modules.** The producer now retains the runtime-reachable node set.
  The instrumented regression observed six body visits before the repair and
  zero on the warm link afterward. The warm program returned `42`.
- **Source-absent admission.** Replayed authored imports preserve owning-root
  checks. The regression admits the broad root and reports `module.path-escape`
  for the narrow root in either import order. It reads import coordinates only
  on failure and produces byte-identical JSON and short diagnostics with and
  without the producer source. Local producer verification issues the artifact
  used for source-absent reuse. Changing the file copy to a different valid
  container is rejected before Summary decoding. Admission checks the
  producer's dependency contracts and selected syntax inputs against the
  current graph. The rejecting quotation regression preserves exact JSON and
  short output and uses coordinate-only producer labels in human output.
  A failing generator step in a separate source-absent module preserves the
  actual callable's diagnostic origin.
  [TASK-0085](TASK-0085-independent-source-free-core-admission.md) tracks
  independent admission of distributed artifacts under
  [AD-0019](../decisions/AD-0019-verified-core-modules-and-incremental-cache.md).
- **Cache regression repairs.** `0ca4659c` preserves foreign library identity
  when a warm Core cache supplies a generated evaluator host. It also validates
  imported opaque `F32` and `F64` literals through their authenticated kind facts.
  Regression tests exercise warm evaluator startup and both literal widths in
  Core and standalone with caching disabled, cold, and warm.
- **Gate.** The focused run passed 31 module/container unit tests and two
  incremental CLI tests. The later quotation change passed 17 corpus tests
  and seven declaration quotation tests. The import-provenance change passed
  all 20 container tests and all 30 module-loading tests. The v3 candidate passed
  all 26 container tests. The workspace run exposed stale architecture
  inventory entries and small-stack regressions in the ordinary source path.
  The repaired inventory passed all 41 architecture tests, and the affected
  small-stack witnesses passed at their original 256 KiB limits. The fresh
  `cargo xtask verify` run on `92be7543` passed all seven stages with no reused
  results. Standalone quotation builds returned `42` with a cold cache, a warm
  cache, and a whitespace-edited consumer. The standalone runtime rejected a
  reached quotation and returned `42` when the quotation stayed unused.

## Verification

- Increment A1: existing diagnostic tests pass unchanged; new tests confirm
  source-absent `related` labels across `json`, `short`, and `human` formats
  and canonical identity deduplication across relative, symlink, and
  overlapping `--root` paths.
- Increment A2: full corpus equivalence between whole-program validation and
  module-local + fast-path link validation; instrumented test proves zero
  producer-body visits during importer checking and fast-path linking; negative
  tests reject forged summaries, bad `ImplId` routes, runtime-reachable
  compiler-host calls, and false direct-intrinsic forwarder claims.
- Increment A3: cold vs. warm equivalence including `@ash.prelude`; body-only
  and comment-only producer edits reuse dependent proofs without body visits;
  procedural-transformer helper edits invalidate only macro consumers;
  source-absent consumer admission tests pass; corrupt/truncated cache files
  recover cleanly; calibrated work-budget measurements recorded; full
  `cargo xtask verify` passes.

## Discoveries

- **Newtype constructor payload symmetry across facades:** Defining modules
  keep `ResolvedConstructor::payload == None` for newtypes (carrying the
  representation on `nominal.representation`), while `ExportedConstructor`
  copies the representation into the importer's checker-view
  `ResolvedConstructor::payload`. `VerifiedConstructorFact` normalizes newtype
  payloads to `None`, and module validation accepts either `None` or a payload
  matching `ext_nominal.representation`.
- **Imported lookup rows in `MethodEvidenceCatalog`:** Per-module catalogs carry
  imported `methods`, `implementation_owners`, and `domains` alongside local
  rows. Producer-side validation filters local-only arena/envelope checks to
  module-local rows and authenticates imported method rows against direct
  imported summaries.
- **External `Forall` type-variable kinds:** Polymorphic imported globals carry
  `Type::Forall` parameters whose `TypeVariableId`s originate in the defining
  module (including `Kind::Scope` parameters). Producer validation records
  those kinds from admitted `ExternalVerifiedDefinition` schemes and restricts
  exported external definitions to public bindings so un-remapped private
  generated ordinals cannot collide.
- **Local binder reservation on fast-path link relocation:** Relocating a
  `VerifiedCoreFragment` into a linked `CoreArena` requires reserving local
  expression binders (`resolved_binders`) in addition to top-level definition
  binders.
- **Pointer-keyed occurrence slots in `MethodEvidenceCatalog` and anchors:**
  `MethodEvidenceOccurrence::slot`, `MethodEvidenceConcreteSource::occurrence`,
  `MethodEvidenceExpectation::occurrence`, and `MethodEvidenceAnchor::occurrence`
  all carry `FinalOccurrenceOwner` / `EvidenceSlot` `storage_id()` addresses.
  Container encoding assigns deterministic wire slot indices across the catalog
  and its `defining_catalogs` before writing occurrences/anchors, and decoding
  remaps all four fields to freshly allocated `storage_id()`s while restoring
  binary-search sort invariants on `methods`, `implementation_owners` (with
  `MethodEvidenceExpectedRole::ImplementationOwner` index remapping), and
  `occurrences`.
- **Hygienic private bindings in imported syntax templates:** Exported syntax
  templates can hygienically expand to defining-module private functions or
  private implementation methods (e.g., `surface-macros/macros.ash` expanding
  `private_increment`). Incremental producer validation admits those exact
  hygiene-referenced private bindings via `ProducerValidationOptions::extra_external_definitions`
  from the reachable syntax owners' `VerifiedModuleSummary` and
  `SyntaxOwnerBindings` without exposing unrelated private bindings on non-macro
  imports.
- **Cached templates with `template_escapes`:** Declaration templates with
  `${ ... }` escapes lower through `DeclarationAdapter::Generators` (synthesizing
  an ephemeral caller-side `\0ash_generator_adapter` that calls the defining
  module's private escape adapters and `@builtin.compiler.syntax` helpers).
  Supporting cache hits for such templates requires preserving opaque/hidden
  nominal `constructor_count` in `CheckedModule::from_cached_summary`,
  encoding `@builtin.compiler.syntax`'s `SyntaxOwnerBindings` in
  `SectionTag::Syntax`, and producer-validating + linking the ephemeral adapter
  against decoded `VerifiedEffectModule`s.

## Deviations

None yet.
