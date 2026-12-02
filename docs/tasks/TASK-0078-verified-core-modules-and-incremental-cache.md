# TASK-0078: Verified Core modules and incremental cache

- ID: `TASK-0078`
- Status: active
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
3. **Increment A3 — Sectioned binary container, fingerprints, `--cache-dir`, and budget calibration:**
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
- Implementation not yet started; Increment A1 is next.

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

None yet.

## Deviations

None yet.
