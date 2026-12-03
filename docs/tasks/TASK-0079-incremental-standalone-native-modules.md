# TASK-0079: Incremental standalone native modules

- ID: `TASK-0079`
- Status: complete on `main`
- Related: [AD-0020](../decisions/AD-0020-incremental-standalone-native-modules.md),
  [AD-0019](../decisions/AD-0019-verified-core-modules-and-incremental-cache.md),
  [AD-0018](../decisions/AD-0018-standalone-llvm-builds.md),
  [DN-0077](../design/DN-0077-standalone-llvm-core-parity.md),
  [DN-0079](../design/DN-0079-compiled-native-modules.md),
  [TASK-0078](TASK-0078-verified-core-modules-and-incremental-cache.md)

> This task organizes work. It does not define Ash semantics.

## Dependencies

- Authorizing decision:
  [AD-0020](../decisions/AD-0020-incremental-standalone-native-modules.md).
- Increment B1 can begin independently on current standalone LLVM (`src/build/stage0/`
  and `src/build/host.rs`) once `--cache-dir` plumbing is agreed with
  [TASK-0078](TASK-0078-verified-core-modules-and-incremental-cache.md).
- Increment B2 depends on [TASK-0078](TASK-0078-verified-core-modules-and-incremental-cache.md)
  for canonical module identities, the shared `Verified Module Summary`,
  `semantic_hash`, external verified definitions in Core validation, the
  flat-table binary codec, and `--cache-dir` storage.

## Work

1. **Increment B1 — Toolchain-cached runtime archive (`libash_rt_<abi>.a`) and LLVM-only link-glue:**
   - Replace compile-time `#ifdef` output-mode switches in
     `src/build/stage0/runtime.c` with explicit entry/output hooks.
   - Split C and LLVM runtime helpers into per-slice `.o` members (`runtime.o`,
     `control.o`, `integer.o`, `packed.o`, `machine.o`, `render.o`,
     `native_binding.o`) compiled once per `(compiler_rev, target, abi_rev)`
     into a cached static archive `libash_rt_<abi>.a` (hidden visibility).
   - Emit only a minimal LLVM-only `ash-glue.o` per executable (`main` entry
     wiring and shared-provider setup) and preserve `-nostdlib -r` +
     `llvm-objcopy-21 --localize-hidden` before linking declared foreign
     providers.
2. **Increment B2 — Per-module `.o` scalar profile, sibling sidecar, and ELF admission:**
   - Implement canonical SHA-256 ELF mangling
     (`__ash_v<abi>_<role>_<hex_digest>[_<ascii_hint>]`).
   - Add per-module standalone lowering for the first scalar profile (`Unit`,
     `Bool`, machine scalars, function-only module groups, and type-directed
     flat scalar-tuple unpacking `2..=8`), exporting the uniform
     `(fast with ptr %env, __push)` pair with always-fallible `{ i1, <ret> }`
     returns and object-local internal helpers.
   - Emit untouched `.o` files paired with sibling flat-table binary Native
     Binding Records (`abi_hash`, required runtime slices, symbol map, `.o`
     SHA-256, Core `semantic_hash`/`artifact_hash`, transitive Ash and foreign
     dependencies).
   - Implement ELF symbol-table admission auditing (all declared exports
     defined, internal helpers localized, undefined externals strictly within
     `{shared Ash runtime ABI} ∪ {declared Ash dependencies} ∪ {declared
     transitive foreign libraries}`), multi-`.o` standalone linking, and clean
     rejection of native-only inputs on `--backend evaluator`.
   - Record phase timing measurements (checking, lowering, LLVM codegen, and
     linking) on the 1-provider + 2-callers benchmark.

Follow-on ABI profiles (inline 2-word closure headers, per-nominal `__show`
observer hooks, `void **modules` stateful module data globals, and polymorphic
evidence/handlers) will open as separate tasks after Increment B2 evidence is
accepted.

## Progress

- Design accepted in [DN-0079](../design/DN-0079-compiled-native-modules.md) and
  architecture locked in [AD-0020](../decisions/AD-0020-incremental-standalone-native-modules.md).
- B1 and B2 landed in `0e192108`. B2 uses the verified Core summaries and
  artifact hashes delivered by TASK-0078. The cache regression repairs landed
  in `0ca4659c`.

## Connected delivery

1. Verify the runtime archive, executable glue, and final symbol isolation
   through both native integration suites with their LLVM tests enabled.
2. Carry the verified module identity, summary, and artifact fingerprint from
   the incremental driver into standalone preparation. Lower eligible exports
   and direct imports against one typed scalar ABI. Check that the final
   executable calls the provider object for both shallow and explicit control.
3. Admit objects and their binding records together before relinking. Compare
   two callers before and after a provider body edit, with separate phase
   timings, Core parity, and negative admission cases.
4. Run `cargo xtask verify` on the integrated tree. Record evidence and leave
   review and retention gates pending until they occur.

## Verification

- Increment B1: full standalone parity suite (`program_build_standalone` and
  `program_build_native`) passes with zero C runtime compilation on warm
  builds; final link audit confirms `--localize-hidden` isolation.
- Increment B2: 1-provider + 2-callers tests verify:
  - pure-scalar-to-allocating/failing producer body replacement preserving
    `semantic_hash` and `abi_hash` without recompiling callers;
  - normal return, producer failure, >512-frame cross-module spill via
    `__push`, and cross-module `musttail` under one `AshInvocation` owner;
  - differential parity against companion `AD-0019` Core evaluation;
  - negative rejections for `.o` hash mismatch, incompatible ABI revision, ELF
    audit failure (unexpected global or undeclared external), symbol
    interposition, missing runtime slice or transitive foreign dependency,
    failed dependency premise, and native-only inputs on `--backend evaluator`;
    and
  - clean `cargo xtask verify` across the workspace.

## Local evidence

- The [warm native parity runner](../../tools/verify_warm_native.py) passed both
  full suites with Ubuntu Clang 21.1.8 on x86-64 GNU. All 26 standalone tests
  and 12 native tests passed. The compiler guard recorded 82 warm standalone
  links and 19 warm native links with zero runtime C compilations. The explicit
  cold, uncached, and archive recovery controls compiled 54 runtime C inputs.
- The repaired tree passed `cargo xtask verify` and matched all 90 differential
  fixtures across Core and standalone with the cache disabled, cold, and warm.
- `cargo test --locked --test program_build_standalone --test program_build_native -- --include-ignored --test-threads=1`
  passed all 33 tests on the original delivery with Clang 21.1.8.
- On the original delivery branch, `cargo xtask verify` reached the workspace
  test stage. Two architecture inventory failures reproduce against the source
  at `caa9be87`. After adding the three summary-retention fields to the
  inventory, the remaining missing-field list matches that baseline. The
  isolated baseline test for the deep recursive group also overflows its
  256 KiB stack. That branch did not establish a full workspace gate.
- `cargo xtask verify --step format --step metadata --step check --step build --step clippy --step documentation`
  passed all six stages on the final code.
- The runtime archive is reusable across output modes. It includes a separate
  `capture.o` for observed results. Builds that rename runtime helpers adapt a
  staged archive and reuse the canonical cached archive.
- Both callers matched Core evaluation before and after the provider began
  allocating large integers. The provider retained its semantic and ABI hashes
  across distinct Core artifacts. Both caller objects stayed byte-for-byte
  unchanged.
  The caller with 600 nested calls exercised the provider's control starter.
  Generated LLVM included a cross-module `musttail` from the scalar forwarder.
- The failure probe limited work in the executable glue. The provider ran out
  of work after reserving the first large integer, and the executable reported
  complete cleanup. This probe measures native failure handling. The successful
  runs supply the Core comparison.
- Admission rejected a changed object digest, a sidecar with an incompatible
  revision or premise, a rehashed ELF object with an unexpected global or
  undeclared external, and a correctly hashed runtime archive missing
  `control.o`. The available source supplied the replacements. The standalone
  link refused a missing transitive foreign library. The evaluator refused a
  dependency with only native cache artifacts.
- A selected static provider won against a second archive with the same symbol.
  The merged Ash object exposed only `main`. A separate cold and warm shared
  provider check confirmed that only the cold build compiled module objects,
  and that the glue opened the selected provider in both builds.
- Review identified foreign interpretation authority, link-wide signature
  consistency, and implementation-method identity gaps. The repairs derive
  binding from verified entry interpretations, check the combined foreign
  plan, and use whole-program lowering for public non-intrinsic implementation
  methods. A follow-up check also keeps unreachable exports out of the
  incremental native path when the entry installs foreign interpretations.
- The cache regression repairs keep provider slots and object premises tied to
  declared authority and limit provider binding to reachable requests. The
  evaluator image shares prepared library records by defining identity.
  Independent Core validation admits authenticated opaque floating-point types,
  and incremental standalone preparation exposes its executable glue through
  `generated_llvm()`.

### Two-caller benchmark

Single runs with Rust 1.97.1 and Ubuntu Clang 21.1.8 on x86-64 GNU.
Times are milliseconds. Checking includes verified Core assembly. The LLVM
interval includes the executable glue and staging cached objects. Runtime
archive preparation falls outside the LLVM and linker intervals.

| Build | Object hits | Objects compiled | Checking | Lowering | LLVM | Linking |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Cold first caller | 0 | 2 | 33.078 | 0.650 | 173.487 | 99.400 |
| Cold second caller | 1 | 1 | 29.807 | 0.964 | 124.727 | 89.198 |
| Warm first caller | 2 | 0 | 8.981 | 0 | 52.453 | 84.242 |
| Warm second caller | 2 | 0 | 10.248 | 0 | 51.512 | 90.134 |
| Edited provider, first caller | 1 | 1 | 17.212 | 0.413 | 107.093 | 84.998 |
| Edited provider, second caller | 2 | 0 | 9.629 | 0 | 47.406 | 82.170 |
