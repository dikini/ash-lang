# TASK-0079: Incremental standalone native modules

- ID: `TASK-0079`
- Status: active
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
- Implementation not yet started; Increment B1 can run alongside
  `TASK-0078` once `--cache-dir` plumbing is agreed.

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

## Discoveries

None yet.

## Deviations

None yet.
