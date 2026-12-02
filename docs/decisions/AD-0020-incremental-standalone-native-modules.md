# AD-0020: Incremental standalone native modules

- ID: `AD-0020`
- Status: accepted
- Related: [DN-0079](../design/DN-0079-compiled-native-modules.md),
  [AD-0013](AD-0013-generated-native-bridges-and-program-builds.md),
  [AD-0018](AD-0018-standalone-llvm-builds.md),
  [AD-0019](AD-0019-verified-core-modules-and-incremental-cache.md),
  [DN-0077](../design/DN-0077-standalone-llvm-core-parity.md),
  [TASK-0079](../tasks/TASK-0079-incremental-standalone-native-modules.md)

## Decision

Layer per-module incremental standalone LLVM compilation on `x86_64-unknown-linux-gnu`
onto [AD-0019](AD-0019-verified-core-modules-and-incremental-cache.md)'s
Verified Module Summary and private incremental cache. This decision governs
native module ABI, object caching, and linkage; it adds no Ash language
semantics and keeps `evaluator` as the default backend
([AD-0018](AD-0018-standalone-llvm-builds.md)).

### Compilation unit, sidecar pairing, and evaluator boundary

Compile each Ash module to one untouched relocatable ELF object file (`.o`) in
the same opt-in private cache (`--cache-dir <DIR>` / `ASH_CACHE_DIR`, published
via lock-free atomic temp-to-rename). Keep the [AD-0019](AD-0019-verified-core-modules-and-incremental-cache.md)
Core container immutable and target-independent, and pair each `.o` with a
small sibling flat-table binary sidecar (same codec as `AD-0019`, keyed by
`(canonical_module_id, artifact_hash, target, abi_rev)`) containing the
**Native Binding Record**:

- target triple and compiler/runtime ABI revision;
- required runtime slices;
- canonical exported symbol map and calling-convention tags, hashed as
  `abi_hash` (distinct from the `.o` bytes);
- `.o` SHA-256 content hash and Core container `semantic_hash`/`artifact_hash`;
- transitive Ash native module dependencies; and
- transitive `foreign library` link and binding requirements used internally by
  the producer.

In Core, an imported compiled native Ash callable crosses the same external
verified definition boundary as an imported Core callable (`AD-0019`), not as a
`foreign library` `Request`. Direct-intrinsic forwarder aliases in the Verified
Module Summary remain available to standalone callers. `--backend evaluator`
and `ash run` require companion `AD-0019` Core (or source) and reject
native-only dependencies cleanly rather than bridging between the Rust
evaluator and `AshInvocation`.

Bundling multiple module `.o` files into a distributable static archive (`.a`)
belongs to later library/package work under
[DN-0025](../design/DN-0025-library-and-package-milestones.md).

### First scalar ABI profile and uniform calling convention

Restrict the initial native module export profile to **monomorphic functions in
function-only module groups over `Unit`, `Bool`, and machine scalars**, with
**type-directed flat scalar-tuple unpacking**:

- `Unit -> R` passes the unit slot;
- `S -> R` passes one scalar argument; and
- `(S_1, ..., S_k) -> R` (`2 <= k <= 8`, matching `MAX_FIELD_ARGUMENTS`, where
  each `S_i` is `Bool` or a machine scalar) unpacks into `k` direct scalar LLVM
  parameters based strictly on the public Ash type, never on producer body
  destructuring.

Curried functions (`S_1 -> S_2 -> R`) and nested tuples remain excluded until
follow-on profiles.

Every exported direct function exposes one uniform entry pair:

- **Shallow (fast) entry:**
  `{ i1, <ret> } @<sym>(ptr %ctx, <args...>, ptr %env, i32 %depth)`
  Always uses the fallible `{ i1, <ret> }` return convention (routing failures
  through the caller's `AshInvocation`) and retains `ptr %env` (`ptr null` on
  direct calls) so cross-module LLVM `musttail` transfers work with zero
  wrappers and body changes under the same contract never break ABI
  compatibility.
- **Explicit-control (deep/spill) starter:**
  `ptr @<sym>__push(ptr %ctx, ptr %parent, ptr %reply, ptr %reused, ptr %env, <args...>)`
  Keeps calls and tail replacements (`%reused`) beyond 512 frames inside one
  flat `@__ash_s0_run_control` trampoline across module boundaries.

Keep internal module helpers object-local and derive deterministic exported ELF
symbol names with:

```text
__ash_v<abi>_<role>_<hex_digest>[_<ascii_hint>]
```

where `<abi>` is the ABI revision, `<role>` is a fixed tag (`f` fast entry, `p`
`__push`, `i` `__init`, `s` `__slot`, `w`/`wp` `__show` observer and render
starter), `<hex_digest>` is the 128-bit (32-hex-char) prefix of
`SHA-256(abi || canonical_module_id || declaration_identity)`, and
`<ascii_hint>` is an optional bounded sanitized ASCII hint (up to 32
`[A-Za-z0-9_]` characters).

### Cached runtime archive, link-glue, and binary admission

Replace `#ifdef` output-mode recompilation in the C runtime with explicit
entry/output hooks and precompile per-slice runtime objects (`runtime.o`,
`control.o`, `integer.o`, `packed.o`, `machine.o`, `render.o`,
`native_binding.o`) once per `(compiler_rev, target, abi_rev)` into one
toolchain-cached static archive `libash_rt_<abi>.a` (hidden visibility).

On each executable link, generate only a minimal LLVM-only `ash-glue.o` (`main`
entry wiring, shared-provider setup, and later `@<mod>__slot` constants and
dependency-ordered `@<mod>__init` calls). Merge `[ash-glue.o, module_1.o, ...,
module_n.o, libash_rt_<abi>.a]` via `clang-21 -nostdlib -r` and run
`llvm-objcopy-21 --localize-hidden` before linking declared foreign providers
(reusing existing foreign archive adapter isolation against symbol
interposition).

Keep lowering verification on the producer and concrete integrity checks at
binary admission:

- **Producer owns:** `AD-0019` Core validation, post-Core SSA validation
  (`verify::program`), and native-symbol checks before publishing `.o` and its
  Native Binding Record.
- **Binary admission owns:** target, ABI revision, `semantic_hash`/`abi_hash`
  and premise checks, `.o` SHA-256 verification, plus an **ELF symbol-table
  audit** confirming that every declared export is defined, all internal
  helpers are localized, and undefined externals lie strictly within
  `{shared Ash runtime ABI} ∪ {declared Ash dependencies} ∪ {declared
  transitive foreign libraries}`.

### Follow-on ABI boundaries and explicit exclusions

Reserve the following compatible designs for follow-on tasks after the first
scalar profile has evidence:

- **Closures:** inline 2-word header `{ ptr fast_entry, ptr push_entry }` at
  words 0–1 of closure records (replacing the closed `@__ash_s0_fast_closures`
  spill table).
- **Module-defined nominals:** exported compiled parametric observer hooks
  (`@<nominal>__show` + render-control starter) preserving `pub opaque type`
  encapsulation.
- **Allocated module data globals:** fixed-offset `void **modules` slot array
  on `AshInvocation`, link-defined `extern const uint32_t @<mod>__slot`, and
  eager dependency-order `@<mod>__init` allocating on `ctx->head`.

Shared libraries (`.so`) and cross-version binary ABI compatibility are
explicitly excluded until concrete downstream requirements, package boundaries
(`DN-0025`), and settled runtime representations justify a separate decision.

## Context

Standalone builds under [AD-0018](AD-0018-standalone-llvm-builds.md) currently
lower the complete linked Core program into one LLVM module and recompile the C
runtime from scratch on every build. [DN-0079](../design/DN-0079-compiled-native-modules.md)
aligns separate `.o` compilation with `AD-0019`'s shared Verified Module
Summary while preserving `AD-0018`'s work metering, managed teardown, 512-frame
spill, tail calls, and foreign symbol isolation.

## Consequences

- Warm standalone builds skip C runtime compilation and skip LLVM codegen for
  unchanged modules (and for callers when a producer body changes while
  preserving `semantic_hash` and `abi_hash`).
- Core remains the single checking and differential-testing oracle; no second
  Rust-evaluator-to-`AshInvocation` bridge is introduced.
- Multi-argument scalar functions (`fn add(a : I32, b : I32) -> I32`) work in
  the first profile without heap tuple allocation.
- Closures, nominal observation, stateful module data globals, polymorphic
  evidence, handlers, and distributed `.a` library archives require follow-on
  increments after the scalar `.o` boundary is verified.

## Verification

Require:

- full existing standalone parity suite passing on cached `libash_rt_<abi>.a` +
  LLVM-only `ash-glue.o` with zero C compilation on warm builds;
- 1-provider + 2-callers multi-`.o` standalone tests verifying:
  - pure-scalar-to-allocating/failing body replacement without recompiling
    callers,
  - normal return, producer failure, >512-frame cross-module spill via
    `__push`, and cross-module `musttail`,
  - differential parity against companion `AD-0019` Core evaluation;
- negative tests rejecting mismatched `.o` hash, incompatible ABI revision,
  ELF audit violations (unexpected global or undeclared external), symbol
  interposition, missing required runtime slice or transitive foreign library,
  failed dependency premise, and native-only inputs on `--backend evaluator`;
  and
- clean `cargo xtask verify` across the workspace.
