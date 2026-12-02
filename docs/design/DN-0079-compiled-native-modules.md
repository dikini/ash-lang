# DN-0079: Compiled Native Modules

- ID: `DN-0079`
- Status: accepted
- Related: [AD-0013](../decisions/AD-0013-generated-native-bridges-and-program-builds.md),
  [AD-0018](../decisions/AD-0018-standalone-llvm-builds.md),
  [AD-0019](../decisions/AD-0019-verified-core-modules-and-incremental-cache.md),
  [AD-0020](../decisions/AD-0020-incremental-standalone-native-modules.md),
  [DN-0025](DN-0025-library-and-package-milestones.md),
  [DN-0045](DN-0045-native-compilation-and-interactive-execution.md),
  [DN-0059](DN-0059-compositional-contracts-and-evidence.md),
  [DN-0077](DN-0077-standalone-llvm-core-parity.md),
  [DN-0078](DN-0078-verified-core-modules.md),
  [TASK-0079](../tasks/TASK-0079-incremental-standalone-native-modules.md)

> This note records an accepted design for separately compiled native Ash
> modules layered onto [DN-0078](DN-0078-verified-core-modules.md), governed by
> [AD-0020](../decisions/AD-0020-incremental-standalone-native-modules.md) and
> tracked by
> [TASK-0079](../tasks/TASK-0079-incremental-standalone-native-modules.md).
> **Implementation status:** not yet implemented. Accepted scope covers
> same-toolchain incremental `.o` objects paired with sibling flat-table Native
> Binding Records, the uniform `(fast with ptr %env, __push)` direct-entry pair
> over `Unit`/`Bool`/machine scalars with type-directed flat scalar-tuple
> unpacking (`2..=8`), toolchain-cached `libash_rt_<abi>.a` + LLVM-only
> link-glue with `-r`/`--localize-hidden`, canonical SHA-256 ELF symbol
> mangling, producer validation with ELF symbol-table admission, companion-Core
> requirement for `--backend evaluator`, and target boundaries for later
> extensions (`void **modules` slot, inline 2-word closure headers, per-nominal
> `__show` hooks). Distributed library `.a` packaging (`DN-0025`), shared
> libraries (`.so`), and a cross-version binary ABI remain deferred or
> excluded. Current standalone builds remain governed by
> [AD-0018](../decisions/AD-0018-standalone-llvm-builds.md).

## Question

What should a compiled native module supply so an Ash caller can check against
its verified contracts and link its machine code without recompiling the
producer or repeating the producer's proofs?

## Context

[AD-0018](../decisions/AD-0018-standalone-llvm-builds.md) establishes standalone
LLVM executable builds on `x86_64-unknown-linux-gnu`. Today, that backend
lowers a complete, independently validated Core program through typed SSA to
native code. Functions take an `AshInvocation` context pointer, a closure
environment pointer, and a machine-stack depth counter (spilling to explicit
control storage at 512 frames), and omit the `{ i1, T }` failure wrapper when
a body cannot fail. The build compiles only the C runtime slices used by the
whole program and localizes or renames helper symbols per executable to avoid
collisions with foreign native inputs. Meanwhile, `evaluator` remains the
default build backend ([AD-0018](../decisions/AD-0018-standalone-llvm-builds.md#hosted-llvm-retirement)),
and Core remains the semantic oracle ([DN-0077](DN-0077-standalone-llvm-core-parity.md#parity-target)).

[AD-0013](../decisions/AD-0013-generated-native-bridges-and-program-builds.md)
covers the foreign direction of native linkage: Ash programs call declared
foreign symbols through typed bridges under external binding assumptions. The
same native linker can resolve a symbol from an Ash-produced object or archive,
but an ordinary compiled Ash function is not a `foreign library` effect. Proof
that the selected machine code honors its Ash contract must come from the
producer's verification, lowering, and linkage boundary.

## Constraints

- Reuse the single **Verified Module Summary** defined in
  [DN-0078](DN-0078-verified-core-modules.md#define-one-shared-verified-module-summary)
  for all semantic metadata. `DN-0079` adds only the native binding layer.
- Tie established facts to their subjects, imported premises, and checking
  basis. Bind native entry symbols to the exact object or archive bytes the
  linker uses, and keep dependencies on Ash modules, runtime slices, and
  foreign native providers visible.
- Preserve [AD-0018](../decisions/AD-0018-standalone-llvm-builds.md) execution
  invariants across native module boundaries: shared `AshInvocation` work
  metering and managed teardown, 512-frame spill to explicit control storage,
  and proven tail transfers.
- Replacing a producer body with another implementation that satisfies the
  same Ash contract must remain ABI-compatible without recompiling callers.
- Define argument and result representation, runtime participation, and normal
  and failure transfer for every supported callable. Extend the ABI only when
  the corresponding lifetime, control, observation, and evidence obligations
  can be stated at the boundary.

## Candidate directions

### Sequence incremental native caching before source-free distribution

**Compilation unit vs. packaging unit:** compile each Ash module to one
relocatable object file (`.o`) in the incremental cache. Grouping multiple
modules into a static archive (`.a`)—or eventually a shared library (`.so`)—is
a library/package packaging concern tied to [DN-0025](DN-0025-library-and-package-milestones.md),
because compiling each module file into its own `.so` does not scale.

**First increment: same-toolchain incremental native cache.** Emit one
per-module relocatable object (`.o`) alongside its
[DN-0078](DN-0078-verified-core-modules.md) Core artifact and Verified Module
Summary in the same opt-in private cache (`--cache-dir` / `ASH_CACHE_DIR`,
lock-free atomic temp-to-rename) under one matching compiler/runtime revision
and target (`x86_64-unknown-linux-gnu`), with source fallback on miss or
staleness. The companion Core artifact supplies the semantic oracle for
differential checks and keeps `ash run` / `--backend evaluator` working
directly.

**Later increment: source-free distributable native libraries.** Once package
boundaries are defined, bundle module objects into static archives (`.a`)
paired with Verified Module Summaries and Native Binding Records under an
explicit trust or attestation policy. `--backend evaluator` requires companion
`DN-0078` Core (or source) and rejects native-only dependencies cleanly rather
than maintaining a second Rust-evaluator-to-`AshInvocation` marshaling bridge.

### Fix a uniform versioned Ash calling convention and runtime ABI

Target statically linked objects/archives on `x86_64-unknown-linux-gnu` for one
compiler/runtime ABI revision. Limit the first supported export profile to
**monomorphic functions in function-only module groups over `Unit`, `Bool`, and
machine scalars**, with **type-directed flat scalar-tuple unpacking**:

- `Unit -> R` passes the unit slot;
- `S -> R` passes one scalar argument; and
- `(S_1, ..., S_k) -> R` (`2 <= k <= 8`, matching `MAX_FIELD_ARGUMENTS`, where
  each `S_i` is `Bool` or a machine scalar) always unpacks into `k` direct
  scalar LLVM arguments based strictly on the public Ash type, never on how the
  producer body matches its parameter.

Curried functions (`S_1 -> S_2 -> R`) and nested tuples remain excluded until
the closure and managed-aggregate profiles.

Even for scalar signatures, the producer body may internally allocate managed
backing, use unbounded integers, meter work, spill past 512 frames, call
foreign libraries, or fail. Export one uniform pair of entries per direct
function, matching the standalone backend's existing internal signatures so no
wrapper adaptation is required:

- **Shallow (fast) entry:**
  `{ i1, <scalar ret> } @<sym>(ptr %ctx, <scalar args...>, ptr %env, i32 %depth)`
  Always uses the uniform fallible status shape `{ i1, <ret> }` (routing
  failures through the caller's `AshInvocation`) and retains `ptr %env` (passed
  as `ptr null` on direct calls). Keeping `ptr %env` preserves LLVM `musttail`
  compatibility across module boundaries under
  [AD-0018](../decisions/AD-0018-standalone-llvm-builds.md) with zero wrappers,
  and uniform fallibility lets a producer body switch between pure arithmetic
  and allocating/fallible internals without breaking callers' ABI.
- **Explicit-control (deep/spill) starter:**
  `ptr @<sym>__push(ptr %ctx, ptr %parent, ptr %reply, ptr %reused, ptr %env, <scalar args...>)`
  Ensures that callers already running past 512 frames in `@__ash_s0_run_control`
  can push or tail-replace (`%reused`) into an exported callee without
  re-entering native stack recursion.

Freeze a versioned shared runtime ABI for `AshInvocation`'s prefix layout,
failure recorders, explicit control-stack helpers and limit symbol, and
optional runtime slices (integers, packed bytes/strings, machine scalars).
Replace compile-time `#ifdef` output-mode switches in the C runtime with
explicit entry/output hooks so each runtime slice (`runtime.o`, `control.o`,
`integer.o`, `packed.o`, `machine.o`, `render.o`, `native_binding.o`) compiles
**once per `(compiler_rev, target, abi_rev)`** into one cached static archive
`libash_rt_<abi>.a` with hidden visibility.

On each executable link, generate only a tiny LLVM-only link-glue object
(`ash-glue.o`: `main` entry wiring, shared-provider setup, and later the
4-byte `@<mod>__slot` constants and dependency-ordered `@<mod>__init` sequence).
Merge `[ash-glue.o, module_1.o, ..., module_n.o, libash_rt_<abi>.a]` with
`-nostdlib -r` and run `llvm-objcopy --localize-hidden` before linking declared
foreign providers. This eliminates C runtime recompilation from warm
incremental builds, pulls in the exact union of required runtime slices
(cross-checked against each Native Binding Record's `required_runtime_slices`),
and preserves symbol isolation against foreign libraries.

Keep internal functions object-local and derive deterministic ELF link names
for exported entries using one canonical mangling scheme:

```text
__ash_v<abi>_<role>_<hex_digest>[_<ascii_hint>]
```

Here `<abi>` is the compiler/runtime ABI revision, `<role>` is a fixed short
tag (`f` fast direct entry, `p` `__push` starter, `i` `__init`, `s` `__slot`,
`w` / `wp` `__show` observer and render starter), `<hex_digest>` is the 128-bit
(32-hex-character) prefix of `SHA-256(abi || canonical_module_id ||
declaration_identity)`, and `<ascii_hint>` is an optional bounded sanitized
ASCII spelling (up to 32 `[A-Za-z0-9_]` characters) for `nm`/`perf`/`objdump`
readability. The digest carries identity so anonymous `impl` methods,
simultaneous package versions, and arbitrary module paths never collide, while
embedding `<abi>` prevents silent cross-revision links.

### Planned ABI extensions beyond the first scalar profile

The first profile excludes the following forms while fixing their target
boundary designs so the first runtime ABI does not block them:

- **Module-level allocated data globals:** managed backing belongs to one
  `AshInvocation` and cannot live in process-global mutable statics across
  invocations. When admitted, add one fixed-offset `void **modules` slot array
  pointer on `AshInvocation`. Stateless (function-only) modules emit nothing
  and pay zero cost. Each stateful module references a link-defined 4-byte
  constant `extern const uint32_t @<mod>__slot` (defined by the executable's
  startup glue, so one precompiled object/archive links into any executable at
  any slot index without recompilation) and exports
  `i1 @<mod>__init(ptr %ctx, i32 %depth)`. Startup invokes stateful `__init`
  entries in exact dependency order before `main ()`, allocating on `ctx->head`
  for automatic teardown.
- **Closures:** replace the closed whole-program spill lookup table
  (`@__ash_s0_fast_closures` / `@__ash_s0_explicit_closures`) with an inline
  2-word closure header `{ ptr fast_entry, ptr push_entry }` at words 0–1 of
  every closure record (with non-capturing closures pointing to a static 2-word
  `.rodata` header). Hot indirect calls stay one load at `[env+0]` and deep
  spill becomes one `O(1)` load at `[env+8]` across separately compiled objects.
  First-class closures keep their separate word-erased adapter signature.
- **Returning module-defined nominal types from `main`:** each exported (or
  signature-reachable hidden) nominal or newtype exports a compiled parametric
  observer hook (`@<nominal>__show` plus its explicit render-control starter)
  using the standalone backend's existing parametric display worker signature.
  This preserves `pub opaque type` encapsulation so private layout or tag
  changes do not change `abi_hash` or recompile consumers, and unused hooks drop
  out at link time.
- **Polymorphic evidence, caller-provided handlers/continuations, and syntax
  transformers:** polymorphic evidence and handlers remain separate follow-up
  profiles; compile-time syntax transformer exports stay on companion Core or
  source ([spec/syntax-expansion.md](../../spec/syntax-expansion.md#transformer-execution)).

### Layer a Native Binding Record onto the Verified Module Summary

In Core, calling a compiled native Ash function is an **external verified
definition** backed by its [DN-0078](DN-0078-verified-core-modules.md) Verified
Module Summary, not a `foreign library` `Request` (which would inject a native
effect into the computation row and require `NativeInterpret`). Linked Core
checking can therefore consume imported Core callables and imported native
callables through the same external-contract boundary.

Pair the Verified Module Summary with a **Native Binding Record** containing:

- target triple and compiler/runtime ABI revision;
- required runtime slices;
- mapping from canonical exported declaration identities to exported native
  symbol pairs (fast + `__push`, and later `__init`/`__show`) and
  calling-convention tags, hashed as an `abi_hash` distinct from the binary
  body bytes so contract- and ABI-preserving producer rebuilds do not recompile
  callers;
- object/archive content hash binding metadata to exact binary bytes;
- transitive Ash native module dependencies; and
- transitive `foreign library` link and binding requirements used internally by
  the producer, even when not imported directly by the consumer.

Direct-intrinsic forwarder aliases published in the `DN-0078` Verified Module
Summary remain available to standalone callers even when a dependency is linked
as a compiled native module. For the first increment, require either that a
native module depends only on other compiled native modules, or that the final
standalone link compiles any Core-only dependency under the same ABI.

### Producer validation versus binary admission

Keep lowering validation on the producer and concrete integrity checks at
binary admission:

- **Producer owns:** `DN-0078` Core validation, post-Core SSA validation
  (dominance, call signatures, layout/tag refinements, initialization before
  publication, tail-call validity), and native-symbol checks before emitting
  the object/archive and recording the Native Binding Record.
- **Binary admission owns:** verifying target triple, compiler/runtime ABI
  revision, `semantic_hash`/`abi_hash` agreement with imported premises, exact
  object/archive content hash (under the matching toolchain in the private
  cache, or producer attestation later), plus an **ELF symbol-table audit**
  confirming that the object/archive defines every declared export, localizes
  all internal helpers, and references no external symbols outside
  `{shared Ash runtime ABI} ∪ {declared Ash dependencies} ∪ {declared
  transitive foreign libraries}`.

To prevent foreign static archives from colliding with or silently interposing
on Ash symbols, derive exported Ash symbol names from canonical
module/declaration identity and reuse the existing `llvm-objcopy` localization
and adapter-isolation path used for foreign archives in standalone builds. See
[DN-0059's evidence discussion](DN-0059-compositional-contracts-and-evidence.md#signed-artifacts-and-foreign-assumptions).

### Decide what the consumer receives

- **Producer source** is the input to checking and compilation. It is optional
  when a consumer admits a verified artifact and remains useful for audit,
  debugging, or fallback rebuilds.
- **Immutable `DN-0078` Core container** remains target-independent in the
  incremental cache, supplying the Verified Module Summary, companion Core for
  `--backend evaluator` and differential testing, and compile-time syntax
  transformers.
- **Untouched `.o` object + sibling flat-table binary sidecar** for each
  compiled native module in the private incremental cache. Standalone
  compilation publishes the plain `.o` atomically (passing straight to the
  linker with zero extraction) alongside a small sibling sidecar using the same
  safe flat-table binary codec as `DN-0078`, keyed by `(module, artifact_hash,
  target, abi_rev)`. The sidecar holds the Native Binding Record and binds it
  to the `.o` by SHA-256 and to the Core container by
  `semantic_hash`/`artifact_hash`, without mutating the Core container or
  running ELF section injection. (Later library `.a` distribution under
  `DN-0025` may bundle a metadata member inside the archive.)
- **A package manifest** locates artifacts and dependencies; an optional
  readable header documents the checked surface, while compiler-generated
  metadata carries checking authority.

### Explicit exclusions and reopening gates

`DN-0079` remains scoped to statically linked `.o` objects and `.a` archives
under one matching compiler/runtime ABI revision:

- **Shared-library replacement (`.so`)** is excluded until both a library/package
  packaging design ([DN-0025](DN-0025-library-and-package-milestones.md)) and
  a concrete deployment consumer that static linking cannot serve (such as
  OS-packaged shared libraries, plugin loading, or interactive native execution
  under [DN-0045](DN-0045-native-compilation-and-interactive-execution.md))
  exist, along with a separate design for shared runtime ownership, load-time
  ABI/contract verification, and PIC tail-call rules.
- **Cross-version binary ABI** is excluded until runtime representations settle
  across closures, nominals, data globals, and effect/handler lowering and a
  concrete distribution need cannot be met by `DN-0078` Core artifacts.

## Evidence and experiments

Run the first experiment inside the same-toolchain incremental cache on
`x86_64-unknown-linux-gnu`. Build one scalar-profile provider object (`.o`) and
two independent Ash callers. Link both callers against the same provider object
and check that both consume the same Verified Module Summary and Native Binding
Record. Compare results, terminal failures, and managed teardown against a
whole-program Core evaluation of the same source (using the companion `DN-0078`
Core as oracle). Measure source checking, Core-to-LLVM lowering, LLVM codegen,
and native linking separately to see what separate compilation saves.

- Replace the producer implementation from pure scalar arithmetic to a body
  that allocates managed backing, meters work, and can fail, while preserving
  its Ash contract and `abi_hash`. Recheck and rebuild only the producer, reuse
  the callers' proofs and compiled objects, and verify relinking without
  recompiling callers.
- Exercise normal return, a supported failure inside the producer, a
  cross-module call chain exceeding 512 frames (verifying shared explicit
  control spill through `__push`), and a cross-module `musttail` transfer.
  Confirm both sides share one `AshInvocation` owner and complete teardown.
- Test negative cases: mismatched metadata or object hash, incompatible ABI
  revision, ELF audit rejection of an unexpected global or undeclared external
  symbol, another object exporting the same symbol name (interposition), a
  missing required runtime slice or transitive foreign dependency, and a
  dependency that fails a recorded premise. Check which admission or link step
  rejects each case.

Retain a prototype as design evidence only if callers check from the published
Verified Module Summary, relink cleanly after contract-preserving body changes,
and preserve all tested execution and negative obligations. Otherwise, record
which calling convention, runtime ABI, metadata, or lowering guarantee was
insufficient and discard the prototype.

## Open questions

- What measured compile, lowering, and link-time savings emerge from the first
  same-toolchain incremental `.o` + cached `libash_rt_<abi>.a` prototype?
- Once package boundaries are defined under
  [DN-0025](DN-0025-library-and-package-milestones.md), how should distributed
  library `.a` archives bundle module `.o` members alongside their Native
  Binding Records and optional companion `DN-0078` Core containers?
