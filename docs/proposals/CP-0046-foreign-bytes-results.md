# CP-0046: Foreign library `Bytes` results

- ID: `CP-0046`
- Status: accepted
- Related: [DN-0088](../design/DN-0088-standard-library-hierarchy-and-stage-1-cut.md),
  [AD-0013](../decisions/AD-0013-generated-native-bridges-and-program-builds.md),
  [AD-0020](../decisions/AD-0020-incremental-standalone-native-modules.md)

> This proposal is not current Ash.

## Current behavior

On `"x86_64-unknown-linux-gnu"`, a `foreign library` symbol admits `Unit`,
Address-like, flat `(Address-like, Address-like)`, and unscoped machine scalar
results. `Bytes` is admitted only in unscoped domain positions as a readonly
data pointer whose backing is held through the synchronous call. `Bytes`
results are rejected statically. `@builtin.foreign` exports only pure `null`,
`is_null`, and `equal`; there is no `Address`-to-`Bytes` readback or out-pointer
storage.
[Source foreign declarations](../../spec/static-semantics.md#source-foreign-declarations) ·
[Native symbol execution](../../spec/dynamic-semantics.md#native-symbol-execution)

## Proposed behavior

Admit `Bytes` as the whole result type of an unscoped `foreign library` symbol
with an empty phase contract on `"x86_64-unknown-linux-gnu"`.

- **C ABI**: A symbol with result type `Bytes` maps to the fixed two-word C
  return struct `{ const uint8_t *ptr; size_t len; }` returned by value in
  `rax` (pointer) and `rdx` (byte length) under the x86-64 System V ABI — the
  same two-register return convention already used by flat `(Address, Address)`
  results.
- **Synchronous copy on return**: Immediately after the C call returns and
  before resuming Ash execution, the generated host bridge (both evaluator host
  and standalone LLVM runtime):
  1. If `len == 0`, produces empty managed `Bytes` without reading `ptr` (even
     when `ptr` is null).
  2. If `ptr == NULL` and `len > 0`, terminates with `runtime.foreign-binding`
     without dereferencing `ptr`.
  3. Otherwise, checks `len` against the invocation's managed-`Bytes` capacity
     and work/allocator budgets (reporting `runtime.capacity-exhausted`,
     `runtime.work-budget-exhausted`, or `runtime.allocator-refused` on
     exceedance), allocates managed `Bytes` backing of length `len`, copies
     `len` bytes from `ptr`, and returns the independent immutable `Bytes`
     value.
- **Ownership**: The bridge never frees `ptr` and retains no reference to it
  after the copy completes. Static C strings (such as `sqlite3_libversion`) can
  return `{ ptr, len }` directly. Dynamic C buffers (such as POSIX `read_file`,
  `argv`, `env`, or subprocess output) use an explicit acquire → copy-`Bytes` →
  release binding pattern in Ash (optionally enforced by linear `Scope<S>`).
- **No implicit encoding or terminator**: Raw bytes are copied verbatim. Callers
  that expect UTF-8 validate with `@builtin.string.from_utf8`.

## Semantic delta

- Static admission of `foreign library` symbols adds one new result row:
  `Bytes` result, for an unscoped symbol with an empty phase contract.
- Dynamic execution of native symbol returns adds synchronous foreign-slice
  copying into managed `Bytes`, with null+nonzero rejection
  (`runtime.foreign-binding`) and ordinary managed capacity/work/allocator
  accounting.
- `@builtin.foreign.Address` remains completely opaque and non-dereferenceable
  in Ash.

## Affected specification areas

- [Source foreign declarations](../../spec/static-semantics.md#source-foreign-declarations) — add `Bytes` result to the C mapping table and remove `Bytes results` from the unsupported list; state the unscoped + empty-phase-contract restriction and non-owning copy semantics.
- [Native symbol execution](../../spec/dynamic-semantics.md#native-symbol-execution) — specify return marshaling for `Bytes` results (`len == 0`, `ptr == NULL && len > 0`, budget/capacity checks, synchronous copy).
- [The `ash` Executable](../tools/ash.md#supported-foreign-execution) — document the `{ const uint8_t *ptr; size_t len; }` C return ABI and ownership rules for `Bytes` results.

## Resulting specification truth

- An unscoped `foreign library` symbol with an empty phase contract on
  `"x86_64-unknown-linux-gnu"` may declare result type `Bytes`, mapping to a
  by-value C struct `{ const uint8_t *ptr; size_t len; }`.
- Returning `len == 0` yields empty `Bytes` without dereferencing `ptr`.
- Returning `ptr == NULL` with `len > 0` fails with `runtime.foreign-binding`.
- Returning a non-null `ptr` with `len > 0` charges managed allocation and copy
  work, copies `len` bytes synchronously into independent managed `Bytes`, and
  never frees `ptr`.
- Scoped symbols, symbols with non-empty phase contracts, and tuple results
  containing `Bytes` remain rejected statically.
- `@builtin.foreign.Address` still provides no dereference, conversion, or
  memory-management operation in Ash.

## Interactions

- **Standalone LLVM & evaluator host**: Both backends already lower two-word
  `(Address, Address)` returns via `rax`/`rdx`. Standalone builds add one
  runtime helper (for example, `ash_rt_bytes_from_foreign`) in `libash_rt_v1.a`,
  linked when the lowered graph uses `Bytes` results; evaluator hosts implement
  the identical check-and-copy in the generated Rust bridge.
- **Core interpreter (`ash` CLI / `run_spec_test`)**: Unchanged; continues to
  refuse entries requiring native bindings without explicit host linking.
- **Tier-4 standard library ([DN-0088](../design/DN-0088-standard-library-hierarchy-and-stage-1-cut.md))**:
  Unblocks POSIX handlers for `@std.sys.{fs,io,env,process}` under
  `libraries/cabi/linux-x64/` without adding OS syscalls to the compiler or
  interpreter, and unblocks text readback for C libraries such as SQLite.
- **Linear `Scope<S>` handles**: A binding module can keep acquire/release
  scoped (`foreign linear type FileBuf<S : Scope> : F.Address @ {S}`) while
  exposing a module-private unscoped copy helper or explicit `Address` bridge
  for `Bytes` extraction before retirement.

## Non-goals

- No pure or effectful `Address`-to-`Bytes` dereference builtin in
  `@builtin.foreign`.
- No out-pointers, mutable `Bytes` views, or C callbacks.
- No `String` return ABI (UTF-8 validation remains explicit via
  `@builtin.string.from_utf8`).
- No tuple results containing `Bytes` (e.g. `(I32, Bytes)`); callers separate
  status/error checks from byte extraction.
- No implicit `free()` of native pointers.

## Required evidence

1. **Static admission tests**:
   - Accept unscoped empty-phase `foreign library` symbols returning `Bytes`
     with `Unit`, `Address`, `Bytes`, scalar, and flat-tuple domains.
   - Reject `Bytes` results on scoped symbols, non-empty phase-contract
     symbols, and tuple results containing `Bytes`.
2. **Paired execution tests (evaluator host + standalone LLVM)**:
   - Static C string return (`{ ptr, len }`) round-tripped through
     `@builtin.string.from_utf8` (including SQLite `sqlite3_libversion` text
     readback or equivalent C fixture).
   - Dynamic C buffer acquire → `Bytes` copy → release fixture verifying the
     returned `Bytes` stays valid after C frees its buffer.
   - `ptr == NULL, len == 0` returns empty `Bytes` (no fault).
   - `ptr == NULL, len > 0` exits with status `2` and `runtime.foreign-binding`.
   - Oversized `len` exceeding managed capacity or work budget exits with
     status `2` and the matching runtime resource diagnostic without reading
     past bounds.
3. **Documentation**: update `spec/static-semantics.md`,
   `spec/dynamic-semantics.md`, and `docs/tools/ash.md` alongside
   implementation.
