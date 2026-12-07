# TASK-0095: Implement CP-0046 foreign library `Bytes` results

- ID: `TASK-0095`
- Status: complete
- Related: [Source foreign declarations](../../spec/static-semantics.md#source-foreign-declarations),
  [DN-0088](../design/DN-0088-standard-library-hierarchy-and-stage-1-cut.md),
  [AD-0013](../decisions/AD-0013-generated-native-bridges-and-program-builds.md),
  [AD-0020](../decisions/AD-0020-incremental-standalone-native-modules.md)

> This task tracks the authorized implementation of `CP-0046` (now merged into the specification and retired from `docs/proposals/`).
> It does not define Ash semantics.

## Work

1. **Static, Core, and container admission**: add `NativeResult::Bytes` in
   `src/foreign/checked_source.rs` (unscoped + empty phase contract only),
   serialize/deserialize tag `4` in `src/core/verified_module.rs` and
   `src/core/module_container/codec.rs`.
2. **Evaluator host bridge & machine**: add `NativeForeignSlice` and
   `NativeReply::Bytes` in `src/foreign/source_runtime.rs`, generate the
   checked return copy in `src/build/bridge.rs`, and construct managed `Bytes`
   with capacity/work/allocator accounting in `src/eval/machine.rs`.
3. **Standalone LLVM backend & runtime**: add `NativeReturn::Bytes` in
   `src/build/stage0/{ir,lower,emit}.rs` and `ash_rt_bytes_from_foreign` in the
   standalone C runtime (`libash_rt_v1.a`), enforcing `len == 0` → empty `Bytes`,
   `ptr == NULL && len > 0` → `runtime.foreign-binding`, and capacity/work/allocator
   checks before `memcpy`.
4. **Tests & documentation**: add static positive/negative tests, paired
   evaluator + standalone LLVM tests (static C string, dynamic acquire → copy →
   release, null+0, null+nonzero, oversized length), and update
   `spec/static-semantics.md`, `spec/dynamic-semantics.md`, and `docs/tools/ash.md`.
