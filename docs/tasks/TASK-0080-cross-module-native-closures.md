# TASK-0080: Cross-module native closures

- ID: `TASK-0080`
- Status: complete on `main`
- Related: [AD-0020](../decisions/AD-0020-incremental-standalone-native-modules.md#follow-on-abi-boundaries-and-explicit-exclusions),
  [DN-0079](../design/DN-0079-compiled-native-modules.md#planned-abi-extensions-beyond-the-first-scalar-profile),
  [TASK-0079](TASK-0079-incremental-standalone-native-modules.md)

> This task organizes work. It does not define Ash semantics.

## Dependencies

Build on TASK-0079's separately compiled ELF objects, Native Binding Records,
and invocation-owned control runtime.

## Work

Lower eligible first-class closures with the inline `fast_entry` and
`push_entry` header reserved in AD-0020. Cover both static headers for
noncapturing functions and managed records with captures. Carry the callable
contract through native admission so separately compiled consumers can invoke
either entry through the existing word-erased adapter signature. Keep captures
under the invocation that owns the closure.

## Progress

LLVM emits paired fast and control entries in static and captured closures.
The fast adapter and spill trampoline read the same two-word header. The
version 2 native binding record includes nested callable signatures. Managed
environments still allocate and release through the enclosing invocation.

The standalone integration fixture passes closures between separate provider
and caller objects. It compares with Core, crosses 600 non-tail frames,
checks caller reuse after a body edit, corrupts the recorded ABI revision, and
forces a runtime work failure through the captured callback. See the
[main integration record](README.md#retained-delivery-evidence) for the
retained commit and combined verification.

## Local verification

- `cargo xtask verify` passed all seven stages on the implementation candidate.
  The workspace test stage recorded 3,720 passes and 79 ignored tests.
- `python3 tools/verify_warm_native.py` passed all 31 standalone and 12 native
  parity tests on x86-64 GNU with Clang 21.1.8. The guard observed 115 warm links
  and zero warm runtime C compilations. The cold and recovery controls compiled
  54 runtime C inputs.
- Independent review confirmed the repairs to tagged recursive slots, observer
  cache admission, ABI contract encoding, and the missing-hook fixture.

## Verification

- Compile a producer and consumer separately. Pass closures across the module
  boundary and compare shallow calls, deep control spill, and captured values
  against Core evaluation. Check failure propagation and invocation cleanup.
- Replace a producer body with the same callable contract and verify a warm
  consumer object is reused. Reject a binding record with an incompatible
  closure ABI before linking.
