# TASK-0081: Native observers for module nominals

- ID: `TASK-0081`
- Status: complete on `main`
- Related: [AD-0020](../decisions/AD-0020-incremental-standalone-native-modules.md#follow-on-abi-boundaries-and-explicit-exclusions),
  [DN-0079](../design/DN-0079-compiled-native-modules.md#planned-abi-extensions-beyond-the-first-scalar-profile),
  [TASK-0079](TASK-0079-incremental-standalone-native-modules.md)

> This task organizes work. It does not define Ash semantics.

## Dependencies

Use the scalar profile's binding and admission path and the standalone
backend's existing parametric display workers. Preserve the specification's
[opaque type rules](../../spec/README.md#opaque-types-and-smart-constructors).

## Work

Emit a parametric `__show` observer and render-control starter in the defining
object for a module-defined nominal or newtype reachable through the exported
signature. Carry the observer contract through the Native Binding Record and
use it to render an entry result across object boundaries. Keep layout and tag
knowledge in the defining object and let unused hooks drop out at link time.

## Progress

The defining module emits the observer pair. A caller passes argument
observers and the shared render path, and carries ABI-visible newtypes as
erased words. The native linker removes unreferenced observer sections.
If private layout facts change the Core premise, the caller is re-lowered
against current Core and can reuse its object when the verified LLVM is
identical. Reuse requires the previous binding record and an ELF symbol audit
against the current binding requirements.

The standalone integration fixtures compare opaque parametric data and opaque
newtypes with Core. They test deep rendering, missing hook recovery, unused
hook removal, missing caller binding recovery, private constructor changes
without caller code generation, and cleanup after forced render-control
failure. A separate caller also matches a tagged recursive value and its child
across the object boundary. [TASK-0080](TASK-0080-cross-module-native-closures.md#local-verification)
records the shared workspace gate, independent review, and warm parity results.
See the [main integration record](README.md#retained-delivery-evidence) for
the retained commit and combined verification.

## Verification

- Render an opaque nominal and a parametric nominal returned through a
  separately compiled caller. Compare ordinary and deep rendering with Core
  and exercise failure cleanup.
- Change a producer's private representation while preserving its public
  contract and rendered result. Verify the ABI hash and caller object stay
  stable. Reject a missing or incompatible required hook during admission.
