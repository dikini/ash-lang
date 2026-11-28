# TASK-0077: Standalone LLVM builds

- ID: `TASK-0077`
- Status: active
- Related: [AD-0018][decision],
  [DN-0072](../design/DN-0072-stage-0-native-executable-requirements.md)

## Dependencies

Use validated Core, the typed block lowering demonstrated in DN-0072, the
platform GNU ABI, and the existing LLVM toolchain. The native resource gate
depends on both interface-backed effects and scoped native lowering.

## Work

1. Expose the closed Boolean profile through `ash build --backend standalone`.
   Compare ordinary construction, a captured callable, and controlled refusal
   against Core. Verify bounded native call depth and audit the final link.
2. Admit one shared rank-1 erased-value ABI. Compare two instantiations of the
   same function at Boolean and managed nominal types against Core. Inspect
   the emitted shared body and the representation conversions at its boundary.
3. Admit interface-backed effect callables. Compare resume, decline, and
   forwarding against Core through the same standalone build path.
4. Admit a scoped native call and verify the combined effect and resource gate.
   Compare results and acquisition, calls and release in order against Core.
   Include normal and failing executions and audit native link inputs.

## Progress

The test-only Boolean prototype and baseline were retained in `ce819b20`.
The standalone Boolean path now uses the ordinary prepare and publish phases.
The [differential check][verification] passes for map/fold, a capturing
callback, and controlled `Nil` refusal. A recursive program reaches the
compiled call-depth limit and exits with the corresponding failure in both
the reference graph and the executable. The native link audit found the
emitted object and the platform startup and library inputs.

The polymorphic fixture calls one identity at `Bool` and at a managed
nominal type. The reference graph and executable agree with Core.
The emitted module contains one shared body, with a Boolean conversion and
a managed address round trip at its use sites. The Boolean construction,
capture, refusal, and depth checks still pass.

The standalone interface fixture resumes a request and runs its suffix,
declines the request and skips its suffix, and forwards a request through a
nested installation to its enclosing handler. The Core evaluator, graph,
and native executable agree on all three cases.

[decision]: ../decisions/AD-0018-standalone-llvm-builds.md
[verification]: ../design/stage-0/README.md#run
