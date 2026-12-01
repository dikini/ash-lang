# DN-0076: Core continuation resumption

- ID: `DN-0076`
- Status: exploring
- Related: [AD-0008](../decisions/AD-0008-explicit-evaluator-machine.md),
  [DN-0071](DN-0071-block-lowering-experiment.md),
  [DN-0072](DN-0072-stage-0-native-executable-requirements.md),
  [AD-0018][retirement]

## Goals

Reduce the time Core spends moving evaluation state and resuming ordinary
continuations. Start with a change that works across value types. Demonstrate
a repeatable reduction in evaluation time on already checked Core and use
CPython to show the remaining gap on the same workloads.

Preserve the [explicit evaluator machine][machine] and the [match
transition][semantics]. A match evaluates its scrutinee once, tries arms in
source order, and enters the first matching arm with its bindings. A change
in how the evaluator delivers that arm must preserve lexical slot order,
capture lifetimes, paid work, and structured failures. Ash evaluation depth
continues to use explicit frame storage.

## Methodology

### Establish and attribute the baseline

The [historical grouped comparison][grouped] measured `e6cf81f4` against
`2d1d9175`, the grouped-binding change retained by `e47a4c0e`. Evaluation
allocation calls fell by 11.1% on both largest graphs. The prepared Core
evaluation and teardown intervals span zero. Hosted LLVM improved on the
medium and large graphs, and the standalone executables were byte-identical.
The [hosted callback at that revision][hosted-history] consumed the selected
arm ordinal and environment. [AD-0018][retirement] records its retirement.

Use a pinned current `main` revision with standalone LLVM for the new baseline.
Repeat the attribution work below on that revision.

On the largest hit, the evaluation CPU profile collected 4,030 samples.
`Machine::run_loop`, `Machine::return_from`, and `Machine::apply` accounted
for 33.5% of leaf samples together. Another 10.0% landed in glibc
`memmove`. The leaf profile identifies where the CPU was, and caller
attribution remains open. The local receipt is
`target/dn0072-match-bindings/after-hit-symbols.txt`.

1. Count frame pushes and resumptions by variant on the largest hit, the
   largest miss, and polymorphic map/fold. Count the ordinary `Match`,
   prepared Boolean `CallBranch`, and observed generator match paths
   separately. Record how often each resumed frame produces a direct
   control state or pushes another frame.
2. Collect copy call chains for prepared evaluation. Resolve the caller and
   copy size where observable. Check the hot caller disassembly for inlined
   copies and record the release sizes of `Frame`, `Control`, and
   `Transition`. Where CPU call chains are unavailable, use a separate
   sampled run at copy call sites and record its coverage. Report CPU
   samples, call counts, and bytes as distinct measurements.
3. Collect counts on the ordinary execution path. Use separate profiling
   runs so counters, debugger stops, or tracing have their own receipts.
   Use uninstrumented release binaries for the timing comparison.

### Compare time and behavior

Use the same fixture bytes, release settings, toolchain, and default
memory-management policy for both variants. Prepare each program once
before timing Core evaluation. Time teardown separately and check the full
value outside both intervals. Record allocations and frees by phase, with
the input and executable hashes and the measurement settings.

Run the [graph benchmark][search] at all three sizes for the exact first
ordered route and `Miss`. Use the existing sustained polymorphic map/fold
control with 400 elements and 32 invocations. Compare source Core CLI,
built evaluator, standalone LLVM, and CPython process times alongside the
prepared Core timings. Use the grouped comparison's paired protocol as the
starting point. Randomize variant order, retain the samples and paired
intervals, and repeat any result that would determine retention in a
separate run.

Compare the candidate and baseline evaluators on identical validated Core.
Confirm the differential run enters the prototype path. Use the existing
nested-match and escaping-closure case and the [grouped binding and
small-stack tests][binding-tests]. Compare exact and one-short budget
boundaries, including consumed work and refusal details. Exercise a
post-selection disposal refusal and verify that the selected arm never
enters. Check applicable traces, the existing
[generator diagnostic][generator-test], and the
[combined effects/native-resource cases][native-gate]. Rebuild the
standalone controls and compare each executable and its output with the
baseline.

Retain a candidate for delivery when prepared evaluation shows a repeatable
gain on the large graph cases, the correctness checks agree with the
baseline, and prepared Core map/fold and the built evaluator controls show no
repeatable slowdown. Standalone executable identity is the guard for
this evaluator experiment.

## Next work

1. **Attribute the copies and resumptions.** Produce the frame counts and
   copy call-site report first. Identify a frequent ordinary resumption
   where a value or frame actually travels through temporary storage. The
   report should name the producer, consumer, and checked failure boundary
   for the proposed change.
2. **Prototype one direct match resumption if the profile supports it.**
   The [current match selector][selection] already determines the selected
   body, lexical environment, and arm ordinal. It wraps the next control
   in a `Transition` that also has space for an optional frame. Try a
   narrow selected-arm result. Drop the scrutinee before the post-selection
   disposal check, then let ordinary `Frame::Match` install
   `Control::Evaluate` directly. Reuse the matcher for the traced and
   syntax-observed paths.
   Preserve the arm ordinal wherever tracing or syntax observation uses it.
   Check the source CLI and built evaluator on the same fixtures.
3. **Inspect and measure the prototype.** Confirm at the selected call site
   which moves the release build emits. Compare the prepared and process
   runs, then run the focused parity and resource checks. The [earlier
   broad direct-delivery experiment][direct-delivery] slowed Core by
   6–9% on the longer workloads. Keep this experiment to one handoff so a
   timing change can be attributed to a small code diff.
4. **Decide from the evidence.** If the profile points to another producer,
   name that producer and its boundary before choosing the next experiment.
   If the match prototype misses the retention criteria, preserve the
   measurements and discard the experimental code. A successful prototype
   supplies evidence for the implementation decision and its verification
   gate.

[machine]: ../decisions/AD-0008-explicit-evaluator-machine.md#decision
[semantics]: ../../spec/dynamic-semantics.md#tuples-constructors-and-matches
[grouped]: https://github.com/dikini/ash-lang/blob/e47a4c0ee0d54d7752dd70d929b6fa4ade6d93dc/docs/design/stage-0/README.md#grouped-match-bindings
[search]: ../../benchmarks/search/README.md
[selection]: ../../src/eval/machine.rs#L3176
[hosted-history]: https://github.com/dikini/ash-lang/blob/2d1d9175a32d6d0e39514b897b91b84e2d4c1157/src/eval/machine.rs#L4467-L4478
[direct-delivery]: DN-0071-block-lowering-experiment.md#argument-and-result-delivery-results
[binding-tests]: ../../src/eval/machine_storage_tests.rs#L743
[generator-test]: ../../src/driver.rs#L7973
[native-gate]: ../tasks/TASK-0077-standalone-llvm-builds.md#issue-5-hosted-llvm-retirement
[retirement]: ../decisions/AD-0018-standalone-llvm-builds.md#hosted-llvm-retirement
