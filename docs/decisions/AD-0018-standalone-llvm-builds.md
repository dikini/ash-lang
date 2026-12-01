# AD-0018: Standalone LLVM builds

- ID: `AD-0018`
- Status: accepted
- Related: [DN-0072](../design/DN-0072-stage-0-native-executable-requirements.md),
  [AD-0013](AD-0013-generated-native-bridges-and-program-builds.md),
  [DN-0077](../design/DN-0077-standalone-llvm-core-parity.md),
  [TASK-0077](../tasks/TASK-0077-standalone-llvm-builds.md)

## Decision

Add an opt-in standalone LLVM build on x86-64 GNU. It lowers independently
validated Core to typed SSA with explicit operands, managed records, and
normal and failure edges. LLVM compiles that graph to an object. The native
linker publishes the executable only after a successful link. The executable
enters generated code through the platform C startup and uses its declared
native inputs.

Use the existing managed construction rules. Preserve ordered tuple preparation,
variant publication, and backing lifetimes. Charge bounded producer work and
check actual backing before publication. At 512 machine-stack frames,
continue through compiled steps with checked explicit activation storage. A
proven ordinary tail transfer uses a compatible native tail call or replaces
the active explicit frame
without adding a suspended caller. Discharge each scope's native resource
obligations on normal return. A terminal failure transfers to the invocation
owner for reporting and managed teardown. Core's terminal failure rules
govern which source calls have run at that point.

Keep the evaluator's runtime defaults for standalone. Normal execution has
no configured work or control limit below the representation and allocation
limits of the target. Producer checks remain bounded and reservations remain
fallible. For injected limits, compare refusals at corresponding Core
operations because the two backends have different storage representations.

A built executable selects diagnostic format and locale from its own startup
arguments and environment under [AD-0010][diagnostics]. It accepts only the
two diagnostic options. The build prepares localized messages from Ash's
catalogues and embeds them in the executable. Both LLVM entry paths transfer
failures to the same invocation owner. It runs managed teardown and reports
from the retained failure without allocating or formatting catalogue messages.

The backend admits independently validated executable Pure and Effect Core at
preparation on x86-64 GNU. Core remains the semantic oracle for results and
required order. Each post-Core transform validates its output. New executable
Core forms require standalone lowering and differential evidence in the same
delivery under [DN-0077][parity]. Keep `evaluator` as the default build option.

### Hosted LLVM retirement

Retire `ash build --backend llvm` and its private Rust-host entry after
qualifying the standalone replacement against the parity and retained
coverage gates in DN-0077. `ash build --backend standalone` is the LLVM
build path on x86-64 GNU. It links generated objects, the platform startup
and the declared native inputs. [PR #334](https://github.com/dikini/ash-lang/pull/334)
retained the retirement on `main`. The evaluator keeps its checked Core
image and typed bridges. Original benchmark receipts retain their
backend and compiler revision. [Retirement evidence][retirement]

## Context

The closed Boolean map/fold prototype establishes an executable path with
concrete closures and managed data. The final link uses the GNU startup and
libc. The measured prototype executes the whole workload in about 0.115 ms
in process, with ordinary construction and teardown.

## Verification

Compare the qualified source through Core, post-Core execution and the real
build path. Audit final link inputs and inspect the emitted operations. Keep
the full map/fold workload as the timing and allocation baseline.

[parity]: ../design/DN-0077-standalone-llvm-core-parity.md#parity-target

[diagnostics]: AD-0010-human-diagnostic-presentation-and-localization.md

[retirement]: ../tasks/TASK-0077-standalone-llvm-builds.md#retained-integration
