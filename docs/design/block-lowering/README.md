# DN-0071 reference cases

[DN-0071](../DN-0071-block-lowering-experiment.md) governs this isolated
experiment. [cases.json](cases.json) pins the inputs, expected observations,
compiler baseline, target, and tool versions. The checked arithmetic and
coalesced-slot controls use pinned copies by content hash of the existing
repository fixtures. The fixed handler matrix covers all eight inputs.
The fold uses both seeds for each list, including a shared tail and a
3,003-node list. Empty and singleton cases exercise all four XOR inputs.

Run the reference lane from the repository root on Linux x86-64. Use a release
Ash binary built from the reference revision and the recorded LLVM toolchain.

```sh
cargo build --offline --locked --release --bin ash
python3 -B docs/design/block-lowering/verify.py --ash target/release/ash
```

The runner generates each Ash entry from the workers and case manifest. It
also assembles and verifies [reference.ll](reference.ll), builds it at
`-O0` and `-O2`, and calls the workers through private test adapters.
The manifest's expected observations govern each lane independently.

## Boolean fold lowerer

Add `--lower-fold` to run the Core-to-block-to-LLVM lane.

```sh
python3 -B docs/design/block-lowering/verify.py --ash target/release/ash --lower-fold
```

A test-only module uses the normal file compiler and selects the fold by its
resolved entry-module binder. It checks the tail call and constructor shapes
and derives XOR from the selected helper's four Boolean cases. The block
validator checks scope, dominance, edge types, constructor refinement, and
membership of each recorded node in the input Core arena. The interpreter
and emitter both require that validator's result.

The runner compares all 14 fold inputs with Core and both native builds.
It also checks two invalid block programs, rejects a changed helper truth
table, and admits the same helper under a different name. The emitted
worker has one loop with scalar and cursor `phi` nodes. The test checks for
a backedge and the absence of calls and allocation or store instructions
in the worker. List preparation remains in the harness.

## Checked I32 chain lowerer

Run the checked chain through Core, the block interpreter, and emitted LLVM.

```sh
python3 -B docs/design/block-lowering/verify.py --ash target/release/ash --lower-chain
```

The lowerer admits the canonical `i32_handle` and reuses Core's authenticated
direct-call metadata for checked add and multiply. A checked result can flow
only along a success edge. Both overflow edges return the private
`(false, 0)` result. The validator rejects forwarding a checked result along
a failure edge and requires each checked opcode to match its recorded Core
site. Admission rejects a different checked operation and a same-typed
wrapper around the handler.

The six pinned inputs cover success, both overflow sites, and signed
extremes. The Core trace observes entry to the add and evaluation of the
multiply's right operand. The block interpreter records each checked
operation, and an instrumented LLVM variant records each checked block
entry with a volatile byte store. On add overflow all three observations
show that the multiply path was skipped. Both LLVM variants run at
`-O0` and `-O2`. The nested-boundary and division-order fixture still runs
against Core as a reference control.

On the pinned LLVM 21.1.8 x86-64 toolchain, the uninstrumented `-O2`
assembly branches on add overflow before the multiply instruction.

The same command also checks four runtime triples for the widened-byte worker.
The lowerer verifies the `U8` operands and the exact canonical conversion
path in Core, and emits three typed zero extensions. The validator rejects a
widening from the wrong scalar type. The optimized worker has no overflow test,
while both checks remain in the unrestricted worker.

Three constant adapters pass the pinned success, add-overflow, and
multiply-overflow inputs to the unrestricted worker emitted from Core. Native
results agree with Core at both optimization levels. At `-O2` each adapter
stores and returns the expected constants without evaluating the chain.

## Fixed handler through ordinary calls

Run the fixed handler through Core, the block interpreter, and emitted LLVM.

```sh
python3 -B docs/design/block-lowering/verify.py --ash target/release/ash --lower-handler
```

The lowerer follows the validated fixed entry's single slot and the selected
method's Core binder. The test observes the published slot key and checked
method mapping before Core validation, then matches both binders in validated
Core. Admission checks the runner, identity finish, and success captures.
The block program retains separate dispatch, method, and success functions.
Dispatch stores the Boolean mask in the environment and
passes the success code and environment together. The method calls through
the closure on its accepting branch. Its declining branch returns directly.

The runner checks all eight pinned inputs through the block interpreter and
through emitted LLVM at `-O0` and `-O2`. It checks the call and capture shape
before LLVM optimization. The tests also change the Core decline value,
reject a nonidentity finish, a parameterized slot, and a call whose closure
operand has the wrong type. A second effect backed by the same method leaves
the exact checked slot selection intact. The equal-key case remains
a Core reference control for separate published slots.

## Local success continuation

The same `--lower-handler` run checks the ordinary-call baseline and the
block rewrite against Core on all eight inputs. The rewrite inspects the
validated handler program. It requires dispatch to return the method call's
result, and the method to pass its reply to the known success closure in
tail position or return a Boolean directly. The success body reads one
Boolean capture and computes XOR. A successful rewrite branches to that
body with the reply and the mask as block arguments. The decline branch
still returns the original Boolean. Both variants run through the block
interpreter and the LLVM verifier and execute natively at `-O0` and `-O2`.

Two validated block IR controls keep the ordinary call path. One method
returns the success closure before dispatch invokes it, so the closure
escapes the method while its dispatch-owned environment stays alive. The
other method computes XOR after resuming, so the success call is non-tail.
The probe checks the retained call instructions and both controls'
results in the block interpreter and native execution.

LLVM 21.1.8's `default<O2>` pipeline reduces both emitted dispatch workers
to an XOR, a select, and a return.

## Handler benchmark

From the repository root on Linux x86-64 with LLVM 21, run:

```sh
python3 -B docs/design/block-lowering/benchmark.py /tmp/ash-dn0071-benchmark
```

Use a new output directory. The runner pins itself and its children to the
first available logical CPU. Pass `--cpu` to select another. It uses the
release Rust test harness for Core and the block interpreter. Clang compiles
the emitted workers separately from the native timing loop and integer ABI
adapters. Each native build verifies all eight inputs before the timed loop
and checks the accumulated result afterward.

The runner times repeated execution separately from source preparation and
one-shot execution. The report contains raw samples in nanoseconds, summary
medians and ranges, and the worker object sizes and call counts. The output
directory also retains the generated source, emitted and optimized LLVM,
disassembly, and Clang stack reports. The [measured comparison][comparison]
defines the scope of each measurement.

[comparison]: ../DN-0071-block-lowering-experiment.md#measured-handler-comparison

## Shared handler follow-up

The [shared handler fixture](shared-handler.ash) gives both wrappers one
fixed request and one checked method. The [case manifest][shared-cases]
pins all 32 inputs and results and the reply on each accepting path.

```sh
python3 -B docs/design/block-lowering/verify.py --ash target/release/ash --shared-handler
```

The check follows both Core callers through the same published slot to the
checked method binder.

[shared-cases]: shared-handler-cases.json

Both lowered dispatch entries share the validated method and retain their
own success functions. The block check observes each input separately and
compares the success entry count with the Core trace. It compares each
transferred reply with the pinned payload. A malformed call operand must
fail independent block validation.

The shared native check assembles both emitted IR modules and verifies a
linked copy of their common method signature. It then compiles the caller
and method objects independently at both optimization levels. The
combined-module control gives LLVM visibility into both bodies while
keeping the method's hidden linkage. Both builds use the same integer ABI
adapter.

The local form rewrites the ordinary graph before emission. Both callers
use one method that returns a byte containing a tag and the reply or
final answer. Instrumented builds count success entries and capture
the received reply outside the timed workers. Escaping, repeated, and
non-tail block controls retain the ordinary path. The validator refuses
a reply argument on the final-answer edge.

The `Done(true)` control changes the decline arm in the source fixture.
For both callers, all declining inputs must return true. Core, the two
block variants, and the instrumented native builds at `-O0` and `-O2`
must observe zero success entries for each decline.

Run independent release measurements with fresh output directories.

```sh
python3 -B docs/design/block-lowering/benchmark_shared.py /tmp/ash-dn0071-shared-1
python3 -B docs/design/block-lowering/benchmark_shared.py /tmp/ash-dn0071-shared-2
```

The runner uses accepted, declined, and mixed batches in manifest order and
alternates the ordinary and local timing order within each optimization
level. The output retains raw timings, paired deltas, linked disassembly,
and split optimized LLVM. Native timing includes the common C input loop
and integer ABI adapter. The correctness checks instrument separate builds.
