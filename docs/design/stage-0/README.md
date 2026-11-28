# DN-0072 Boolean map/fold prototype

The standalone backend lowers independently validated Effect Core. It builds
one typed graph with explicit branches, record accesses,
and call and reservation success and failure edges. The reference executor and
LLVM emitter consume that graph. The reference executor and qualification
harness are compiled for Rust tests.

## Run

Run from the repository root on x86-64 GNU with Clang 21, Opt 21, and GNU
binutils. The probe retains the generated LLVM, objects, link maps, and
executables in the output directory.

```sh
ASH_DN0072_OUTPUT="$PWD/target/dn0072" RUSTC_WRAPPER= \
    cargo test --offline --lib -j 1 build::stage0::probe \
    -- --ignored --nocapture
```

The full program returns `false` and the capturing callback program returns
`true` across Core, the graph executor, and the standalone binaries. The
failure run injects a reservation refusal at the first nullary construction in
each lane. Core and the graph report `runtime.storage-reservation-failed`.
The native executable reports the same reason, writes no result, and exits
with status 2. The generated object imports only C library operations. The
probe verifies each generated LLVM module, checks the object and library
inputs in the link map, and checks the executable's shared dependencies.

The polymorphic fixture uses the same identity body at Boolean and managed
nominal types. The interface fixture exercises resumption, decline, and
forwarding. The scoped native fixtures compare both the result and the
acquire, read, and release sequence against Core and the graph executor.
They exercise a successful foreign read and a null reply. The combined
fixture keeps the resource live through an interface-backed handler.

The full graph reserves 3,931 backing records. Core retains 2,082 heap cells
in its equivalent run. Those counts measure different things. Core can reuse
nullary values and prepare some call arguments without publishing a tuple.
The prototype keeps source tuple and constructor reservations explicit. The
capturing callback uses two native reservations, one for its captured Boolean
and one for its call argument tuple.

## Prototype comparison

Before adding the build option and call-depth check, we measured the full
400-element fixture on Linux x86-64 GNU with Clang 21.1.8 and the matching
release Ash runtime. Whole-process figures are medians of 40
interleaved samples on one CPU. In-process figures are medians of 11 batches.
Each batch includes list construction, traversal and teardown.

| Lane | Whole process | In process |
| --- | ---: | ---: |
| Core | 11.59 ms | 2.74 ms |
| Hosted LLVM `-O2` | 5.96 ms | 3.46 ms |
| Standalone LLVM `-O2` | 1.43 ms | 0.115 ms |
| Standalone LLVM `-O3` | 1.35 ms | 0.115 ms |

The Core command includes source compilation. The in-process Core lane
reuses validated Core. The hosted in-process lane runs admission and image
restoration on each invocation with the generated `-O2` object and matching
release runtime. The timed path took about 0.41 ms to reach its LLVM entry and
spent about 2.69 ms inside it. The standalone in-process lane sends its
result to a C observer in the timing harness. A process that starts and
prints the same result through libc takes 1.12 ms on this host.

An allocator interposer in separate runs counted 3,932 `malloc` calls for
the standalone executable and 23,754 for the hosted executable. In the
standalone refusal run, both successful allocations were freed before exit.
The standalone binary also ran with copies of the GNU loader and libc.
Raw samples and input hashes are in `target/dn0072-baseline/`.

## Production comparison

After the native resource stage, a paired run of the full Boolean workload
at `-O2` measured 2.41 ms per process for the production path and 2.34 ms
for the original prototype. The corresponding in-process batch medians
were 0.207 ms and 0.258 ms. Both used the same fixture and C observer,
with construction and teardown included. This run uses its own paired
baseline. Raw samples are in
`target/dn0072-final-cli/boolean/timings.json`.

The later Int and collection slices retain the original Boolean control.
A paired run measured 1.73 ms per process after both slices and 1.68 ms on
the hardened checkpoint. Each lane ran 40 timed samples with interleaved
order. Raw samples and hashes are in `target/dn0072-collections/`.

### Four-way baseline

The integrated tree at `7b78c6e1` built the release compiler and both native
lanes. Each execution sample started a fresh process. There were 40 measured
runs per lane on one CPU, with five warmups and interleaved lane order.
Core includes source checking. In the separate prepared Core column, each
measurement starts from the already checked program and includes observation
and teardown. CPython uses `-I -B`.

Median execution times are in milliseconds.

| Workload | Core CLI | Prepared Core | Hosted LLVM | Standalone | CPython |
| --- | ---: | ---: | ---: | ---: | ---: |
| Fibonacci 22 | 14.93 | 7.11 | 4.71 | 7.24 | 19.78 |
| Factorial 400 | 7.71 | 0.25 | 3.72 | 2.61 | 16.43 |
| Boolean map/fold | 12.29 | 2.75 | 6.99 | 2.61 | 16.75 |

Build times are in seconds. Allocation counts cover whole process runs.

| Workload | Hosted build | Native build | Core | Hosted | Native | CPython |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Fibonacci 22 | 1.073 | 0.288 | 18,579 | 1,753 | 57,314 | 3,750 |
| Factorial 400 | 1.044 | 0.268 | 16,741 | 2,752 | 1,185 | 3,745 |
| Boolean map/fold | 1.083 | 0.175 | 44,912 | 24,437 | 3,932 | 3,827 |

Each build time is one sample after the 392-second hosted cache warmup.
Allocation counts are intercepted calls to `malloc`, `calloc`, and `realloc`
from separate, untimed runs. CPython's internal object allocator can serve
many objects through a single intercepted call. The receipt retains the
individual allocation and free counts alongside executable and input hashes.
The standalone Fibonacci module reserves one argument tuple per call.
Its recursion makes 57,313 calls, accounting for 57,313 managed allocations.
Raw data are in `target/dn0072-four-way/baseline.json`.

### Generic list search

The [search fixture](list_search.ash) uses one generic `contains` body with
captured predicates at `Bool` and a nominal type. Its probe compares Core,
the original and transformed graphs, and the standalone executable. It
checks empty, miss, early-hit and late-hit outcomes. A test-only constructor
refusal distinguishes reaching a marked item before a hit from skipping it
after a hit. The original and transformed graphs agree on reservation counts.

The transform selects direct self-calls whose success continuation returns
the same value. LLVM verifies the `musttail` call after the original argument
preparation and logical depth check. The pinned `-O2` build has a local
backedge in the search body. Before the transform the same function contains
a machine call to itself. The depth refusal fixture uses the transformed path.

In 60 paired fresh-process samples, 64 searches of a 381-element list took
3.90 ms before and 3.77 ms after the transform. Both binaries made 49,598
intercepted allocation calls. The bootstrap interval for the median paired
time ratio was 0.963 to 0.978. The Fibonacci and factorial executables were
byte-identical across the transform. The Boolean map/fold ratio interval
was 0.984 to 1.013. Raw samples, the long fixture, and disassembly are in
`target/dn0072-search-planning/`.

At the search-only checkpoint, the ordered backtracking fixture reached the
nominal entry boundary. A Boolean wrapper reached the generic callback
layout boundary because the binary equality callback's tuple layout changed
at instantiation. Core and CPython agreed on the ordered route. At 4,104
vertices their fresh-process medians were 905.8 ms and 50.5 ms, respectively.

### Direct tuple arguments

The standalone compiler can use Core's checked tuple-parameter plan for a
known call with a fresh tuple. The native entry receives the fields as typed
operands. It shares one entry across admitted rank-1 instantiations. An
existing tuple, an indirect call, or a callee that captures the whole tuple
uses the managed representation. Each fresh argument preparation pays
`2 * arity + 1` work before the first operand. The compiled depth check
follows the last operand.

The [mixed fixture](direct_arguments.ash) covers captured callable fields,
shared Boolean and nominal instantiations, and both direct and boxed calls.
Its work refusal probe distinguishes argument preparation from the first
operand's allocation. The [order fixture](argument_order.ash) completes the
left operand's native acquire, read, and release before a forced storage
refusal in the right operand. Core, the graph, and the linked executable
agree. The generic search test exercises the split signature on its verified
tail transfer.

Median standalone process times are from 60 interleaved paired samples.
Both lanes use the pinned `-O2` build. Allocation counts come from separate
interposed runs. The before lane is the integrated search checkpoint.

| Workload | Before (ms) | After (ms) | Allocations before | Allocations after |
| --- | ---: | ---: | ---: | ---: |
| Fibonacci 22 | 7.48 | 4.01 | 57,314 | 1 |
| Factorial 400 | 1.53 | 1.48 | 1,185 | 784 |
| Boolean map/fold | 1.46 | 1.35 | 3,932 | 2,483 |
| Long generic search | 4.72 | 2.92 | 49,598 | 25,149 |

The Fibonacci LLVM worker receives two `i64` operands. Its 57,313 managed
argument-tuple reservations are gone. Raw timings, allocation and free
counts, and executable hashes are in
`target/dn0072-arguments-plan/comparison.json`.

The direct argument checkpoint retained both backtracking admission
boundaries. The native entry needed to observe a nominal route, and the
Boolean wrapper reached the typed layout boundary at the binary equality
callback. Further down `walk`, `choose_with` needed a nested tuple as its
generic context and an instantiated `walk_edge` callable.

### Ordered graph backtracking

The unchanged graph benchmark checks the full route and `Miss` against Core.
The standalone executable uses canonical tuple word slots for binary
callbacks and passes an opaque tuple as the recursive context. The checked
closed result type supplies its renderer. Resource refusal during rendering
leaves stdout empty. The link maps contain the emitted program, the compiler
integer helper, and platform startup and library inputs. The executables
require libc as their only shared dependency.

The release run at `661a65fe` used nine timed samples and two warmups per
lane. Each depth uses the same input and validates each result. The extra
miss vertex is the isolated goal. The table reports fresh-process wall
medians in milliseconds. Core CLI includes source checking.

| Goal | Vertices | Core CLI | Hosted LLVM | Standalone | CPython |
| --- | ---: | ---: | ---: | ---: | ---: |
| Hit | 72 | 25.9 | 12.6 | 3.1 | 17.4 |
| Hit | 520 | 80.0 | 80.9 | 4.7 | 18.4 |
| Hit | 4,104 | 583.0 | 716.3 | 17.2 | 29.7 |
| Miss | 73 | 26.4 | 13.4 | 3.0 | 17.2 |
| Miss | 521 | 79.2 | 81.8 | 5.0 | 19.1 |
| Miss | 4,105 | 577.7 | 712.1 | 17.6 | 29.1 |

The 4,104-vertex hit made 233,667 intercepted allocation calls in
standalone, 3,097,006 in Core CLI, and 3,903,767 in hosted LLVM. Allocation
counts come from separate interposed runs. CPython's internal allocator
serves many objects through a single intercepted call. Standalone builds
took 0.39–0.40 seconds. Hosted LLVM builds took 1.18–1.21 seconds after the
first build populated the matching runtime cache in 381 seconds.

In 60 paired standalone control samples, Fibonacci improved from 3.86 ms
to 3.68 ms. The paired intervals for factorial, Boolean map/fold, and long
generic list search each span no change. The controls retained their
allocation counts. Raw graph, build, and allocation receipts are in
`target/dn0072-backtracking-benchmark/`. The control receipt is
`target/dn0072-backtracking-plan/controls.json`.

### Core type substitution on the graph benchmark

The profiler prepared checked Core once and timed evaluation and result
teardown separately. The largest hit and miss spent about 96% of those two
phases in evaluation. Allocator routines accounted for about 9% of sampled
evaluation CPU. The interpreter loop and return dispatch accounted for about
a quarter. Call stacks attributed 39% of sampled evaluation allocations to
copying callable provenance, 23% to lexical binding extension, and about 21%
to structural type substitution. Tuple assembly and publication together
accounted for about 7%. Most frees happened during evaluation.

Commit `4c85f50c` puts the temporary type-substitution stacks inline for
shallow traversals. The same traversal charges logical work and reserves
spill capacity fallibly for larger types. Reconstructed values keep their
existing ownership, and tuple and row fields retain source order.

On the 4,104-vertex hit, checked-Core evaluation fell from 505.9 to 481.1 ms.
The 4,105-vertex miss fell from 509.0 to 479.3 ms. The median paired changes
were −4.6% and −6.0%. Evaluation allocator calls fell 13.8% in each case,
from roughly 2.99 million to 2.57 million. The evaluation CPU samples
in allocator routines fell to 5–6%. Result teardown took about 21.3 ms
instead of 20.4 ms for each case, with the same free counts.

The fresh-process comparison used 15 paired samples per case and two
warmups. Medians are in milliseconds. Core CLI time includes source
checking. Each execution reproduced the exact first route or `Miss`.

| Goal | Vertices | Core CLI | Hosted LLVM | Standalone LLVM | CPython |
| --- | ---: | ---: | ---: | ---: | ---: |
| Hit | 72 | 26.1 → 24.6 | 12.0 → 11.6 | 1.5 → 1.6 | 16.2 |
| Hit | 520 | 80.5 → 76.8 | 80.8 → 78.4 | 3.1 → 3.0 | 17.4 |
| Hit | 4,104 | 598.2 → 576.7 | 739.5 → 719.7 | 15.8 → 16.0 | 28.9 |
| Miss | 73 | 26.4 → 25.0 | 12.6 → 11.9 | 1.7 → 1.5 | 15.7 |
| Miss | 521 | 81.7 → 77.6 | 82.2 → 79.7 | 3.1 → 3.0 | 17.5 |
| Miss | 4,105 | 594.8 → 571.8 | 727.1 → 722.1 | 16.0 → 15.8 | 28.8 |

The 95% paired intervals show improvement in every Core CLI case and four
hosted LLVM cases. The remaining hosted intervals span zero. All six
standalone binaries rebuilt byte-for-byte identically, and all six standalone
timing intervals span zero. Callable provenance remains the largest sampled
evaluation allocation category. The largest Core CLI cases still take
about 20 times the CPython time.

Raw timings, fixture and executable hashes, and phase profiles are in
`target/dn0072-core-search/`. The fresh-process baseline uses the previous
benchmark binaries from before the import-only standalone renderer repair.

### Callable provenance prototype

Commit `f7562262` stores the provenance node ID in each evaluator closure.
The closure already owns the checked arena. Ordinary closures borrow the
origin of the executed function node. Pure recursive closures whose type
abstraction was erased borrow the original initializer's origin. The
generator failure had identical exit status and JSON diagnostics, including
its source labels. The focused tests checked both original-node identity and
refusal of the same numeric node index in a different arena.

This prototype tests the coordinate representation discussed in
[DN-0071](../DN-0071-block-lowering-experiment.md#search-allocation-results).
It replaces the public Rust field `Closure.origin` with
`Closure::origin() -> Option<&Origin>`. Callers that need an owned copy can
use `closure.origin().cloned()`. The private coordinate also removes
external struct literal construction and direct origin writes. The follow-up
adopts this Rust inspection API.

The x86-64 release layout went from 96 to 72 bytes for `Closure` and from
96 to 80 bytes for `Value`. Evaluation allocator calls on each largest
graph fell 45.4%, from about 2.57 million to 1.41 million. Result teardown
frees fell from about 490,000 to 207,000. Lexical environment extension
accounted for 48.4% of the remaining sampled evaluation allocations on the
largest hit.

Prepared Core evaluation fell from 480.1 to 415.6 ms on the largest hit and
from 471.6 to 412.4 ms on the largest miss. Teardown fell from 20.9 to
8.7 ms and from 20.4 to 8.5 ms, respectively. On polymorphic map/fold,
prepared Core evaluation fell from 117.0 to 107.2 ms. That control runs
map and fold over 400 values 32 times and yields `21656800`.

The fresh-process comparison used 15 paired measurements and two warmups
per case. Medians are in milliseconds. Core CLI includes source checking.
Each execution checked its complete route, `Miss`, or map/fold result.

| Case | Core CLI | Hosted LLVM | Standalone LLVM | CPython |
| --- | ---: | ---: | ---: | ---: |
| Hit, 72 vertices | 25.9 → 23.6 | 11.5 → 10.0 | 1.8 → 1.9 | 16.5 |
| Hit, 520 vertices | 77.2 → 68.5 | 77.0 → 56.9 | 3.2 → 3.3 | 17.2 |
| Hit, 4,104 vertices | 570.1 → 491.8 | 707.5 → 495.5 | 15.6 → 15.7 | 28.6 |
| Miss, 73 vertices | 25.4 → 23.7 | 11.9 → 10.1 | 1.7 → 1.6 | 16.0 |
| Miss, 521 vertices | 79.3 → 69.6 | 78.0 → 56.4 | 3.5 → 3.2 | 17.9 |
| Miss, 4,105 vertices | 567.7 → 497.7 | 717.0 → 498.2 | 15.5 → 15.5 | 28.2 |
| Polymorphic map/fold | 142.4 → 127.9 | 194.1 → 141.2 | 6.0 → 6.3 | 26.2 |

The 95% paired intervals show improvement in all Core CLI and hosted LLVM
cases. All seven standalone executables rebuilt byte-for-byte identically.
The largest Core CLI cases still take 17–18 times the CPython time.
Raw timings, input hashes, diagnostic comparisons, and profiles are in
`target/dn0072-callable-origin/`.

### Grouped match bindings

The largest graph hit entered match binding 161,902 times in the debugger
run. In 77,860 matches, four binders held one captured environment. In 6,151
matches, five binders held two. The polymorphic map/fold control produced
25,600 compact pairs and 97 matches with zero bindings.

Commit `2d1d9175` groups three to eight bindings when they carry at most
one captured environment. One lexical entry owns a buffer reserved for the
full group. An eligible four-binder match uses two binding allocations
where it previously used four. The containing entry stays at 128 bytes
in the x86-64 debug layout. Lexical lookup retains old slot addresses and
charges each logical binder visit. The group supplies at most one captured
root to the existing iterative teardown, alongside its lexical parent.

The largest hit made 155,720 fewer evaluation allocator calls
(`1,405,916 → 1,250,196`), matching the prediction from the debugger count.
The largest miss saved 155,740 calls. Both reductions round to 11.1%.
The Core CLI, prepared evaluation, and teardown intervals span zero on
both largest inputs. Teardown free counts stayed at 207,013 for hit and
207,047 for miss. A nested match that returned a capturing closure produced
`42 : Int` on both revisions. Focused tests checked addresses and work
refusals, fallible group reservation, and teardown on a 256 KiB stack.

Fresh-process medians are in milliseconds. Each case used 15 pairs and two
warmups. Core CLI includes source checking. All lanes reproduced the full
route, `Miss`, or map/fold result.

| Case | Core CLI | Hosted LLVM | Standalone LLVM | CPython |
| --- | ---: | ---: | ---: | ---: |
| Hit, 72 vertices | 23.7 → 24.8 | 9.8 → 9.5 | 1.6 → 1.6 | 16.1 |
| Hit, 520 vertices | 69.1 → 70.2 | 57.7 → 54.4 | 2.8 → 3.0 | 17.4 |
| Hit, 4,104 vertices | 496.3 → 500.3 | 500.7 → 474.2 | 15.7 → 15.7 | 28.4 |
| Miss, 73 vertices | 25.5 → 25.1 | 9.9 → 10.3 | 1.5 → 1.6 | 16.4 |
| Miss, 521 vertices | 69.2 → 69.1 | 57.0 → 54.6 | 2.9 → 3.0 | 17.3 |
| Miss, 4,105 vertices | 495.3 → 494.2 | 496.4 → 476.5 | 15.7 → 16.1 | 28.3 |
| Polymorphic map/fold | 129.7 → 127.8 | 138.3 → 138.9 | 5.9 → 5.8 | 25.5 |

Hosted LLVM improved on the medium and large graphs. Its median paired
changes on the largest hit and miss were −4.8% and −3.7%. Both map/fold
intervals span zero for Core CLI and hosted LLVM. The initial small-hit Core
CLI slowdown reversed in a separate 60-pair repeat. All seven standalone
executables rebuilt byte-for-byte identically.

Raw timings, the small-hit recheck, debugger counts, and allocation and CPU
profiles are in `target/dn0072-match-bindings/`.

## Retention

Keep the measurements with [DN-0072][note] as evidence for the original
closed Boolean prototype. The production qualification uses the same
fixtures and public build phases. The test-only graph executor supplies an
independent comparison with Core and the executable.

[note]: ../DN-0072-stage-0-native-executable-requirements.md
