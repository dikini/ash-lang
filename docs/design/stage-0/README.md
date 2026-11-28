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

## Retention

Keep the measurements with [DN-0072][note] as evidence for the original
closed Boolean prototype. The production qualification uses the same
fixtures and public build phases. The test-only graph executor supplies an
independent comparison with Core and the executable.

[note]: ../DN-0072-stage-0-native-executable-requirements.md
