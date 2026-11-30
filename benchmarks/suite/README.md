# Ash benchmark suite

The suite measures built Ash evaluator hosts, standalone LLVM executables,
optimized C and Rust, CPython, and TypeScript emitted by `tsc` and run by
Node.js. Both Ash lanes build from the same compiler revision and use the
same source bytes for each common case. The [CLI guide][cli] and
[AD-0013][host-decision] define the evaluator build.
[AD-0018][standalone-decision] governs standalone LLVM.

The [reference catalog](reference.json) pins
`ad18b203dd1769724f4eea94fc3ac1e99f6593e0` of the Programming Language
Benchmarks repository for definitions, sources, inputs and fixture outputs.
The [reference site][reference] identifies an older CI run. All results here
come from local measurements. The [Ash catalog](ash.json) retains the pure
and graph cases. The [assessment and roadmap](assessment.json) gives all six
lane statuses and the evidence and acceptance check for each gap.
The [specification][spec] governs language claims. The roadmap proposes
work and records evidence without defining Ash behavior.

## Run locally

Run from the repository root on Linux x86-64 GNU with the Rust toolchain in
[`rust-toolchain.toml`][rust-pin], cached Cargo dependencies, GNU
`/usr/bin/time`, Clang, Opt, LLVM objcopy and LLVM ar 21.1.8, CPython 3.12.9,
and Node.js 24.0.1. Put the tools on `PATH` and keep other heavy work off the
machine.
Install TypeScript 5.9.3 from the [lockfile][ts-pin] once:

```sh
npm ci --prefix benchmarks/suite/toolchain --cache target/bench-npm-cache
```

Use a new output directory for each invocation. The runner builds the
compiler using a compatible Cargo cache, then compiles both Ash lanes through
`ash build`. Compiler sources and build inputs must match the checked-out
revision. To reproduce the saved run at its original compiler revision, keep
the suite files with the compiler and runtime tree at
`33b18b815e32533f1a7179a1f696c5dfe319e828` and pass that SHA with
`--ash-revision`. Omitting the option measures the current compiler sources
and records their revision.

```sh
# Two measurement rounds on Fibonacci and Boolean map/fold.
python3 -B benchmarks/suite/run_suite.py smoke --output target/bench-smoke

# One warmup and five measurement rounds per case and lane.
python3 -B benchmarks/suite/run_suite.py full --output target/bench-full

# Check the two build profiles and their failure boundaries.
python3 -B benchmarks/suite/run_suite.py probes --output target/bench-probes
```

Each command accepts repeatable `--case CASE_ID`. The full run includes
implemented upstream sizes and verification fixtures. Use `taskset -c CPU`
to fix affinity. The retained measurements use CPU 4 on the same host. See
`--help` for tool paths, seed, sample counts, deadlines and the shared Cargo
cache. Missing or mismatched versions are toolchain findings. The runner
preserves failed invocations and returns a nonzero exit status if a
measurement case fails. A probe receipt preserves negative findings and
successful controls.

## Measurement and correctness

The suite reuses the [original timer][pure] and [graph input generator and
route oracle][search]. A recorded seed shuffles lane order for each case and
round. Each sample starts a fresh process. C uses
`-O3 -std=c17 -ffp-contract=off`, Rust uses optimization level 3, Python runs
with `-I -B`, and TypeScript uses strict ES2022 CommonJS emit. Execution
includes process startup, runtime initialization, the workload, result
output and teardown.

The build boundary includes compiler startup, compilation, linking where
applicable and publication. TypeScript emit has its own samples. Python
compilation is part of execution. Initial Ash compiler preparation has its
own receipt entry. Evaluator builds share a Cargo dependency cache.
Standalone builds invoke LLVM and the native linker. The evaluator prints
the result value. The standalone oracle also checks the displayed type.

The monotonic wall clock and Linux `wait4` user and system CPU include the
GNU time monitor. GNU time reports peak RSS in KiB, including waited-for
descendants where the platform reports them. Concurrent process memory
does not sum in this metric. Receipts keep the exit status, stdout, stderr,
elapsed time and resources for every invocation, including warmups and
failures. Validation runs after process exit. SHA-256 records identify the
compiler, runner, toolchain, workload sources and artifacts. The graph
receipts embed the generated Ash input modules.

Ratios use valid pairs from the same round, case, receipt and measurement
boundary. Each table shows per-lane medians. The fixed-input Ash greeting is
an explicit adaptation. It returns a preformatted source literal and the
host renders a quoted String. The upstream greeting consumes a runtime
argument. The four nsieve ports use the same initialized byte flags and
marking order. CPython uses a bytearray in place of the upstream list. The
coroutine sieve retains producer progress and visits prime filters in
installation order. The four ports drive those stages with a synchronous
control loop. An [independent oracle](oracles.py) uses an odd-only sieve.

## Observed Ash boundaries

The native stdout probe writes two bytes and a newline before the program's
Unit observation. The upstream hello case requires one unquoted greeting.
The argv probe reads a live positional argument through a linked GNU startup
adapter in the evaluator. Standalone checks for `invocation.usage` before
Ash evaluation because its startup accepts only diagnostic options.

The remainder probes compare the canonical U32 operation and a typed native
call. The float probe links the provider's `libm.so.6` dependency explicitly.
The tail and non-tail probes exercise recursion through 600 steps.
Every probe records the operation and input in its [definition](probes/cases.json).
The saved hosted LLVM receipts and assessment describe their original
backend and compiler revision. New receipts identify standalone separately.

## Build the dashboard from saved receipts

```sh
python3 benchmarks/suite/dashboard/build.py
python3 -m http.server 8080 --bind 127.0.0.1 --directory benchmarks/suite/dist
```

Open `http://127.0.0.1:8080`. The static build uses the catalog, assessment
and JSON files in [receipts](receipts/). To view another local run, copy its
`receipt.json` into a directory with any other receipts you want to view
and pass that directory with `--receipts`. The generator copies the raw
receipts and hash-matching sources into the output directory.

The optional [Vercel configuration][vercel] invokes the same static build
from the repository root. It reads previously collected JSON and generates
the dashboard. Benchmark execution, toolchain preparation and measurement
happen on a local machine or dedicated runner. The dashboard was built and
checked locally.

[spec]: ../../spec/README.md
[cli]: ../../docs/tools/ash.md#building-an-executable
[host-decision]: ../../docs/decisions/AD-0013-generated-native-bridges-and-program-builds.md
[standalone-decision]: ../../docs/decisions/AD-0018-standalone-llvm-builds.md
[rust-pin]: ../../rust-toolchain.toml
[ts-pin]: toolchain/package-lock.json
[pure]: ../pure/README.md#measurement-boundaries
[search]: ../search/README.md
[reference]: https://programming-language-benchmarks.vercel.app/
[vercel]: ../../vercel.json
