# DN-0071: Block lowering for calls, failures, and continuations

- ID: `DN-0071`
- Status: exploring
- Related: [DN-0045](DN-0045-native-compilation-and-interactive-execution.md),
  [DN-0066](DN-0066-c-machine-numerics.md),
  [DN-0070](DN-0070-interface-backed-effects-and-handlers.md),
  [AD-0007](../decisions/AD-0007-typed-core-dialects.md),
  [AD-0013](../decisions/AD-0013-generated-native-bridges-and-program-builds.md)

> This note records the opt-in production LLVM profile and its
> experiments. The specification governs current Ash. [AD-0013][production-native-builds]
> records the production architecture. Tagged returns remain a proposal.

## Production LLVM backend proposal

The initial Linux x86-64 GNU backend starts from the independently
validated Core produced by the file compiler. It lowers ordinary
applications to calls and lexical control to LLVM blocks, then links an
LLVM object through the native build path. The Core evaluator remains the
default and the reference for behavior.

### Entry, admission, and build

Select LLVM with `ash build --backend llvm`. The default build uses the
evaluator host and its existing tool requirements.

```sh
ash build --backend llvm --output program entry.ash
```

The initial target is `x86_64-unknown-linux-gnu`, qualified with LLVM 21.1.8.
An explicit LLVM build reports unsupported Core, target, or toolchain as a
build refusal. Source errors keep their existing diagnostics. A later tool or
linker failure retains its diagnostic log and preserves the destination.
[Current tool contract][production-tool]

```text
driver, file compilation with checked linkage
    -> CompiledProgram with validated Core and source provenance
build, LLVM preparation
    -> admit the entry and required definitions and initializers
    -> lower and validate the typed operations and call signatures
    -> prepare LLVM blocks and the matching generated host
build::build_prepared
    -> verify LLVM SSA, compile the object, link the host, publish the executable
executable
    -> prepare runtime state, call the compiled entry, report the result
```

- The driver supplies checked binders, types, call and capture facts, and source
  provenance. Resolve lowering targets by these facts. Start with the closed
  Effect Core profile needed by the file compiler. Classify the input at
  preparation and check the entry, every reachable callee, and every initializer
  that executes. Stateful startup and opaque or unsupported calls require an
  admitted lowering or an explicit build refusal. [Core boundary][production-core]
- The lowerer checks the input types, call signatures, authenticated checked
  operations and selected handler binders. The LLVM verifier checks the
  emitted SSA, including dominance and edge inputs. Known callees use
  direct calls. Admitted function values use an ordinary call with their
  certified environment. The compiler emits the supported Ash code in one
  LLVM module.
- Preparation produces a matching object and generated host. The synchronous
  C entry takes an opaque host state and its runtime callbacks. Its
  private 64-bit result carries a Boolean or signals terminal failure. The
  host checks the result and reports the original structured runtime cause
  where available. The generated host owns the native call and the state
  remains live through the entire invocation.
  [Observation rules][production-observation]
- The build uses the existing publication and cleanup path. It keeps the
  generated host, LLVM input, object and tool diagnostic log. Clang compiles
  at `-O2` for the target in the LLVM module. The executable runs with its
  linked host and owned state after the source and build scratch are removed.
  The internal ABI belongs to the matching generated build.

Validate Core transformations again if a slice changes Core. A checked
program supplies the proof for lowering. It does not itself justify dropping
required runtime admission or cleanup. Even a function-only recursive group
has managed preparation. For the first scalar slice, retain the existing
preparation operations for that group and any required call-entry work at the
same semantic points. Factor and reuse the relevant runtime operations in the
generated host. Carry terminal failures with their original kind and origin.
Stack or scalar representations for managed data need a proof that preserves
the reservation, lifetime, and observable failure obligations at their uses.
[Managed construction][production-managed] · [Recursive bindings][production-recursive]

### First production slices

Each slice uses the real build entry. Build preparation owns admission,
linking, and publication. The backend supplies validated emissions, and the
evaluator supplies the reference outcomes. The qualification below records
the checks for these boundaries.

1. **Publish one native scalar executable.** Admit `main : Unit -> Bool`,
   Boolean literals and branches, and direct calls to known capture-free
   Boolean functions. Retain supported function-only startup preparation.
   Use the fixture below with both Boolean arguments. Build each using the
   opt-in path and run the executable after its source is removed. Compare
   the result and exit with the evaluator build. Verify the direct call in the
   input to LLVM optimization and the host's use of the compiled entry.
   Exercise structured startup failure under controlled resource refusal.
   Check that an unsupported entry or failed link preserves an existing output.
   Keep the default build covered by its current integration checks.
2. **Lower checked I32 calls and their boundary.** Admit an authenticated
   checked add and multiply beneath the canonical `i32_handle`. The fixture
   may match its result to return `Bool` through the scalar host ABI. Use
   typed success and failure edges and retain managed preparation and the
   exact numerical result or failure disposition. Check success, signed
   extremes, add overflow, multiply overflow, and nearest-boundary selection
   against Core through a built executable. In an observed build, assert
   that add overflow skips the multiply site. Reject a mismatched callee
   and an invalid checked-success use at their respective boundaries.
   [Machine scalar rules][production-scalars]
3. **Add ordinary calls for a fixed handler.** Admit one exact published
   slot and a selected checked method whose body uses the supported profile.
   Retain the slot and method facts from the production compiler's checked
   linkage and bind them to the validated Core consumed by lowering.
   Pass the installed handler, scalarized payload where justified, and
   ordinary success callable. Check capture ownership and lifetime through
   invocation. Run the two DN-0071 callers across the 32 inputs through the
   built entry, using individual Boolean observations. Exercise
   `Done(true)`, count success entries and replies in instrumented builds,
   and cover a non-tail success call in the ordinary profile. Reject an
   unresolved slot or method and exercise the equal-key fixture at admission
   so slot order and identity are preserved.
   [Fixed callables][fixed-callable-rules]
4. **Qualify the ordinary backend profile.** Run the default and opt-in
   build regressions on the chosen target. Inspect calls and checked edges
   in emitted IR and optimized code. Record end-to-end build and execution
   results, including compile, link, startup, text size, and representative
   steady execution. Use the intended release packaging. Retain a split
   control to identify calls that disappear when LLVM sees both bodies.
   Record the supported profile and diagnostics in the tool guide before
   proposing broader admission.

```ash
invert : Bool -> Bool
invert value = match value {
    true => false
    false => true
}

main : Unit -> Bool
main () = invert false
```

The prepared-list experiment supplies evidence for the fold worker.
[The follow-on slices](#follow-on-production-slices) cover source list
construction and lifetime, retained ordinary callables, and native libraries.

### Initial profile qualification

The [native build tests][production-llvm-tests] build both backends from the
same entry source and compare the executable's output and exit status.
The scalar test runs after removing the source and generated build
directory. Malformed startup data and an injected control-frame reservation
failure are refused before the compiled entry. An unsupported result and
an injected native link refusal preserve the earlier executable. The
retained link log identifies the failed object link.

The checked I32 tests cover exact success results, including the two signed
extremes, both overflow sites, and nested boundaries. The instrumented
multiply traps if it executes. Add overflow returns normally and the
success-path control reaches the trap. Admission rejects a substituted
checked subtract in the same position. The checked block control also
rejects a success value forwarded on an overflow edge.

The fixed handler tests check each pinned Boolean result and the order,
count, and reply of ordinary success calls. Each of the baseline,
`Done(true)`, and non-tail variants executes both callers over all 32
inputs. The equal-key source control evaluates successfully under Core
and hits the private image's metadata admission boundary in the LLVM
build. An unresolved implementation remains a source failure.

Run the build regressions and measure the actual release executables on the
qualified target.

```sh
cargo test --offline --locked --lib \
    llvm_startup_refusals_precede_the_compiled_entry
cargo test --offline --locked --test cli_build --test program_build \
    --test program_build_native --test machine_numerics -- --test-threads=1
cargo test --offline --locked --test program_build_llvm \
    -- --ignored --test-threads=1
cargo build --offline --locked --release --bin ash
python3 -B docs/design/block-lowering/qualify.py \
    --ash target/release/ash --cache target/llvm-qualification
python3 -B docs/design/block-lowering/verify.py \
    --ash target/release/ash --lower-chain --shared-handler
```

#### Release executable measurements

Measured on an AMD Ryzen 7 7435HS running x86-64 GNU Linux 7.0.0-44,
with Rust 1.97.1 and LLVM 21.1.8. Each pair reports evaluator / LLVM.
Build columns are medians of three warm builds per backend. The host
compile column times the Cargo command, which includes linking. The
linker column times the linker driver within that command. Execution
columns are medians of 31 fresh processes per backend with alternating
order, including image startup, program execution, and printing.

| Fixture | Build (ms) | Host (ms) | Linker (ms) |
| --- | ---: | ---: | ---: |
| Boolean | 610.0 / 1,061.7 | 388.9 / 647.2 | 64.9 / 57.7 |
| Checked I32 | 624.1 / 1,122.5 | 387.4 / 651.7 | 65.8 / 63.2 |
| Handler 32 | 615.4 / 1,166.5 | 384.7 / 651.1 | 61.8 / 59.8 |
| Handler 2,048 | 619.2 / 1,224.7 | 389.4 / 649.3 | 65.1 / 63.9 |

| Fixture | Execute (ms) | Executable `.text` (B) |
| --- | ---: | ---: |
| Boolean | 1.785 / 1.648 | 2,409,895 / 1,277,908 |
| Checked I32 | 3.391 / 3.018 | 2,409,895 / 1,283,479 |
| Handler 32 | 4.725 / 4.472 | 2,409,895 / 1,291,483 |
| Handler 2,048 | 87.043 / 91.674 | 2,409,895 / 1,299,474 |

LLVM verification plus object compilation took 55.2 ms for the Boolean
fixture, 98.3 ms for checked I32, and 149.8 to 198.6 ms for the handler
fixtures. The Boolean result is the startup proxy. The 2,048-request
fixture calls the 32-case matrix 64 times in one process. Subtracting
the 32-request median gives about 40.8 µs per additional request for
the evaluator and 43.3 µs for LLVM, including managed runtime work.
The measured LLVM executable has about 46% less text on these fixtures.
Its warm build costs more, and the long handler batch takes 5.3% longer.

The release handler result measures the whole managed path. It supplies
no timing comparison between ordinary and tagged returns at the retained
call site. Enable tagged returns only on the evidence in the
[tagged-return gate](#tagged-return-enablement).

#### Code generation in the initial profile

The scalar fixture emits two direct Ash calls. The checked fixture retains
12 signed overflow intrinsics in optimized LLVM and 12 overflow jumps in the
linked object input. The instrumented add failure checks the ordering of its
overflow edge and the later multiply.

The fixed handler emits one direct call to `ash_llvm_handler_method`. Its
accepting path still has one indirect success call at `-O2`. The host operation
that installs the call frame returns a closure body coordinate, which native
code maps to a compiled address. LLVM cannot infer a single target through
this host operation. The indirect call also appears in the object
disassembly. The [split worker control](#measured-shared-handler-comparison)
retains its callback, and the combined scalar worker control removes it
when the target is visible. Removing the production call would require
exposing its target to LLVM or a verified lowering of the success protocol.
The release measurements use ordinary calls throughout.

[production-llvm-tests]: ../../tests/program_build_llvm.rs

### Follow-on production slices

These slices extend the qualified Linux x86-64 GNU profile. The
[tool guide][production-tool] describes the supported build path.
Each slice exercises the file compiler,
validated Core, LLVM admission and lowering, the linked host, and execution.
Use the existing whole-program source linker for imports. Reuse checked
bindings, capture and evidence facts, and managed runtime operations at their
existing boundaries. Mixed evaluator/native execution, separately compiled Ash
libraries, and the tagged-return optimization are outside this sequence.

For each slice, build the same entry with `ash build --backend llvm` and with
the evaluator backend as the Core reference. Use the same source roots and
native inputs. Compare the result bytes and exit status, and compare any
structured failure by kind and causal source site. For instrumented cases,
compare the named event sequence as well. Give each native run fresh fixture
state and use the C fixture as an independent ABI and call-order check.
Verify that the generated host enters the compiled Ash body. Rerun the
positive executables after removing their copied Ash sources and build
scratch, keeping any explicit shared libraries available. Record the source,
target, toolchain, commands, and observations with each acceptance check.

#### Ordinary pure programs

1. **P1. Mathematical integers and entry results.** Depends on the initial
   production profile. Extend the private entry ABI and host observation to
   carry `Int` with owned backing through output. Lower literals, equality,
   addition, and multiplication through the existing integer semantics.
   Build the [imported `42` example][llvm-imported-int] unchanged and compare
   its output with Core. Add signed and beyond-machine-range results. Under
   controlled refusal while preparing a large result, compare the failure
   and require empty result output.
2. **P2. Managed data and direct recursion.** Depends on P1. Lower tuple and
   constructor creation, structural patterns and results, recursive groups
   and direct recursive calls. Preserve evaluation and initialization order,
   actual backing reservations, and the lifetime of shared and guarded cyclic
   data. Build [`factorial.ash`][llvm-factorial] unchanged and compare the
   complete decimal result for `400!`. Compare a shared tail and finite
   rendering of a guarded cycle against Core. Inject a reservation refusal
   during construction and check that no partial result is published.
   Exercise deep recursion under the admitted execution limits.
3. **P3. Function values and captures.** Depends on P2. Lower indirect
   calls through checked function values and retain actual captures through
   invocation, including after a creator returns. Build
   [`boolean_map_fold.ash`][llvm-boolean-map-fold] unchanged and compare
   `false` with Core. The built entry must construct, map, and fold its own
   list. Add a returned closure with a nonempty capture and invoke it after
   the creator returns. The benchmark callbacks are capture-free.
4. **P4. Generic and library code.** Depends on P3. Lower linked rank-1
   instantiations and selected interface evidence. Admit the managed
   `Bytes` and `String` operations and result representations used by the
   library fixtures. Compare one imported generic function instantiated at
   two types, an imported call whose result distinguishes the selected
   evidence, and byte and string construction and UTF-8 conversion with
   Core. Use the [polymorphism][llvm-polymorphism] and
   [byte and string][llvm-bytes-strings] tests as fixture sources. Rerun
   factorial, Boolean map/fold and [numeric map/fold][llvm-numeric-map-fold]
   through both build paths as the pure-program gate.

#### Effects

Use Ash's [ordinary continuation protocols][llvm-ordinary-control].
The checked callable and its actual captures carry the authority to enter,
omit, or reuse an action. Preserve exact handler routes and explicit
completion through the ordinary call path.

1. **E1. Exact handler routing.** Depends on P4 and the initial fixed
   handler slice. Extend one known route to imported fixed callables, nested
   handlers, and multiple published slots. Preserve slot order and identity
   when instantiation makes keys equal. Build the [equal-key][llvm-equal-key]
   and [payload-forwarding][llvm-payload-forwarding] fixtures. Compare the
   result and selected method sequence with Core. Keep the
   [restricted equal-key case][llvm-restricted-key] as a source rejection.
2. **E2. Resume, decline, and suffix work.** Depends on E1. Carry ordinary
   success callables through non-tail resume, decline, and forwarding to an
   outer handler. Build the [Memory and exception fixtures][llvm-std-control]
   through their checked `with`, `try`, and `catch` paths. Compare results
   and event order with Core. Check that decline skips the protected suffix,
   that a non-tail caller continues after its callback returns, and that a
   request from a catch body reaches the surrounding handler.
3. **E3. Retained and qualified callables.** Depends on E2. Retain checked
   captures and lexical evidence through storage and later invocation.
   Preserve the permitted reuse and explicit completion of the admitted
   callable. Build the [search syntax fixture][llvm-search] and compare route
   results, visitation order, and empty frontiers for depth-first,
   breadth-first, and A* search. Run the [pure Ticket case][llvm-ticket]
   through both backends and compare completion and result. Require source
   rejection for copying an [abstract handler capture][llvm-abstract-capture].

#### Native libraries

Carry the checked symbol and signature from the linked `NativeInterpret`
boundary to the existing typed bridge. Preserve synchronous invocation,
argument order, and the preparation and ownership obligations of the
[native execution rules][llvm-native-rules].

1. **N1. Static linking and scalar calls.** Depends on P2 and the initial
   production profile. Link a static archive and lower calls for
   `Unit`/C `void` and admitted by-value machine scalars. Return to the
   compiled Ash caller. Use the static-archive cases from the
   [scalar ABI fixture][llvm-scalar-abi] to compare signed, unsigned, and
   floating-point results with Core and C. Add a no-argument C void call with
   an observable event. Compare exact call order and counts. Remove a required
   symbol and require link failure with a retained diagnostic, zero native
   invocations, and preservation of the previous executable.
2. **N2. Addresses, Bytes, and shared linking.** Depends on N1 and P4.
   Lower opaque addresses, readonly `Bytes` arguments, and admitted mixed
   flat arguments. Retain Bytes backing until the synchronous call and
   result conversion complete. Enable the existing shared-library link
   input. Build the [pointer and binding fixtures][llvm-pointer-hosts] with
   static and shared inputs. Compare null handling, pointer equality and
   exact native traces with Core. Run the full scalar and libm fixture with
   its shared dependency. With the fixture library off the loader path,
   require the same loader refusal before any C call.
3. **N3. Pointer-pair replies and scoped authority.** Depends on N2.
   Finish actual managed reply preparation before calling C. Publish the
   ordered pair on return and preserve the checked Scope and phase contract
   through acquisition, use, and explicit release. Build the
   [pointer-pair][llvm-pointer-pair] and [scoped resource][llvm-completion]
   cases. Compare pair field order and release order with Core and C.
   Inject refusal at reply-storage preparation and require zero calls to
   the affected symbol and no result publication on either backend.

#### Combined effects and native resource gate

Depends on E3 and N3. Build the existing [owned-search entry][llvm-owned-entry]
against the same native fixture on both backends. Compare `(231, 20, true)`
and the C oracle's event order for yield, the two entries, pruning, saved
completion, stream close, and arena release. Run both existing mutations
that omit the ticket close or move it before the saved action. Both must
fail with their corresponding C oracle diagnostic and empty result output.
Keep source rejection for dropping the mandatory remainder as a separate
control. The [existing owned-search tests][llvm-owned-oracle] supply the
Core reference and failure mutations. Run the combined gate with the pure,
effect, and native regressions on one pinned integration candidate.

The opt-in combined test runs the positive case and both C oracle mutations
through both backends after deleting the source and build scratch.

```sh
cargo test --locked --lib \
    llvm_owned_search_and_native_completion_match_core_and_c -- --ignored
```

#### Follow-on acceptance evidence still open

- P1, P2, and N3 compare injected allocation refusals at the runtime
  boundary. The generated executables still need refusal checks that compare
  the causal source site and confirm empty result output. The N3 runtime
  check also observes that the C symbol is never called.
- E1 and E2 compare executable results for routing and continuation behavior.
  The paired method and event traces still need to be recorded for the
  follow-on fixtures. The original fixed-handler qualification has a
  separate method and reply probe.
- E3 compares the search solutions, empty frontiers, and Ticket results.
  Paired DFS, BFS, and A* visitation traces still need to be recorded.

### Tagged-return enablement

Keep ordinary calls in the initial profile. Consider a private tagged return
only for a hot method boundary where the shipping LLVM pipeline still
retains the ordinary callback, after giving LLVM the visibility the build can
afford. DN-0071 measured a repeatable gain for the split optimized fixture and
a cost at `-O0`. Its combined ordinary build removed the callback and was
faster than the split tagged build in the review comparison.
See the [shared handler measurements](#measured-shared-handler-comparison).

1. **Prove the rewrite before partitioning.** Use the exact validated slot,
   method body, and callers. Prove that each returning path either declines
   with a final answer or invokes success once in tail position. Establish
   that success cannot escape or be used elsewhere, and that the caller has
   the required live captures and permissions. Preserve the order of
   evaluation, failure, cleanup, and scope release across the transfer.
   Keep ordinary calls if the method is opaque to Ash or if the proof fails.
2. **Verify the replacement and its ABI.** Return typed `Resume(reply)` or
   `Done(answer)` from the shared method and branch to the caller's local
   block. Validate tag refinement and both call signatures. Choose the
   layout for the target and keep it private to the backend. The best
   candidates keep the answer and reply cheap to return and captures cheap
   to keep live. Retain the ordinary entry for other callers and count any
   extra text and build cost. Check both forms against Core, including both
   decline payloads, entry counts and replies, and the escape, repeated,
   and non-tail controls.
3. **Require a measured win in the shipping configuration.** Compare with
   the same-partition ordinary build and with a combined or LTO ordinary
   build if that packaging is viable. Check optimized code for a retained
   indirect transfer in the ordinary candidate. Use predeclared workloads
   with representative acceptance rates, capture sizes, and result layouts.
   Run at least two independent paired optimized comparisons and an
   ordinary-versus-ordinary noise control. Set the allowable text, build,
   and startup costs from the target's requirements before testing.
   Enable the rewrite for a measured class of sites only when the median
   paired hot-path gain exceeds the measured noise in both repeats and
   the costs fit those limits. Recheck when the ABI, LLVM pipeline,
   or packaging changes.

Keep cold, unoptimized, and unmeasured sites on ordinary calls. Track block
interpreter benefit separately if that execution lane adopts typed blocks.
The block gain can come from fewer worker activations even where LLVM
already removes the callback from ordinary native code.

[production-native-builds]: ../decisions/AD-0013-generated-native-bridges-and-program-builds.md#decision
[production-tool]: ../tools/ash.md#building-an-executable
[production-core]: ../decisions/AD-0007-typed-core-dialects.md#decision
[production-observation]: ../../spec/dynamic-semantics.md#observation
[production-managed]: ../../spec/dynamic-semantics.md#managed-construction
[production-recursive]: ../../spec/dynamic-semantics.md#recursive-bindings
[production-scalars]: ../../spec/dynamic-semantics.md#machine-scalar-operations
[llvm-imported-int]: ../tools/ash.md#complete-module-tree-example
[llvm-factorial]: ../../benchmarks/pure/factorial.ash
[llvm-boolean-map-fold]: ../../benchmarks/pure/boolean_map_fold.ash
[llvm-numeric-map-fold]: ../../benchmarks/pure/map_fold.ash
[llvm-polymorphism]: ../../tests/polymorphism.rs
[llvm-bytes-strings]: ../../tests/bytes_strings.rs
[llvm-ordinary-control]: ../../spec/static-semantics.md#local-interface-backed-requests-and-handlers
[llvm-equal-key]: ../../tests/fixtures/interface-effects/coalesced.ash
[llvm-restricted-key]: ../../tests/fixtures/interface-effects/coalesced_restricted.ash
[llvm-payload-forwarding]: ../../tests/fixtures/interface-effects/handler_payload_forwarding.ash
[llvm-std-control]: ../../libraries/README.md#standard-continuation-libraries
[llvm-search]: ../../tests/fixtures/std-search/syntax_entry.ash
[llvm-ticket]: ../../tests/fixtures/generic-capture/pure_coroutine.ash
[llvm-abstract-capture]: ../../tests/fixtures/std-search/abstract_capture.ash
[llvm-native-rules]: ../../spec/dynamic-semantics.md#native-symbol-execution
[llvm-scalar-abi]: ../../tests/machine_numerics.rs
[llvm-pointer-hosts]: ../../tests/program_build_native.rs
[llvm-pointer-pair]: ../../tests/foreign_pointer_pair.rs
[llvm-completion]: ../tasks/effects-resources-requirements-gap-audit.md#completion-paths-and-disposal-order-2026-11-21
[llvm-owned-entry]: ../../tests/fixtures/continuation-control/owned_entry.ash
[llvm-owned-oracle]: ../../src/driver/continuation_control_tests.rs

## Question

Can a small typed block IR lower checked Ash to code with direct calls, scalar
values, and explicit failure edges? For a fixed interface-backed handler, does
turning a local success continuation into a block improve the result beyond
ordinary call lowering and LLVM inlining?

## Context

[AD-0013](../decisions/AD-0013-generated-native-bridges-and-program-builds.md)
packages checked Core and the evaluator in a native executable. The public file
pipeline validates [Effect Core](../../spec/elaboration.md#effect-core-lowering)
even for ordinary code. Current [interface-backed handler elaboration](../../spec/elaboration.md#interface-backed-requests-and-fixed-callables)
passes handlers, payloads, and success functions through ordinary calls. Fixed
callables publish the exact slot keys and their argument order. The implicit
capture model discussed in [DN-0045](DN-0045-native-compilation-and-interactive-execution.md#cps-and-explicit-control)
predates this boundary. Builtin checked `I32` failure has its own nearest
boundary and abandons the rest of that computation on the first failure.
See the [machine scalar rules](../../spec/dynamic-semantics.md#machine-scalar-operations).

The audit at `d0500ee7` found these opportunities in the current interpreter.

| Current cost | Candidate |
| --- | --- |
| Every entered node appends to the trace. The ordinary driver takes the value and heap. | Make tracing opt-in on the ordinary execution path. [Evaluator](../../src/eval/machine.rs#L925) · [Driver](../../src/driver.rs#L1114) |
| A match copies its arm table and allocates scratch storage. Ordinary alias resolution inserts into a `HashSet` on the first visit. | Reference immutable arms, fast-path non-alias cells, reuse scratch storage, and lower shared tag tests and field reads. [Match entry](../../src/eval/machine.rs#L2093) · [Location and pattern walk](../../src/eval/machine.rs#L2931) |
| Locals live in linked environments. Recursive lookup can rebuild a capture projection. | Assign fixed slots and compute capture layouts once. Call known recursive entries directly. [Capture projection and lookup](../../src/eval/environment_capture.rs#L173) |
| Tuples cross unary calls as heap objects. Inline scalars still occupy `Value` slots in generic fields. | Pass known tuple fields directly, use typed layouts, and eliminate aggregates whose fields are consumed locally. [Tuple construction](../../src/eval/machine.rs#L2061) · [Value layout](../../src/eval/value.rs#L469) |
| Inline `Int` operands enter `BigInt` arithmetic. Packed large operands are reconstructed. | Use checked inline arithmetic and an exact fallback. Measure large-number conversions separately. [Integer reads](../../src/eval/machine.rs#L2584) · [Arithmetic](../../src/eval/machine.rs#L3332) |
| Effect type application rebuilds lexical maps. Selected evidence can reach its method through ordinary curried applications. | Specialize known call targets and evidence. Erase metadata once the lowered code has no runtime consumer for it. [Instantiation](../../src/eval/instantiation.rs#L203) · [Evidence lowering](../../spec/elaboration.md#interface-evidence-lowering) |
| The evaluation heap retains appended cells. Buffer operations copy backing, and native requests scan boundaries and marshal generic values. | Measure live storage after eliminating short-lived objects. Compare shared buffer backing and typed native bridge calls as separate experiments. [Heap handoff](../../src/eval/machine.rs#L1025) · [Buffer operations](../../src/eval/machine.rs#L2750) · [Native dispatch](../../src/eval/machine.rs#L1426) |

Ash already elides operand tuples for authenticated direct `Int` arithmetic
and direct checked `I32` add and multiply. That optimization supplies reusable
callee identity and operand-order evidence. The new experiment tests how much
more a typed execution representation can expose. [Direct-call derivation](../../src/core/integer_calls.rs#L36)

## Constraints

- Preserve strict evaluation order, first matching arm, exact evidence and
  handler selection, lexical captures, and value usage. Equal instantiated
  keys can still occupy separate published handler slots.
- Eliminate shape tests only where admission establishes the shape. A failure
  that depends on runtime values still needs its branch or a proof that the
  branch is unreachable. Construction outside the lowered workers keeps the
  managed reservation, initialization, and publication rules.
- Limit the first experiment to the three worker shapes below on Linux x86-64.
  The harness supplies prepared inputs and converts results for comparison. Its
  layouts and status codes are private. General recursive data construction,
  a foreign ABI for Ash values, arbitrary indirect calls, and runtime reclamation
  are outside the experiment.
- Keep independently validated Core as the input and reference evaluator.
  The probe derives each worker from that Core and refuses unsupported shapes
  before emitting code. Causal Core origins accompany the lowered instructions
  and distinguish the two arithmetic failure edges even when they share a block.

## Shared evaluator follow-up

Prefer shared improvements to representation, calls, and checks before
specializing arithmetic or individual call sites. The result-only integer
worker is evidence for indexed arguments, direct branches, and small return
records. In the older Fibonacci profile, evaluator dispatch and return
handling accounted for 46% of leaf CPU samples and memory-copy routines for
another 13%. The worker still checks arithmetic and pays runtime work.

On the follow-up release build, repeating each kernel 32 times per process
reduced the contribution of process startup. These are median elapsed times
over 13 measured batches on Linux x86-64 with CPython 3.12.9.

| Workload | Built evaluator | CPython |
| --- | ---: | ---: |
| Fibonacci | 487 ms | 252 ms |
| Factorial | 35 ms | 38 ms |
| Numeric map/fold | 169 ms | 27 ms |
| Boolean map/fold | 203 ms | 27 ms |
| Polymorphic numeric map/fold | 208 ms | 27 ms |

The map/fold profiles spend 33–39% of leaf samples in dispatch and return
handling and 11–12% in memory-copy routines. Separate allocator probes counted
1.01 million allocation calls for numeric map/fold, 1.39 million for Boolean
map/fold, and 5.12 million for one 4,104-vertex search. These counts include
temporary storage. The numeric and Boolean list builders differ. The
polymorphic numeric comparison uses the same builder and callbacks as its
monomorphic control. Indexed arguments and smaller return records are
candidates for the shared evaluator.
Factorial's remaining cost is different: byte packing alone accounted for 35%
of samples. Keeping arithmetic-ready digits is a separate representation
experiment.

Start by inspecting the first heap cell before preparing alias-cycle storage.
Then avoid copying checked tuple descriptors into continuation frames. For
immediately destructured argument tuples, pass the fields directly when the
validated callee shape proves that the whole tuple is unused. The proof must
cover all reachable uses, including nested captures. Preserve operand order,
selected arms, actual captures, and publication or refusal behavior. Measure
the shared path with [Boolean map/fold](../../benchmarks/pure/boolean_map_fold.ash)
and [ordered graph search](../../benchmarks/search/README.md). Use Fibonacci
and factorial as controls. Compare results with Core and count allocator calls
as well as time.

Future refinements could establish index bounds for immutable bytes, exclude
arithmetic failure cases, or bound output storage. A list length determines the
number of output nodes for a successful length-preserving map. Callback work
and allocation need their own bounds. In search, a depth bound sizes path
scratch while total work depends on the explored paths. A bound determines a
reservation size. Actual persistent storage still needs fallible preparation.
Any speculative bulk reservation must preserve the existing incremental path
from before callbacks or native work. The
[native pointer-pair rule](../../spec/dynamic-semantics.md#native-symbol-execution)
is an existing fixed-size case. Start with compiler-owned shape proofs and
introduce source-level constraints when an invariant needs to cross an
abstraction boundary.

CPython reduced recursion overhead with smaller frames and interpreter-local
call transfers. Lua uses indexed locals in contiguous activation records.
Dependent bounds checking and amortized resource analysis provide separate
templates for value and storage proofs. These are design references rather
than projected Ash speedups.
[CPython](https://docs.python.org/3.11/whatsnew/3.11.html#inlined-python-function-calls) ·
[Lua](https://www.lua.org/doc/jucs05.pdf) ·
[Xi and Pfenning](https://www.cs.cmu.edu/~fp/papers/pldi98dml.pdf) ·
[Hoffmann, Aehlig and Hofmann](https://www.cs.cmu.edu/~janh/assets/pdf/HoffmannAH12.pdf)

### Paired comparison after implementation

Commit `d5427f6b` inspects direct cells before following aliases and retains
tuple operand descriptors in the checked arena. The evaluator passes fields
directly when the actual closure immediately matches its argument in a
single arm with up to eight flat binders and the whole argument is unused.
Other call shapes use the ordinary tuple path. Tuple fields retain their
fallible preflight. An elided tuple has no heap-cell reservation of its own.

Compare the frozen hosts from `569166d4` with release hosts built from
`d5427f6b`. Each lane uses identical workload sources across the two Ash
versions and checks the expected value or complete labelled route. Times are
median wall milliseconds from 11 fresh processes per lane, with two warmups
and shuffled lane order. The first five rows execute 32 kernels per process.

| Workload | Before | After | CPython | Core wall time reduction |
| --- | ---: | ---: | ---: | ---: |
| Factorial | 26.9 | 26.0 | 30.4 | 3% |
| Fibonacci | 257.3 | 253.8 | 122.8 | 1% |
| Numeric map/fold | 176.6 | 144.9 | 27.2 | 18% |
| Boolean map/fold | 211.9 | 145.5 | 28.0 | 31% |
| Polymorphic numeric map/fold | 210.4 | 174.1 | 27.2 | 17% |
| Boolean tree | 247.6 | 165.9 | 22.7 | 33% |
| Search, 72 vertices | 13.3 | 12.8 | 17.0 | 3% |
| Search, 520 vertices | 79.0 | 73.7 | 18.7 | 7% |
| Search, 4,104 vertices | 695.3 | 641.9 | 29.8 | 8% |

The allocation probe counted 41% fewer `malloc` and `calloc` calls for
Boolean map/fold, 30% fewer for polymorphic numeric map/fold, and 25%
fewer for the largest search. Boolean tree peak RSS fell from 36.1 to
4.7 MiB. The paired Fibonacci and factorial controls moved by less than 4%.
The remaining graph run still makes 3.84 million allocation calls.

The after profiles still put the evaluator loop, return handling, dispatch,
and memory copies among the largest visible costs. The graph also continues
to pay for lexical lookup and type substitution. The current tuple proof
covers flat binder patterns. Nested constructor matches and multiple arms
still use general matching. Full workspace verification and the combined
Core, LLVM, and C continuation and native completion check passed.

### Further shared evaluator improvements

1. **Indexed local storage.** Give parameters and local bindings slots in
   the active function so calls and matches can avoid allocating a linked
   entry per binder. Preserve actual captures when constructing closures.
2. **Match scratch and decision trees.** Keep small binding and traversal
   buffers inline, with fallible spill for larger patterns. Share constructor
   tests and field reads across arms while preserving first-match order.
3. **Compact values and temporary storage.** Reduce copying across calls,
   tuples, and returns. Measure live cells against retained cells before
   testing reuse of temporary storage across failed search branches. Preserve
   the backing retained by escaping closures and returned values.
4. **Reuse exact generic instantiations.** Test a bounded cache keyed by
   application site and the immutable caller and definition snapshots.
   Preserve the exact type and row bindings and the identity of each fresh
   lexical Scope.
5. **Index lexical lookup independently of storage.** Checked Core already
   identifies the binder at each variable occurrence. Lower that binder
   to a logical address using the ordered scope tree, such as a lexical
   level and slot or a capture or recursive-group member slot. Resolve
   the address against the appropriate activation or captured definition
   environment. The backend maps that logical address to its chosen
   representation. Linked environments can first use the address to skip
   binder comparisons, and an index of enclosing environments can avoid
   repeated parent walks. Recursion, dense local storage, and heap-backed
   captures can use the same lexical addressing. [Core variable representation](../../src/core/variable.rs#L90) ·
   [Current lookup](../../src/eval/environment_capture.rs#L296)

Measure lexical lookup separately from changes to local storage. Record
parent links traversed and binder comparisons alongside tuple publications,
match scratch allocations, and environment entries. Compare values with Core
for shadowing, recursive groups, captured pattern binders, and escaping
closures called under a different scope. Use the frozen Boolean map/fold,
polymorphic map/fold, and large search cases to compare elapsed time and
allocations before testing a size-based bulk reservation.

#### Implementation and comparison

Use a shared scope layout for the first implementation. Group the fields
of an admitted tuple call in one indexed binding entry. Preserve the existing
path for escaping tuples and retain the closure's actual captures. Record a
logical lexical address at each repeatedly executed variable site and check
it against the active environment. Keep the address independent of physical
entry boundaries so the same scheme works with grouped entries. Retain the
authoritative binder lookup when an environment does not match the recorded
layout.

Use inline matching scratch for small patterns and retain fallible spill.
Share an outer constructor test or payload read across consecutive arms.
Reduce retained storage first for payload-free constructors and recycle
detached argument buffers whose fields have already been consumed. Keep a
bounded cache of exact instantiated views, keyed by code and immutable
snapshot identity. Charge the same instantiation work on a hit and use the
ordinary path when the remaining budget cannot pay for it.

Build the frozen baseline and candidate through both evaluators with the
same release profile, LLVM toolchain, input modules, and linker settings.
Compare both with CPython using the same computations and labelled search
result. Include Boolean and polymorphic map/fold, Boolean tree, and large
search, with Fibonacci and factorial as controls. Shuffle lane order within
paired rounds and report elapsed and CPU time, peak RSS, and uncertainty
for the LLVM ratios. Check each LLVM case for a slowdown using paired
confidence intervals adjusted for the number of cases. A wide interval
leaves the LLVM result inconclusive.

Compare generic results with traced Core, including shadowing, captured
pattern bindings, recursive groups, distinct lexical snapshots, and
fallible storage preparation. Exercise the combined Core, LLVM, and C
search and native completion gate. The implementation preserves strict
operand order, first-match selection, and exact effect identities.

#### Measured comparison of the five changes

Commit `cc7db949` groups admitted destructured arguments in a single
indexed entry. Groups with up to six eligible fields pack locations, small
Ints, Booleans, and Unit in machine words. Larger groups or other field
representations use full values. Arguments that own captured environment
roots use linked entries to preserve the teardown worklist bound.

The shared matcher uses eight inline binding and traversal slots before
fallible spill and reads the outer constructor once per match. The Core
result path reuses detached tuple buffers and immutable payload-free
constructors. Its bounded generic cache keys instantiated views by the
application and abstraction and both immutable instantiation snapshots.
The cache charges the original work on each hit. A short budget follows
the ordinary path and reports the precise refusal.

The Core result path learns a logical binder ordinal on the first eligible
lookup at a variable site. A hit still walks parent entries and compares the
target binder. It can skip binder comparisons in entries above the target.
A three-field group with the target in its third slot and one inner binding
takes two entry visits either way. Ordinary lookup tests four binders and
indexed lookup tests one. Recursive groups, projected lookups, and changes
in the environment layout can use the ordinary lookup.

Compare release hosts from `d5427f6b` and `cc7db949` with LLVM 21.1.8 and
CPython 3.12.9 on one pinned logical CPU of an AMD Ryzen 7 7435HS. Each
workload uses 31 paired rounds after three warmups. Each pair runs in
randomized order and checks the full result. The first five workloads run
32 kernels per process.
The table gives median wall milliseconds. The final column gives the
candidate's paired LLVM wall-time change and family-adjusted 95% confidence
interval. Negative changes mean less time.

| Workload | Core before → after | LLVM before → after | CPython | LLVM wall change |
| --- | ---: | ---: | ---: | ---: |
| Factorial | 22.61 → 19.61 | 23.69 → 20.96 | 24.84 | −11.1% [−12.8%, −10.0%] |
| Fibonacci | 246.64 → 248.48 | 105.59 → 84.21 | 121.56 | −20.4% [−21.5%, −19.4%] |
| Numeric map/fold | 141.47 → 128.88 | 183.50 → 184.54 | 26.83 | +0.2% [−0.9%, +1.5%] |
| Boolean map/fold | 147.67 → 129.67 | 214.82 → 214.55 | 27.12 | −0.2% [−0.6%, +0.4%] |
| Polymorphic numeric map/fold | 176.96 → 164.09 | 245.10 → 243.81 | 26.38 | +0.1% [−1.5%, +1.3%] |
| Boolean tree | 164.62 → 142.09 | 206.78 → 208.05 | 22.42 | +0.2% [−0.3%, +1.1%] |
| Search, 4,104 vertices | 630.84 → 586.72 | 857.39 → 846.19 | 29.46 | −1.6% [−1.9%, −0.7%] |

The paired CPU intervals reach the same LLVM conclusions as wall time.
Factorial, Fibonacci, and search improved. The other four intervals include
parity, with a largest upper bound of 1.54% slower. Core wall time fell
7–14% on six workloads. Core Fibonacci's paired CPU time rose 0.8%, with
an interval of approximately 0.002–2.08% higher. Its wall-time interval
includes parity.

| Workload | Core CPU ms before → after | LLVM CPU ms before → after | CPython CPU ms | Core peak MiB before → after | LLVM peak MiB before → after | CPython peak MiB |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Factorial | 22.14 → 19.13 | 23.26 → 20.53 | 24.43 | 9.1 → 8.9 | 9.7 → 9.6 | 9.4 |
| Fibonacci | 246.26 → 248.07 | 105.23 → 83.70 | 121.17 | 5.0 → 4.8 | 4.4 → 4.3 | 9.4 |
| Numeric map/fold | 141.05 → 128.51 | 183.12 → 184.15 | 26.48 | 16.9 → 16.8 | 69.3 → 69.2 | 9.5 |
| Boolean map/fold | 147.11 → 129.31 | 214.45 → 214.14 | 26.76 | 20.4 → 20.5 | 84.4 → 84.3 | 9.5 |
| Polymorphic numeric map/fold | 176.59 → 163.66 | 244.73 → 243.45 | 26.03 | 16.9 → 16.8 | 94.2 → 94.1 | 9.5 |
| Boolean tree | 164.21 → 141.44 | 206.43 → 207.68 | 22.08 | 4.6 → 4.7 | 81.8 → 81.6 | 9.4 |
| Search, 4,104 vertices | 630.39 → 586.32 | 856.94 → 845.44 | 29.12 | 97.7 → 96.1 | 326.6 → 326.8 | 9.8 |

The allocation probe counted 9–17% fewer calls to `malloc` and `calloc`
across the Core collection and search workloads, and 11–16% fewer in LLVM.
Core search still makes 3.24 million such calls. Its profile includes
evaluator dispatch, structural type substitution, and heap allocation.
The collection and search measurements combine the five changes. Temporary
reuse covers call scratch and payload-free cells. Failed search branches
still contribute to retained heap occupancy.

An intermediate build made LLVM Fibonacci 4.9% slower. About half its
profile samples landed in the general runtime dispatcher. The retained
build calls a private work-meter callback for inline Int arithmetic.
The callback preserves the exact charge and uses the existing failure
path on refusal. The general dispatcher fell to 16% of samples in the
retained profile. Large Int results on both backends also pack magnitude
bytes a word at a time.

Full workspace verification, all 14 opt-in LLVM build tests, and the
combined Core, LLVM, and C search and native completion check passed.

#### Prepare lexical slots before execution

Attach lexical slots to the existing execution metadata on validated Core.
Lowering uses the resolved binder identities, parameter and pattern order,
and the derived capture layout to prepare addresses before evaluation. The
first slice indexes the ordered suffix of a lexical environment. Parameters,
let bindings, and match bindings extend that suffix in their existing order.
Capture entries use the order selected for the callable. A relative slot
can select the same binder in either a linked or grouped environment.

The evaluator uses the prepared slot before a binder search. Hosted LLVM
emits the same slot at a variable read. Both verify the binder against the
active environment and use the ordinary lookup when projection, recursion,
or shared Core changes the expected layout. An indexed read charges the
same work as ordinary lookup through the active layout. Keep lexical Scope
and type instantiation snapshots independent of value slots.

Build and compare the candidate and frozen Core and LLVM hosts with the same
CPython workloads. Check the complete result on each timed run. Use Boolean
and polymorphic map/fold, Boolean tree, and large search to measure the
candidate, with Fibonacci and factorial as controls. Use separated paired
timings so LLVM slowdowns remain visible. Check the existing evaluator,
architecture, and focused LLVM parity tests on the retained candidate.
Temporary placement and a separate lowering IR are later design work.

##### Lexical slot results

Core admission prepares the slot as a one-based distance from the youngest
binding. The pass uses the parameter and pattern binders and the existing
ordered capture table. Private image restoration derives the table before
execution. The evaluator and hosted LLVM check the target binder before
accepting a slot. The seven LLVM modules contained 241 prepared slots
across 242 emitted variable-read sites.

The first pass reduced LLVM collection times by about 3–5%. Core showed
no clear improvement and LLVM Fibonacci took 0.7% longer. The second
pass put two packable match or tuple bindings in one environment entry
and used each entry's width to locate a slot. Both lookup paths charge
for that physical entry once. Core numeric and Boolean map/fold improved
about 3% and 4%, and LLVM Fibonacci took 0.9% longer. The third pass
inlined the disposal status read in the runtime. Its successful LLVM
metering callback reads the thread-local status directly and keeps the
same refusal path.

Compare the retained build with `e203874b`. Each workload used 21
randomized paired rounds after three warmups on one pinned CPU with
LLVM 21.1.8 and CPython 3.12.9. These are per-lane median wall milliseconds.
The final two columns give the paired wall-time estimates with
family-adjusted 95% confidence intervals.

| Workload | Core before → after | LLVM before → after | CPython | Core wall change | LLVM wall change |
| --- | ---: | ---: | ---: | ---: | ---: |
| Factorial | 19.77 → 19.94 | 20.95 → 21.31 | 24.28 | +2.5% [−0.9%, +3.3%] | +2.6% [−2.0%, +4.2%] |
| Fibonacci | 248.05 → 237.61 | 84.44 → 70.04 | 122.43 | −3.9% [−5.1%, −3.1%] | −16.7% [−17.1%, −16.0%] |
| Numeric map/fold | 126.35 → 121.84 | 185.06 → 169.99 | 26.84 | −4.0% [−4.8%, −1.9%] | −7.4% [−8.4%, −6.4%] |
| Boolean map/fold | 130.22 → 124.51 | 217.35 → 198.53 | 27.36 | −4.1% [−5.6%, −2.5%] | −8.2% [−10.6%, −7.2%] |
| Polymorphic map/fold | 165.15 → 160.67 | 253.17 → 237.66 | 26.44 | −1.8% [−4.3%, +0.4%] | −6.2% [−7.1%, −4.6%] |
| Boolean tree | 144.79 → 146.35 | 208.64 → 193.56 | 23.08 | +1.8% [−2.0%, +3.6%] | −7.5% [−8.7%, −5.4%] |
| Search, 4,104 vertices | 591.38 → 575.76 | 849.01 → 823.73 | 29.64 | −2.1% [−4.2%, −0.8%] | −2.7% [−4.0%, −1.6%] |

The CPU intervals reached the same conclusions. No LLVM slowdown was
detected. Factorial's wall interval still allowed a 4.2% slowdown.
Core Boolean map/fold made 12% fewer allocation calls. Core Boolean tree
allocated 10% fewer times and had an inconclusive elapsed-time result.
Peak RSS moved by less than 0.4 MiB in each Ash lane. The timing includes
image startup and measures the changes together.

The existing evaluator and architecture suites, generic LLVM build parity,
and the combined Core, LLVM, and C search and native completion check passed
at the end of the loop.

##### Pass argument fields and results directly

Prepare the existing flat tuple parameter proof with the checked program.
The proof identifies the ordered field binders and the entry arm and
establishes that the body has no use of the whole argument, including in
nested captures. The evaluator and hosted LLVM consume the same proof.
Evaluate the callable first and the fields once in their existing order.
Bind the resulting fields in the actual captured environment and enter the
arm directly. Preserve ordinary application for calls that need the tuple
value or whose target cannot use the prepared entry.

In the result-only evaluator, deliver completed values directly to a
pending ordinary let binding where the transition already has the value
and the destination. Preserve the binding's lifetime, failure checks, and
the continuations needed by its surrounding expression. Retain numbered
lexical reads and the existing grouped writers. Contiguous activation
storage and temporary liveness belong to the later lowering design.

Compare release Core and hosted LLVM with the frozen `d083b4aa` hosts and
the same CPython workloads. Check full outputs on each run and use paired
timings and allocation counts to decide which pass to retain. Check the
existing evaluator, architecture, generic LLVM, and combined Core/LLVM/C
parity cases on the retained pass.

##### Argument and result delivery results

Core admission prepares the bounded tuple-entry proof and private image
restoration rebuilds it. Core retrieves it from the checked arena when
its call cache misses. Hosted LLVM uses it for known callees given an
inline tuple. It evaluates the callable before the fields, reserves field
storage before evaluating the first field, and enters the selected arm
with the actual closure's captured environment. Indirect LLVM calls and
calls given an existing tuple still use ordinary entry.

The first pass tried direct let delivery from the evaluator's common
dispatch path. Core became 6–9% slower across the longer workloads and
allocation counts stayed effectively flat. The second pass restricted
let delivery to the existing variable-read path. LLVM uses a field
buffer without an evaluator cursor or caller environment, and emits
tuple entries only where a call uses them. Of the measured modules,
numeric, Boolean, and polymorphic map/fold and Boolean tree use those
entries. Factorial, Fibonacci, and the large search use ordinary or
previously specialized call paths.

The third pass reads a variable callee with the same indexed
lookup used for other variables, then enters argument evaluation directly.
A computed callee still uses the ordinary continuation. Syntax, trace,
and checked arithmetic keep their existing entry paths. The earlier
Core profile put 43% of Boolean map/fold samples in the machine loop,
return dispatch, and transition installation. Allocation counts stayed
flat after the third pass, while its elapsed time fell 5.6% against the
baseline. This points to control-flow overhead in that workload.

The existing checked arithmetic check found that the ordinary and direct
LLVM entry paths emitted the same arm twice. In the fourth pass they call
one emitted arm. The ordinary entry still matches and opens its binding
scope before calling the arm. The direct entry receives those bindings
from the tuple field buffer. This reduced the emitted Boolean map/fold
module from 55,324 to 44,202 bytes compared with the third pass.

Compare the retained pass with `d083b4aa`. Each workload used 21 paired
rounds after three warmups on one pinned CPU with LLVM 21.1.8 and CPython
3.12.9. Each invocation checked the full expected output. Times are
per-lane median wall milliseconds, including startup. Changes are
paired estimates with family-adjusted 95% wall-time intervals.

| Workload | Core before → after | LLVM before → after | CPython | Core wall change | LLVM wall change |
| --- | ---: | ---: | ---: | ---: | ---: |
| Factorial | 32.79 → 33.48 | 34.31 → 33.51 | 39.12 | +2.8% [+0.3%, +3.5%] | −2.3% [−3.4%, −1.3%] |
| Fibonacci | 237.88 → 252.51 | 70.06 → 68.10 | 122.90 | +6.1% [+4.9%, +6.6%] | −2.8% [−3.3%, −2.4%] |
| Numeric map/fold | 123.96 → 118.15 | 173.01 → 116.43 | 26.62 | −3.2% [−6.1%, −2.6%] | −32.6% [−34.8%, −31.7%] |
| Boolean map/fold | 126.85 → 116.29 | 204.16 → 143.56 | 27.19 | −7.6% [−9.6%, −4.1%] | −30.4% [−31.6%, −19.8%] |
| Polymorphic map/fold | 160.08 → 158.13 | 239.94 → 222.50 | 26.41 | −1.1% [−3.0%, +2.9%] | −7.4% [−8.8%, −1.0%] |
| Boolean tree | 147.08 → 127.58 | 192.03 → 113.21 | 22.29 | −13.4% [−14.6%, −12.5%] | −41.1% [−41.5%, −40.6%] |
| Search, 4,104 vertices | 573.33 → 572.53 | 816.49 → 803.94 | 29.07 | −0.7% [−1.7%, +0.7%] | −1.7% [−2.9%, −1.2%] |

LLVM improved in all seven wall-time comparisons. It made 15% fewer
allocation calls in numeric map/fold and 16% fewer in Boolean map/fold.
Core factorial and Fibonacci regressed 2.8% and 6.1% in the final paired
comparison. Absolute factorial times varied across passes. The earlier
Fibonacci profile put nearly all of its Core samples in the integer
worker, whose source is unchanged in these passes. The available evidence
leaves the cause open.

The retained pass passed the existing evaluator and architecture suites,
the generic LLVM and checked overflow parity tests, and the combined
Core, LLVM, and C search and native completion check.

##### Local activations, search allocation, and LLVM locals

Retain three slices in order, starting from `78b570fa`. For each slice,
build the same release Core and hosted LLVM workloads, check complete
outputs, and compare with the preceding commit and CPython. Use paired
workload timings to check the LLVM regression guard. Keep each measured
slice and its evidence in a separate commit. Use the existing focused
tests for the retained implementation.

1. **Use indexed Core activations.** Derive a bounded execution plan from
   admitted function bodies. Start with ordinary pure bodies whose
   arguments and let values can stay in local slots and whose branches
   can run within the activation. Use the same plan for unary arguments
   and proven flat tuple fields. The caller evaluates the callable and
   operands in source order, transfers values to the activation, and
   receives the result at its existing continuation or pending binding.
   Keep the general machine for bodies outside the proof, including
   observed syntax and traced execution. Compare Boolean and numeric
   map/fold, polymorphic map/fold, and Boolean tree against Core. Check
   existing capture, trace, arithmetic, and resource tests. Factorial
   and Fibonacci are controls.
2. **Reduce search allocation.** Use allocation samples and the frozen
   4,104-vertex search to identify the largest reusable transient or
   avoidable persistent backing. Preserve paid preparation, retained
   values, and ordered completion. Check the full labelled route and
   the existing combined Core, LLVM, and C search and native completion
   gate. Report allocation calls and peak RSS with the paired timings.
   Use the retained first slice as the comparison base.
3. **Lower indexed LLVM locals.** Consume the first slice's checked
   activation information in the hosted LLVM emitter. Start with
   eligible ordinary bodies that can keep their inputs, let values, and
   results in LLVM values across local branches. Keep actual captured
   state and checked runtime boundaries for ordinary entry. Inspect the
   emitted IR for removed local callbacks and compare the Boolean and
   generic collection results with Core. Check the existing generic,
   overflow, and combined native parity fixtures. Use the retained
   second slice as the comparison base.

##### Indexed activation results

Checked Core prepares indexed slots and forward control for bounded,
non-suspending function bodies. One reusable vector holds unary inputs
and locals. The tuple path reuses its prepared operand storage. Both
paths transfer the final slot to the result and can deliver it directly
to a pending ordinary let. Captured reads, computed calls, and observed
execution use the explicit evaluator. Each indexed source read pays one
work unit in Capture. Caller teardown still precedes a tuple arm.

The first timed pass copied the selected slot on return. The retained
pass moves it so values such as closures keep the original ownership
cost. All seven emitted LLVM modules matched the baseline byte for
byte. LLVM Fibonacci and Boolean map/fold nevertheless took 1.5% and
0.9% longer in the paired wall comparison. The source change prepares
metadata in the shared host. The timing leaves host layout and startup
contributions unresolved. The final LLVM guard also compares the
completed sequence with `78b570fa`.

Wall medians are milliseconds. Each comparison uses 21 paired rounds
and family-adjusted 95% intervals.

| Workload | Core before → after | LLVM before → after | CPython | Core wall change | LLVM wall change |
| --- | ---: | ---: | ---: | ---: | ---: |
| Factorial | 33.76 → 32.38 | 33.54 → 33.94 | 38.87 | −4.3% [−6.1%, −3.2%] | +0.7% [−0.0%, +2.1%] |
| Fibonacci | 248.19 → 233.19 | 66.98 → 68.01 | 121.24 | −6.1% [−6.7%, −5.8%] | +1.5% [+0.8%, +1.5%] |
| Numeric map/fold | 114.97 → 96.91 | 113.40 → 113.41 | 25.92 | −15.8% [−16.5%, −14.8%] | +0.0% [−1.0%, +0.9%] |
| Boolean map/fold | 113.80 → 106.31 | 135.08 → 136.41 | 26.25 | −6.6% [−7.5%, −6.0%] | +0.9% [+0.5%, +1.5%] |
| Polymorphic map/fold | 152.51 → 137.08 | 216.85 → 212.14 | 25.87 | −10.4% [−12.0%, −9.2%] | −0.4% [−3.9%, +1.4%] |
| Boolean tree | 125.77 → 103.79 | 112.00 → 112.09 | 21.83 | −17.2% [−19.2%, −16.7%] | +0.3% [−0.4%, +1.3%] |
| Search, 4,104 vertices | 558.73 → 564.85 | 780.79 → 783.95 | 28.74 | +0.9% [+0.5%, +1.7%] | +0.4% [−0.3%, +0.9%] |

The 132 evaluator checks and the existing architecture inventory check
passed. The Boolean tree allocation count fell 11%. An allocation
backtrace sample on retained search attributed 36% of Core and 50% of
LLVM allocations to callable source provenance cloning. The search
allocation slice uses that finding.

##### Search allocation results

Samples came from unwinding every 1,021st `malloc` or `calloc` on the
frozen search hosts. The Core profile collected 3,126 samples and LLVM
collected 4,310. The temporary traversal stack within `Origin::clone`
accounted for another 13% of the Core samples and 15% of the LLVM samples.
The larger provenance allocation class includes the actual owned nodes
and related spans.

Storing only a provenance coordinate in a closure would remove both
classes and would break the public Rust `Closure` fields and construction
interface. Keep the public shape. The retained approach holds up to four
frames of the clone traversal inline and spills longer chains into the
existing iterative path. Owned result provenance and diagnostics retain
the same content and order.

The later [callable provenance follow-up](stage-0/README.md#callable-provenance-prototype)
adopts the coordinate representation and a borrowed Rust accessor. The
results below describe the earlier inline traversal.

The after sample found no traversal-stack allocation in this workload.
Search allocation calls fell from 3,192,223 to 2,802,843 in Core and
from 4,401,339 to 3,712,757 in LLVM. Peak RSS was effectively flat at
about 96 MiB for Core and 327 MiB for LLVM. Both hosts reproduced the
full labelled route. The existing source and callable capture checks
and the combined Core, LLVM, and C search and native completion gate
passed.

| Workload | Core before → after | LLVM before → after | CPython | Core wall change | LLVM wall change |
| --- | ---: | ---: | ---: | ---: | ---: |
| Factorial | 31.59 → 31.03 | 33.22 → 32.64 | 37.77 | −2.1% [−3.0%, −0.9%] | −2.3% [−2.8%, −1.3%] |
| Fibonacci | 232.63 → 232.91 | 67.69 → 68.06 | 120.53 | +0.1% [−0.1%, +0.3%] | +0.6% [+0.3%, +1.1%] |
| Numeric map/fold | 95.15 → 95.20 | 109.71 → 108.80 | 25.15 | +0.6% [−0.5%, +1.6%] | −1.1% [−2.0%, −0.3%] |
| Boolean map/fold | 103.95 → 104.45 | 132.33 → 130.04 | 25.58 | −0.0% [−1.9%, +2.2%] | −2.0% [−2.8%, −0.3%] |
| Polymorphic map/fold | 135.46 → 134.45 | 215.02 → 213.14 | 25.32 | −0.5% [−3.9%, +0.7%] | −0.9% [−1.8%, +0.1%] |
| Boolean tree | 103.74 → 105.07 | 112.10 → 108.02 | 21.24 | +1.4% [−1.1%, +2.4%] | −3.2% [−4.1%, −2.4%] |
| Search, 4,104 vertices | 560.99 → 554.74 | 776.40 → 767.05 | 28.02 | −1.0% [−2.0%, +0.6%] | −1.3% [−1.7%, −0.8%] |

##### LLVM local value results

The hosted emitter uses the checked Core activation for known calls
whose bodies only move values, branch, and return. Strict operands
arrive as ABI words. Tuple field storage is unnecessary for these
calls. The caller retains the actual callable through operand
evaluation. The completion operation checks its body and the native
depth limit, charges the executed source reads, and releases it before
the caller can use the result. Generic calls and arithmetic bodies
continue through their existing entries.

The Boolean tree hot call uses the new entry. The existing Boolean
branch fixture also uses it for unary calls. In both cases scalar
promotion removes the private local storage, and the resulting worker
contains no runtime callbacks. The generic collection and search
modules in this comparison use their existing paths.

The first native pass improved LLVM Boolean tree by 6.0% against the
search allocation slice. Its cumulative comparison showed small LLVM
factorial and Fibonacci regressions. The refinement carries the
current depth through verified recursive workers in a register. The
outer worker enters and leaves the host depth counter once. A recursive
entry checks the same 512-call limit after evaluating its operands. A
refusal still reaches the structured runtime failure path.

The depth pass cleared both integer controls. Its cumulative search
timing showed a 0.4% LLVM slowdown and a separate paired rerun found
0.6%. The emitted search module was byte-identical across those builds.
The final refinement encodes an ordinary heap location directly in the
LLVM word when the index fits in 32 bits. The receiving runtime checks
it against the invocation's actual heap. This removes repeated table
entries for already-backed values. Wider indexes, owning values, and
prepaid native result slots keep their existing transport.

The existing generic and packed-value, checked overflow, and Boolean
branch and recursive-pair LLVM parity cases passed. The latter checks
for a managed fallback when the argument needs ordinary evaluation and
accepts the existing direct tuple entry for that path. The combined
Core, LLVM, and C native completion gate also passed. A built program
reached the logical native call depth of 512 and returned 510. One
additional recursive call produced the structured control-frame
exhaustion and complete cleanup.

The final pass also passed the existing LLVM reservation-refusal
checks. Local worker inspection used LLVM scalar promotion to verify
SSA values and the absence of callbacks inside the body. The eligible
Boolean tree module contains one local worker call site. The generic
collections benefit from the shared heap-location encoding. The search
LLVM executable peaked at 251.80 MiB compared with 326.70 MiB for
`78b570fa`. Its allocation count stayed at the second slice's 3,712,757
calls, 15.6% below the original count.

This table compares the LLVM slice with its immediate predecessor,
`83e8370d`. It uses 21 paired rounds after three warmups on one pinned
CPU. Each invocation checked its full output. Times are median wall
milliseconds and changes have family-adjusted 95% intervals.

| Workload | Core before → after | LLVM before → after | CPython | Core wall change | LLVM wall change |
| --- | ---: | ---: | ---: | ---: | ---: |
| Factorial | 31.09 → 31.58 | 32.99 → 32.87 | 37.73 | +0.8% [+0.2%, +2.4%] | −0.2% [−2.0%, +0.4%] |
| Fibonacci | 233.24 → 232.42 | 68.24 → 47.57 | 120.54 | −0.3% [−0.9%, −0.1%] | −30.3% [−30.5%, −30.0%] |
| Numeric map/fold | 96.37 → 94.87 | 109.82 → 96.95 | 25.18 | −1.6% [−3.1%, −0.4%] | −11.6% [−12.1%, −10.7%] |
| Boolean map/fold | 104.71 → 103.36 | 129.90 → 111.71 | 25.53 | −1.1% [−3.4%, +0.5%] | −14.5% [−15.5%, −13.8%] |
| Polymorphic map/fold | 135.63 → 133.39 | 212.27 → 197.59 | 25.34 | −1.9% [−2.9%, −0.6%] | −6.8% [−7.4%, −6.2%] |
| Boolean tree | 101.90 → 102.44 | 108.46 → 90.93 | 21.22 | +0.5% [−1.4%, +2.9%] | −16.3% [−16.9%, −15.2%] |
| Search, 4,104 vertices | 555.52 → 552.33 | 773.33 → 694.51 | 28.16 | −0.5% [−1.1%, +1.6%] | −10.2% [−10.5%, −9.7%] |

The cumulative comparison uses the same final samples, paired against
`78b570fa` in the same rounds.

| Workload | Core before → after | LLVM before → after | CPython | Core wall change | LLVM wall change |
| --- | ---: | ---: | ---: | ---: | ---: |
| Factorial | 33.10 → 31.58 | 32.71 → 32.87 | 37.73 | −3.8% [−5.8%, −3.3%] | +0.5% [−0.1%, +1.5%] |
| Fibonacci | 247.82 → 232.42 | 66.61 → 47.57 | 120.54 | −6.5% [−7.7%, −6.1%] | −28.5% [−29.2%, −28.3%] |
| Numeric map/fold | 113.91 → 94.87 | 110.00 → 96.95 | 25.18 | −16.7% [−17.2%, −15.9%] | −12.2% [−13.1%, −10.5%] |
| Boolean map/fold | 110.66 → 103.36 | 131.55 → 111.71 | 25.53 | −6.8% [−7.5%, −5.2%] | −15.1% [−16.2%, −14.6%] |
| Polymorphic map/fold | 150.58 → 133.39 | 215.76 → 197.59 | 25.34 | −11.7% [−13.4%, −9.8%] | −8.2% [−8.9%, −7.9%] |
| Boolean tree | 125.13 → 102.44 | 111.65 → 90.93 | 21.22 | −18.2% [−18.9%, −15.4%] | −18.3% [−19.3%, −17.6%] |
| Search, 4,104 vertices | 554.96 → 552.33 | 772.62 → 694.51 | 28.16 | −0.3% [−1.3%, +1.1%] | −10.2% [−10.6%, −9.9%] |

Six LLVM workloads improved against the original baseline. The
factorial interval spans improvement and slowdown, in both wall and CPU
time. Core search timing was also inconclusive. The final search takes
about 20 times CPython time on Core and 25 times on LLVM.

### Resuming calls and reusing checked instantiations

The allocation profile for `5e8bd665` sampled CPU instruction addresses
every millisecond across sixteen runs of each frozen executable. Named
allocation, free, realloc, and shared allocator routines accounted for
16.5% of Core search and 36.1% of LLVM search. The same routines accounted
for 12.9% of Core Boolean map/fold and 27.9% of LLVM Boolean map/fold.
Identifiable destruction code accounted for another 8.6%, 13.7%, 5.0%,
and 9.5% respectively. Destruction samples include work outside
teardown. The allocator percentages measure time in those functions and
give no estimate of the speedup from changing allocators.

In search, allocation routines alone accounted for 9.2% on Core and
23.0% on LLVM, and free accounted for 4.3% and 7.9%. Applied to the
unprofiled CPU medians, the full allocator shares equal roughly 91 ms
and 250 ms per run. Destruction accounts for another 47 ms and 95 ms.
Fibonacci spent less than 0.2 ms in allocator routines on either backend.

1. Prepare a Core resume point for a Boolean match on an ordinary call
   through a lexical binding. The saved point selects a checked arm
   when the result arrives. Verify branch order, tail recursion, and the
   larger search against the existing Core reference.
2. Allow indirect LLVM calls to use an existing checked local worker.
   Resolve eligibility from the actual callee before evaluating its
   operand. Verify Boolean and polymorphic map/fold against Core and
   check the ordinary call path with the same fixtures.
3. Reuse the Core instantiation cache in the hosted LLVM invocation.
   Require the same application, abstraction, and caller and definition
   snapshots. Verify exact charge and refusal behavior, exercise
   polymorphic map/fold and search, and run the combined effects and
   native resource gate.

Each slice uses the existing allocator and resource cleanup paths.

The 4,104-vertex search exercised the prepared Core resume point 77,861
times. The first paired comparison found no search speedup. The next
build moved resume setup out of the main evaluator loop and had the
completed Boolean select its arm directly.

The LLVM Boolean map and fold each entered a checked local worker 12,800
times. An indirect tuple call with a closure field returned the same
result as Core through the ordinary entry. The fixed handler retains
its ordinary success call, and the existing probe now follows the
argument used by that dispatch in the emitted IR.

The hosted cache avoided 62 of 25,664 full instantiations in the
sustained polymorphic map/fold and avoided zero of 96,314 in the larger
search. Reuse requires both exact snapshots and a retained entry. The
cache retains the existing key and cost and observes teardown failure
before opening the next compiled frame.

LLVM admits cache entries from the empty caller snapshot. The final
counter run still avoided all 62 instantiations in polymorphic map/fold.
An instantiated caller uses the ordinary checked computation and leaves
the cache entry available for reuse.

The evaluator tests, architecture inventory, LLVM reservation refusals,
higher-order parity, fixed-handler probe, and the combined Core, LLVM,
and C native resource gate passed. The combined gate compared completion
and the refusals for incorrect native resource order.

The final comparison used 21 paired rounds after three warmups on one
pinned CPU. All invocations checked the complete output. The table gives
median wall milliseconds with family-adjusted 95% intervals for the
paired wall change from `5e8bd665` to `1b683da9`. The CPython version
was 3.12.9.

| Workload | Core before → after | LLVM before → after | CPython | Core wall change | LLVM wall change |
| --- | ---: | ---: | ---: | ---: | ---: |
| Factorial | 31.50 → 32.20 | 32.83 → 32.27 | 37.77 | +1.7% [−0.3%, +2.7%] | −1.7% [−2.7%, −0.2%] |
| Fibonacci | 232.45 → 245.96 | 47.51 → 47.49 | 120.12 | +5.6% [+3.4%, +7.0%] | −0.1% [−0.8%, +0.4%] |
| Numeric map/fold | 94.64 → 95.04 | 97.81 → 97.03 | 25.22 | 0.0% [−1.6%, +1.2%] | −0.6% [−1.2%, +0.4%] |
| Boolean map/fold | 105.32 → 104.39 | 112.37 → 104.12 | 25.68 | 0.0% [−1.8%, +0.8%] | −7.5% [−7.7%, −6.4%] |
| Polymorphic map/fold | 133.19 → 134.55 | 195.11 → 192.76 | 25.30 | +0.8% [−0.1%, +2.6%] | −0.5% [−2.4%, +0.9%] |
| Boolean tree | 102.00 → 103.87 | 91.53 → 81.38 | 21.38 | +0.6% [−0.7%, +3.1%] | −11.3% [−12.7%, −9.7%] |
| Search, 4,104 vertices | 558.50 → 559.02 | 692.68 → 688.16 | 28.11 | +0.4% [−0.4%, +0.8%] | −0.6% [−1.0%, −0.1%] |

The LLVM numeric map/fold slowdown in the first combined build cleared
after ordinary call staging was separated from local entry selection
and cache setup. Restricting cache admission cleared the measured LLVM
polymorphic map/fold slowdown. The final LLVM timings improved or stayed
within measurement uncertainty. Core Fibonacci still takes longer.
Profiles of the baseline and final builds put more than 99% of its
samples in the integer worker, outside the new resume path.

### Clang optimization and cross-language ThinLTO

Both experiments used the workloads above and the hosted implementation
at `1b683da9`. Each comparison used 21 paired rounds after three warmups
on one pinned CPU. Every run matched the frozen result. The tables
report median wall milliseconds and family-adjusted 95% intervals for
the paired changes.

For the optimization-level comparison, Clang 21.1.8 built `-O2` and `-O3`
objects from the same checked Ash IR. Each pair linked the same Rust
host objects. The rebuilt `-O2` executables matched the frozen baseline
byte for byte.

| Workload | `-O2` ms | `-O3` ms | `-O3` paired change |
| --- | ---: | ---: | ---: |
| Factorial | 20.36 | 20.30 | −0.08% [−3.34%, +0.96%] |
| Fibonacci | 48.17 | 48.17 | +0.11% [−0.16%, +0.91%] |
| Numeric map/fold | 101.94 | 101.93 | −0.49% [−1.06%, +0.84%] |
| Boolean map/fold | 109.63 | 109.45 | +0.12% [−0.75%, +0.95%] |
| Polymorphic map/fold | 192.35 | 192.96 | +0.40% [−0.51%, +1.87%] |
| Boolean tree | 82.18 | 82.73 | +0.78% [+0.06%, +1.51%] |
| Search, 4,104 vertices | 707.22 | 708.28 | +0.21% [−0.89%, +1.44%] |

Factorial and Fibonacci produced byte-identical executables at both
levels. The only clear timing change was the 0.78% Boolean tree
slowdown. The sum of the seven per-module median Clang object-generation
times rose from 715 ms to 725 ms. These timings exclude linking.

For the ThinLTO comparison, Rust 1.97.1 used `-C linker-plugin-lto`. Clang 21.1.8
generated `-O2` ThinLTO bitcode from the same Ash IR. Rust's LLD 22.1.6
linked the joint build. The separate LLVM 22 control used that LLD to
compile the Ash bitcode into a relocatable PIC object before linking it
with the Rust ThinLTO host. This controls for the native code-generation
pipeline when comparing joint optimization with a separate Ash object.

| Workload | Current | Rust LTO | Separate | Joint | Joint vs. separate |
| --- | ---: | ---: | ---: | ---: | ---: |
| Factorial | 34.75 | 34.43 | 34.25 | 33.09 | −2.0% [−14.4%, +7.0%] |
| Fibonacci | 52.40 | 52.28 | 43.13 | 42.62 | +0.6% [−4.3%, +2.6%] |
| Numeric map/fold | 109.01 | 107.88 | 109.02 | 110.49 | +0.3% [−0.6%, +3.9%] |
| Boolean map/fold | 109.49 | 109.08 | 110.40 | 110.05 | +0.6% [−0.6%, +1.6%] |
| Generic map/fold | 193.68 | 191.59 | 192.91 | 192.76 | +0.2% [−1.3%, +1.3%] |
| Boolean tree | 82.99 | 81.50 | 81.40 | 81.10 | −0.1% [−1.1%, +0.7%] |
| Search | 700.16 | 695.78 | 696.59 | 698.69 | −0.1% [−0.7%, +1.0%] |

Fibonacci improved by about 20% in paired runs against the current build.
The separate LLVM 22 path reproduced the gain. Every joint-versus-separate
interval spans zero. The standalone Ash entry symbol disappeared in the
joint search build. Its generated workers still call `step` indirectly for
structural matches. Rust-only ThinLTO accounts for almost all of the
35.5% reduction in executable file size.

For this hosted build, the experiments identify code-generation and file-size
wins. The remaining per-operation callbacks point to lowering the checked
operations themselves as the next architectural question.

## Candidate directions

Start with typed blocks and explicit edges. Lower ordinary code in direct style.
Use block arguments for local joins and preserve the ordinary function view of
continuations until their call sites are known. For the fixed handler, compare
two paths through the same block IR and LLVM toolchain. The baseline closure-
converts the success function and emits ordinary calls with code and capture
arguments. LLVM may inline or eliminate them. The second path specializes the
known handler and changes the success function into a local block before LLVM.

A uniform CPS transform would make call continuations explicit throughout the
program and permit a broader comparison. It would also add a calling-convention
question to the fold and checked arithmetic cases. Defer that comparison until
these cases show whether the local transform adds value. A fold backedge and
an arithmetic failure edge already have direct block representations.

### Block IR contract

The examples use block parameters for values transferred by an edge. Local
branches pass typed arguments and lower to LLVM `phi` nodes where needed.
An `add_i32_checked` or `mul_i32_checked` terminator sends the result only to
its success block and records the original failing site on its failure edge.
`Cons` denotes a list refined as nonempty by the `switch` arm. `flags` borrows
an immutable list for the call. `i32` here denotes machine bits interpreted as
signed by the checked operations.

The independent block validator checks SSA definitions and dominance, target
and call signatures, block argument types, constructor refinements, and
provenance. It checks that checked results are available only on success edges.
A continuation changed to a block must remain within one function, have known
tail transfers as all its uses, and pass the live captures with the correct
types and permissions. Static callee eligibility and exact evidence selection
come from the validated Core input. The LLVM blocks below show expected shapes
before target-specific optimization. See the LLVM reference for
[`phi`](https://llvm.org/docs/LangRef.html#phi-instruction) and
[arithmetic with overflow](https://llvm.org/docs/LangRef.html#arithmetic-with-overflow-intrinsics).

### Boolean fold

Use a tail-recursive fold over an existing list. Derive XOR from the two Boolean
matches and check all four input pairs. The loop carries the cursor and the
accumulator. The private layout represents `Nil` as null and `Cons` as an
immutable `{ i8, ptr }` cell with a canonical `0` or `1` field. The harness owns
the cells through the call. Its conversion cost is charged separately from the
worker. The fold itself allocates no list, argument pair, or environment.

```ash
type Flags =
    Nil
    | Cons(Bool, Flags)

xor : (Bool, Bool) -> Bool
xor (left, right) = match left {
    false => right
    true => match right {
        false => true
        true => false
    }
}

fold : (Bool, Flags) -> Bool
fold (total, Nil) = total
fold (total, Cons(bit, rest)) = fold (xor (total, bit), rest)

main : Unit -> (Bool, Bool, Bool, Bool)
main () = (
    fold (false, Nil),
    fold (true, Nil),
    fold (false, Cons(true, Cons(false, Nil))),
    fold (true, Cons(true, Cons(false, Nil)))
)
```

```text
fold(total: bool, xs: flags) -> bool
entry:
    jump loop(total, xs)
loop(acc: bool, cursor: flags):
    switch cursor [Nil -> done(acc), Cons(cell) -> step(acc, cell)]
step(acc: bool, cell: Cons):
    bit, rest = fields cell
    next = xor acc, bit
    jump loop(next, rest)
done(acc: bool):
    return acc
```

```llvm
%Cons = type { i8, ptr }

define i1 @fold(i1 %total, ptr %xs) {
entry:
  br label %loop
loop:
  %acc = phi i1 [ %total, %entry ], [ %next, %step ]
  %cursor = phi ptr [ %xs, %entry ], [ %rest, %step ]
  %empty = icmp eq ptr %cursor, null
  br i1 %empty, label %done, label %step
step:
  %bit_addr = getelementptr %Cons, ptr %cursor, i32 0, i32 0
  %rest_addr = getelementptr %Cons, ptr %cursor, i32 0, i32 1
  %byte = load i8, ptr %bit_addr
  %bit = trunc i8 %byte to i1
  %rest = load ptr, ptr %rest_addr
  %next = xor i1 %acc, %bit
  br label %loop
done:
  ret i1 %acc
}
```

### Checked `I32` chain

Compute `(a + b) * c` under the canonical `i32_handle`. The success scalar
from add flows directly into multiply. Both failing edges reach the same
handler result and the first edge bypasses multiply. The private result is
`(success, value)` with `false, 0` for `I32Unrepresentable`. This worker has
only add and multiply, so its result needs no zero-divisor case. The admitted
callee identities come from the same canonical functions as the existing
[operand-elision fixture](../../tests/fixtures/machine-numerics/direct_checked_operands.ash).

```ash
no prelude
import @builtin.machine as M

chain : (M.I32, M.I32, M.I32) -> M.I32Arithmetic
chain (a, b, c) = M.i32_handle (fn(_) {
    M.i32_checked_mul (M.i32_checked_add (a, b), c)
})

word : Int -> M.I32
word value = match M.i32_from_int value {
    M.I32Converted(number) => number
    M.I32OutOfRange => word value
}

main : Unit -> (M.I32Arithmetic, M.I32Arithmetic, M.I32Arithmetic)
main () = (
    chain (word 2, word 3, word 4),
    chain (word 2147483647, word 1, word 0),
    chain (word 1073741823, word 1, word 2)
)
```

```text
chain(a: i32, b: i32, c: i32) -> (bool, i32)
entry:
    add_i32_checked a, b -> multiply(sum), overflow
multiply(sum: i32):
    mul_i32_checked sum, c -> done(product), overflow
done(product: i32):
    return (true, product)
overflow:
    return (false, 0)
```

```llvm
declare { i32, i1 } @llvm.sadd.with.overflow.i32(i32, i32)
declare { i32, i1 } @llvm.smul.with.overflow.i32(i32, i32)

define { i1, i32 } @chain(i32 %a, i32 %b, i32 %c) {
entry:
  %added = call { i32, i1 } @llvm.sadd.with.overflow.i32(i32 %a, i32 %b)
  %sum = extractvalue { i32, i1 } %added, 0
  %add_failed = extractvalue { i32, i1 } %added, 1
  br i1 %add_failed, label %overflow, label %multiply
multiply:
  %multiplied = call { i32, i1 } @llvm.smul.with.overflow.i32(i32 %sum, i32 %c)
  %product = extractvalue { i32, i1 } %multiplied, 0
  %mul_failed = extractvalue { i32, i1 } %multiplied, 1
  br i1 %mul_failed, label %overflow, label %done
done:
  %result = insertvalue { i1, i32 } { i1 true, i32 0 }, i32 %product, 1
  ret { i1, i32 } %result
overflow:
  ret { i1, i32 } { i1 false, i32 0 }
}
```

#### Local overflow-check comparison

Compare the unrestricted `I32` worker above with a variant that takes three
dynamic `U8` inputs. In Ash, widen each input with `u8_to_int` and
`i32_from_int`. Recognize the canonical conversion sequence in validated Core.
Every `U8` value is in `[0, 255]`, so the conversion succeeds and can lower to
`zext i8` to `i32`. The sum is in `[0, 510]` and the product is in
`[0, 130050]`. Connect the same checked add and multiply edges in both workers
and let LLVM use the widened input types. The bound comes from the local
operand producers. [Machine scalar rules](../../spec/dynamic-semantics.md#machine-scalar-operations)

The preliminary comparison used the handwritten worker above on Linux x86-64
with LLVM 21.1.8. It changed selected inputs to `i8` followed by `zext`,
substituted constants, or called an internal copy with the three constant
triples from `main`. It inspected IR after `opt -passes='default<O2>' -S` and
x86-64 assembly from `llc -O2`.

| Inputs visible to LLVM | Observed result |
| --- | --- |
| Three unrestricted `i32` values | Two overflow jumps remain. |
| Three widened bytes | Plain add and multiply, with no overflow jumps. |
| Widened `a` and `b`, unrestricted `c` | Only multiply checks overflow. |
| Dynamic `a` and `b`, constant `c` at 0 or 1 | Only add checks overflow. |
| Three constant triples from `main` | LLVM inlines and folds all results. |

The constant results are `(true, 20)`, `(false, 0)`, and `(false, 0)`.
The second case fails at the add before it reaches multiplication by zero.

The [Core-derived comparison][checked-chain-probe] reproduced the
unrestricted, three-byte, and three-constant-triple results in the table with
LLVM 21.1.8. Core, the block interpreter, and native execution at `-O0` and
`-O2` agreed on six unrestricted and four dynamic byte cases. The native
constant adapters call the emitted unrestricted worker with the same triples
used by Core. LLVM folded all three adapters at `-O2`, including the failed
addition with a zero multiplier. Before optimization the byte worker contains
both checked operations and three zero extensions. After optimization it
contains ordinary add and multiply and no overflow tests. The mixed-width and
single-constant rows describe the handwritten comparison.

The probe derives the bound from the local widening operation. A separate
interval pass would need evidence that the block interpreter benefits or that
checked LLVM lowering retains a redundant test after the bound is exposed.
The comparison measures code shape and agreement across execution paths.

[checked-chain-probe]: block-lowering/README.md#checked-i32-chain-lowerer

### Fixed handler and local success continuation

Use a resumable `Answer.ask` whose known handler can omit the success function
or invoke it once in tail position. The source continuation uses `mask` after
the request. Reuse `xor` from the fold example and replace that example's
`main` with the entry below. The handler value `accept`, the payload, and
`mask` are all worker inputs. The defining effect, implementation and runner
are known from Core. The first-class callable and separately defined source
entry types retain their ordinary contracts.

```ash
interface IAnswer<H, A> {
    ask : (H, Bool, Bool -> A) -> A
}

effect Answer handler<H, A> uses IAnswer<H, A>

impl IAnswer<Bool, Bool> {
    ask (accept, payload, next) = match accept {
        true => next payload
        false => false
    }
}

finish : Bool -> Bool
finish value = value

run : Bool -> ((Bool, Bool -> Bool) -> Bool) -> Bool
run accept body = body (accept, finish)

masked : (Bool, Bool) -> Bool ! {Answer}
using (Answer : Bool) answering Bool
masked (payload, mask) = {
    let reply = perform Answer.ask (payload)
    xor (reply, mask)
}

dispatch : (Bool, Bool, Bool) -> Bool
dispatch (accept, payload, mask) = handle (Answer) using (run accept) {
    masked (payload, mask)
}

main : Unit -> (Bool, Bool, Bool)
main () = (
    dispatch (false, false, true),
    dispatch (true, false, true),
    dispatch (true, true, true)
)
```

After specializing the runner and its identity finish function, a baseline
can express the ordinary calls as follows. `after_ask` has its own return
convention and receives the captured `mask` through an environment. A
non-escaping environment may live in a stack slot in this baseline.

```text
dispatch(accept: bool, payload: bool, mask: bool) -> bool
entry:
    next = closure after_ask [mask]
    answer = call ask(accept, payload, next)
    return answer

ask(accept: bool, payload: bool, next: bool -> bool) -> bool
entry:
    branch accept -> resume(payload, next), decline
resume(payload: bool, next: bool -> bool):
    answer = call_indirect next(payload)
    return answer
decline:
    return false

after_ask(env: {mask: bool}, reply: bool) -> bool
entry:
    return xor reply, env.mask
```

The baseline LLVM shape passes a code pointer and a stack-backed capture.
The call remains eligible for ordinary LLVM inlining.

```llvm
define internal i1 @after_ask(ptr %env, i1 %reply) {
  %mask = load i1, ptr %env
  %answer = xor i1 %reply, %mask
  ret i1 %answer
}

define internal i1 @ask(i1 %accept, i1 %payload, ptr %code, ptr %env) {
entry:
  br i1 %accept, label %resume, label %decline
resume:
  %answer = call i1 %code(ptr %env, i1 %payload)
  ret i1 %answer
decline:
  ret i1 false
}

define i1 @dispatch_calls(i1 %accept, i1 %payload, i1 %mask) {
  %env = alloca i1
  store i1 %mask, ptr %env
  %answer = call i1 @ask(i1 %accept, i1 %payload, ptr @after_ask, ptr %env)
  ret i1 %answer
}
```

Specialize `ask` at this call site and turn the known `next` transfer into a
jump. The value that would have occupied a capture slot becomes a block
argument. Declining branches around all the work after the request. This is
where representing a CPS continuation as a local block removes indirection.

```text
dispatch(accept: bool, payload: bool, mask: bool) -> bool
entry:
    branch accept -> after_ask(payload, mask), decline
after_ask(reply: bool, mask: bool):
    result = xor reply, mask
    return result
decline:
    return false
```

```llvm
define i1 @dispatch(i1 %accept, i1 %payload, i1 %mask) {
entry:
  br i1 %accept, label %after_ask, label %decline
after_ask:
  %answer = xor i1 %payload, %mask
  ret i1 %answer
decline:
  ret i1 false
}
```

LLVM may simplify this function further because the XOR is safe to speculate.
The lowered control graph still distinguishes success from omission. A runner
that stores the continuation, uses an unknown callee, or does intervening work
after a call to it is a refusal control for this local transform. Known repeated
use requires its own analysis and remains in the ordinary call representation
in this experiment.

## Evidence and experiments

Use one end-to-end probe path. A single experiment owner connects the normal
file compiler's validated Core to worker admission, independent block
validation, execution in a small block interpreter, and LLVM emission and
execution. The same case manifest supplies dynamic inputs to the reference
Core evaluator and the probe. Source `main` is the oracle entry for these
examples. The probe selects the worker by its checked defining binder and
derives its body from Core. Its native harness translates only fixture inputs
and return envelopes. Compare full source observations as well as worker-only
timings so preparation and teardown costs remain visible.

[Pinned reference cases and runner](block-lowering/README.md) provide the
shared source and native comparison inputs.

### Commit slices

Each slice leaves an executable check at its own boundary. The subjects name
prospective commits. The prototype remains isolated from ordinary source
execution and `ash build`.

1. **Pin lowering reference cases.** Record the source workers, case inputs,
   reference outputs, target, and tool versions. Save expectations independently
   of the lowerer. Run the cases with current `ash`, then assemble and execute
   the handwritten LLVM workers against the same inputs.
2. **Lower the Boolean fold end to end.** Add the experiment entry, typed
   blocks, independent validator, interpreter, and LLVM emitter. Derive the
   worker from checked Core. Compare Core, block, and native results for empty,
   singleton, mixed, shared-tail, and long lists with both seeds. Check all four
   XOR inputs. Reject a wrong block argument type and a field read without a
   `Cons` refinement. Inspect the backedge for allocation, call, and
   environment-walk elimination.
3. **Lower checked I32 success and failure edges.** Admit the canonical add,
   multiply, and enclosing boundary. Add typed success edges and the overflow
   envelope. Compare success, signed extremes, and both overflow sites. In an
   instrumented run, overflow at the add must bypass the multiply block.
   Repeat the [local overflow-check comparison](#local-overflow-check-comparison)
   with the widened-byte variant and constant controls. Compare the Core,
   block, and native results and inspect the optimized overflow edges.
   Reject use of the sum on the failure edge and reject unsupported callees.
   Run the existing nested-boundary and division-order fixture as a Core
   reference control.
4. **Lower a fixed handler through ordinary calls.** Admit the exact fixed slot,
   selected method, and runner. Emit the success function with its capture as
   the LLVM inlining baseline. Compare block and native execution with Core for
   all eight inputs. Refuse unsupported specialization. Run the
   [equal-key fixture](../../tests/fixtures/interface-effects/coalesced.ash)
   as a Core reference control against collapsing published slots.
5. **Lower a local success continuation to a block.** Add one rewrite for known
   local tail transfers. Carry `mask` as a block argument and keep the omitted
   path. Revalidate and compare both variants on all inputs. Check that the
   rewrite emits neither a continuation record nor an indirect call. Give the
   analysis an escaping or non-tail use and check that it keeps the ordinary
   callable.
6. **Measure and record the comparison.** Compile both handler variants with
   the same LLVM build and target at `-O0` and `-O2`. Record compile time,
   worker runtime, end-to-end time, code size, calls, managed allocations, and
   peak frame or stack usage. Inspect generated IR and machine code. Record
   cases where LLVM already removes the continuation or harness overhead
   dominates.

The existing [pure benchmark corpus](../../benchmarks/pure/README.md) can
provide workload inputs. Use runtime parameters and repeat enough work per
sample to measure the workers separately from process startup. A positive
result is agreement with Core plus the predicted code shapes. Evidence for a
dedicated continuation pass requires a difference that survives ordinary LLVM
optimization, or an independently useful improvement in block interpretation.
Keep ordinary call lowering as the candidate if the native paths converge and
the block interpreter sees no gain.

### Preliminary check of the examples

The displayed source entries run on `d0500ee7`. The fixed handler also
matches its truth table on all eight inputs. On Linux x86-64, LLVM 21.1.8
assembles and verifies the handwritten workers. Native checks at `-O0` and
`-O2` cover empty and shared-tail lists, a 100,000-node fold, 3,335 checked
integer triples, and all eight inputs through both handler variants.

LLVM's `default<O2>` pipeline reduces both handwritten handler variants to
an XOR, a select, and a return. Ordinary inlining and simplification already
remove the continuation in this sample. The measured comparison below
uses IR derived from Core and also measures block interpretation.

Retain exact inputs, commands, output checks, IR, measurements, and contrary
findings as design evidence. Dispose of the probe after the comparison unless
it remains useful as an isolated reproduction. A later production decision
would identify the retained owner, runtime contracts, and integration gate.

### Measured handler comparison

The [benchmark runner](block-lowering/README.md#handler-benchmark) uses the
eight pinned handler cases in manifest order. Each lane checks every output.
The repeat counts apply to full eight-input batches. The optimized Rust
test harness measures Core and the two block workers. Clang compiles each
emitted worker at `-O0` and `-O2` for the same `x86_64-pc-linux-gnu`
target. The C loop and the existing integer ABI adapters use `-O2`
and link as separate objects without LTO.

The steady time excludes compilation. Core initializes and tears down
a fresh evaluator and executes the source `main` for each batch. Its
per-input time includes a share of that work and the result tuple. The
block lanes reuse the validated worker and include its frame scratch
storage. The native lanes pass runtime inputs through the adapter and
accumulate results in the C loop. The worker time includes that loop and
adapter. The harness warms each steady lane with about 10% as many batches
as it times.

Source preparation compiles and validates Core. For the block lanes it also
selects the fixed slot, lowers and validates the block program, and applies
and validates the local rewrite for that lane. The Core end-to-end sample
includes source preparation, execution through the driver, and observing the
result. The block sample sums source preparation, one checked result batch,
and teardown. The native sample sums source preparation, writing the LLVM
IR, Rust teardown, Clang's worker compile and link, and a fresh process
checking one result batch. The native samples reuse the C loop and adapter
objects. All samples use warm filesystem caches and exclude building the
experiment tooling.

#### Timings

The run used logical CPU 0 on an AMD Ryzen 7 7435HS under Linux, with
Rust 1.97.1 and LLVM 21.1.8. Each lane recorded nine samples. Each steady
sample ran 4,000 Core batches, 200,000 block batches, or 4,000,000 native
batches. The table shows medians. The [measurement receipt][handler-results]
includes raw samples, ranges, and input and emitted IR hashes.

| Lane | Steady ns/input | Prepare ms | End-to-end ms |
| --- | ---: | ---: | ---: |
| Core | 33,849.68 | 4.45 | 4.85 |
| Block ordinary | 355.95 | 4.56 | 4.64 |
| Block local | 144.19 | 4.53 | 4.62 |
| LLVM ordinary `-O0` | 7.27 | 28.70 | 75.62 |
| LLVM local `-O0` | 3.22 | 26.97 | 73.52 |
| LLVM ordinary `-O2` | 2.87 | 30.03 | 76.41 |
| LLVM local `-O2` | 2.88 | 29.09 | 75.68 |

The preparation column measures source preparation for Core and the block
interpreter, and LLVM IR-to-object compilation for the native lanes. Each
end-to-end measurement includes one eight-input batch. Source preparation
dominates the interpreter totals. Native link time alone was about 41 ms,
and a fresh run of an already linked worker took 1.23–1.28 ms across the four
lane medians. Both costs dominate the time for one batch of worker calls.

[handler-results]: block-lowering/benchmark-results.json

#### Calls, allocations, and code shape

| Lane | Calls per batch | Heap cells per batch | Peak depth or stack | Text |
| --- | ---: | ---: | --- | ---: |
| Core | 69 | 53 | 4 evaluator frames | — |
| Block ordinary | 12 | 0 | 3 worker activations | — |
| Block local | 0 | 0 | 1 worker activation | — |
| LLVM ordinary `-O0` | 12 | 0 | 48 B | 119 B |
| LLVM local `-O0` | 0 | 0 | 2 B | 37 B |
| LLVM ordinary `-O2` | 0 | 0 | 0 B | 7 B |
| LLVM local `-O2` | 0 | 0 | 0 B | 7 B |

Core counts dynamic `Apply` entries across the full source batch, retained
evaluator heap cells, and the machine's maximum explicit frame depth.
The heap count covers cells. Environments, trace buffers, and frame scratch
storage use separate host allocations. The blocks and native workers make
no Ash heap cells. The ordinary block interpreter creates the closure value
in its registers and allocates argument scratch for each worker activation.
Four accepted inputs reach the indirect success call. All eight enter the
method through the direct call. The local block worker has neither call.

Native text sizes cover the whole worker object's `.text` section, including
alignment between functions. Worker stack depths measure the furthest
address below the dispatch entry stack pointer and exclude the adapter and
C loop. The ordinary `-O0` call chain uses 8 bytes in dispatch, 24 in the
method, and two 8-byte return addresses on the accepting path. It stores
the Boolean mask on the stack and reads it through the continuation
environment. The local `-O0` worker branches within one function, with
two bytes of spill storage in the x86-64 red zone. Clang's stack report
records zero frame adjustment for that worker.

LLVM's `default<O2>` IR reduces both Core-derived variants to an XOR,
a select, and a return. Clang emits byte-identical worker text with a
move, XOR, AND, and return. Both calls and all stack traffic within
the worker disappear.

The local rewrite cut steady block interpretation by 59% in this probe,
where fewer worker activations also mean less register and argument setup.
The native `-O0` loop took 56% less time. At `-O2`, the measured ranges
overlap.

## Follow-up experiment

Can Ash remove a success callback at a shared handler boundary that LLVM
compiles separately from its callers? The measured handler let LLVM see the
method and its one continuation together. Here two callers share one checked
method, and the native build keeps the method in a separate object. LLVM
can see the body of each continuation in the caller object and only its
function signature at the indirect call site. The hypothesis is that
ordinary `-O2` keeps the indirect transfer across this boundary.

A scratch C model matched all 32 expected results in both forms on LLVM
21.1.8. The split method kept an indirect call in optimized IR. An `-O2`
pass over the combined modules removed calls from both ordinary dispatches.
The experiment will test these shapes when derived from validated Core.

### Fixture and Core shape

Use one fixed `Answer` request with Boolean reply and answer types. Reuse
the Boolean handler slot and the runner with identity finish. Give
`ask` a `(Bool, Bool)` payload containing `payload` and `flip`. Two
ordinary wrappers install the handler with the runtime `accept` bit.
Their success functions capture the runtime `mask` and compute XOR or AND.
Keep the call and its success work inside the handler body in both
wrappers so decline skips that work.

```ash
dispatch_xor (flag, payload, flip, mask) = handle (Answer) using (run flag) {
    let reply = request (payload, flip)
    xor (reply, mask)
}
```

The following projection shows the validated Core calls after resolving the
slot, method evidence, and identity finish. The fixed entry and both calls
select the same checked `ask` binder. [Elaboration rules][fixed-callable-rules]

```text
request.entry(h: Bool, args: (Bool, Bool), next: Bool -> Bool) -> Bool =
    apply checked_ask (h, args, next)

checked_ask(h: Bool, args: (Bool, Bool), next: Bool -> Bool) -> Bool =
    match h
        true  => let reply = xor(args.payload, args.flip)
                 apply next reply
        false => false

dispatch_xor(accept, payload, flip, mask) =
    apply request.entry (accept, (payload, flip), fun reply => xor(reply, mask))

dispatch_and(accept, payload, flip, mask) =
    apply request.entry (accept, (payload, flip), fun reply => and(reply, mask))
```

Pin all 16 Boolean inputs for each wrapper. The expected value is false on
decline. On acceptance, apply the wrapper's operation to
`payload XOR flip` and `mask`. The prepared harness invokes both wrapper
entries with runtime inputs. Observe one input at a time. Use the Core
node-entry trace for the wrapper's success expression to check one entry
on acceptance and zero on decline. Check those counts in the block and
native observed runs and compare the reply they transfer with the
independent `payload XOR flip` expectation.

[fixed-callable-rules]: ../../spec/elaboration.md#interface-backed-requests-and-fixed-callables

### Block shapes at the object boundary

The ordinary baseline specializes the known fixed entry and
closure-converts each success function. The two dispatches call the same
shared `ask` symbol. Its accepting path transfers through the callback it
received. A tail jump still counts as an indirect transfer.

```text
caller object, one entry for each op in {xor, and}
dispatch_op(accept: bool, payload: bool, flip: bool, mask: bool) -> bool
entry:
    next = closure after_op [mask]
    answer = call ask(accept, payload, flip, next)
    return answer
after_op(env: {mask: bool}, reply: bool) -> bool
entry:
    return op(reply, env.mask)

method object
ask(accept: bool, payload: bool, flip: bool, next: bool -> bool) -> bool
entry:
    branch accept -> resume(payload, flip, next), decline
resume(payload: bool, flip: bool, next: bool -> bool):
    reply = xor(payload, flip)
    answer = call_indirect next(reply)
    return answer
decline:
    return false
```

The alternative returns the control decision across the same boundary.
The caller branches to its local continuation with the reply and the live
mask. `Step` is a private block result with one tag bit and one Boolean
payload. The block validator checks its signature, tag refinement, and
edge arguments. Both callers share one `ask_step` body. The native method
returns an `i8` with the payload in bit zero, the `Resume` tag in bit one,
and zeros in the other bits. Emit each method declaration and definition
from the same validated signature, calling convention, and ABI attributes.

```text
caller object, one entry for each op in {xor, and}
dispatch_op(accept: bool, payload: bool, flip: bool, mask: bool) -> bool
entry:
    step = call ask_step(accept, payload, flip)
    switch step -> Resume: success(step.reply, mask), Done: done(step.answer)
success(reply: bool, mask: bool):
    return op(reply, mask)
done(answer: bool):
    return answer

method object
ask_step(accept: bool, payload: bool, flip: bool) -> Step
entry:
    branch accept -> resume(payload, flip), decline
resume(payload: bool, flip: bool):
    return Resume(xor(payload, flip))
decline:
    return Done(false)
```

Use validated Core to establish the fixed entry, selected method, and
call sites. Check the rewrite on the validated ordinary block graph before
partitioning LLVM. The fixed entry forwards `next` only to the checked
method. Each declining path returns a final value without using `next`.
Each resuming path uses it once and returns that call's result directly.
Check escape, use permissions, strict operand order, and capture
availability at each caller. Escaping, repeated, or non-tail uses and an
unavailable method body all fail rewrite admission. Keep the validated
ordinary graph for the pair if the rewrite fails. Revalidate the resulting
block graph. A direct-style tagged return can express the same transformation.

The Core-derived ordinary emissions matched all 32 inputs in the split
`-O0`, split `-O2`, and combined `-O2` builds on LLVM 21.1.8. Both split
dispatches reach the indirect success transfer through the shared method.
Neither combined dispatch reaches that transfer.

The `Done(true)` control changes only the shared handler's decline arm
in the Ash source. It follows the same validated Core and lowering path.
All 16 declining inputs return true with zero success entries in Core,
both block forms, and both instrumented LLVM forms at `-O0` and `-O2`.
The 16 accepting inputs retain their pinned results and replies.

### Measurements and decision

- Extend the [handler benchmark harness][shared-benchmark] to invoke both
  four-input entries. Compare Core and both block variants with native
  builds of both forms at `-O0` and `-O2`. Keep one shared method body per
  split form, the same caller and method object partition, and the same
  LLVM build, target, symbol visibility, and ABI adapter. Compile without
  LTO or inlining restrictions. For the visibility control, link the two
  ordinary IR modules before the `-O2` pipeline. Keep the harness separate.
- Compare all 32 results with Core and the pinned expectations. In a
  separate observed run, check the success entry count and reply per
  input. For steady execution, time accepted inputs, declined inputs, and
  the mixed matrix as three batches with the same case order in each lane.
  Generate a Core `main` for each batch. Report per-input Core time as a share
  of executing that `main`, including evaluator setup and its result tuple.
  Use runtime inputs for the block and native workers, identical warmups,
  and nine paired samples with alternating lane order.
- Record medians and ranges for prepared execution and one mixed batch
  from source to checked result. Break out source compilation through Core
  validation, lowering and IR emission, native object compilation,
  linking, and startup. Time the uninstrumented workers.
- Inspect optimized IR and final machine code from both entries through
  the shared method. Count direct calls, indirect calls and tail jumps,
  and any capture stores or loads by path. Report caller and method text
  bytes separately, the peak worker stack footprint, interpreter activation
  depth, and managed heap publications separately from host scratch.
  Include tag handling and the caller branch in the local form's cost.
- Record a native runtime benefit only when the ordinary split-object
  `-O2` path retains the indirect transfer, the local path removes it,
  and paired timing differences show an improvement on an independent
  repeat. If only the split ordinary build retains it, attribute the
  difference to visibility at this boundary. Record timing separately
  when the differences are within measurement noise or the tag and
  branch cost more.

[shared-benchmark]: block-lowering/README.md#handler-benchmark

### Follow-up commit slices

1. **Pin the shared handler fixture.** Check in the source, the 32-input
   matrix, and independently computed expectations. Verify the Core result
   and the checked slot and method identity for both wrappers.
2. **Lower the ordinary block graph.** Bind both dispatch entries to one
   checked method and their own success functions. Derive the graph from
   validated Core and validate its signatures and targets. Compare all
   results and entry counts with Core and check observed replies against
   the fixture. Exercise a mismatched target or signature at validation.
3. **Emit the split-object baseline.** Use the same external worker
   signatures for both future forms. Verify the method interface before
   splitting the native build. Check both native entries on the full
   matrix at `-O0` and `-O2`. Run the same matrix with the combined `-O2`
   control and record which transfers remain reachable from each dispatch.
   If the split `-O2` baseline loses its indirect transfer, record that
   the hypothesis failed.
4. **Lower the method result and local joins.** Add the typed `Step`
   signature and refined edges, then check the method interface and emit
   the local form through the same native harness. Check both forms'
   outputs and success observations. Use validated ordinary block
   controls for escaping, repeated, and non-tail uses, with an expected
   outcome for each. Verify that these controls keep their call path and
   malformed tag uses fail validation.
5. **Measure both forms and record the outcome.** Run the paired comparison,
   retain timings and optimized artifacts, and record what survives LLVM
   and what changes runtime. Keep the probe as an isolated reproduction
   while it supplies evidence for a later backend decision.

### Measured shared handler comparison

The release Rust harness uses one compiled Core program per batch and
the same two prepared block graphs across all batches. The three
batches contain 16 accepted, 16 declined, and all 32 inputs. The
harness checks each lane against the pinned outputs. The native loop
and adapter use `-O2` and link separately from the workers without LTO.

Native object compilation includes both worker objects. The checked
one-shot interval includes process launch, comparison of all 32 results,
and process exit. The native source-to-result interval adds source
preparation, block lowering and validation, writing LLVM, Rust teardown,
object compilation, linking, and the checked process run. It reuses the
compiled C loop and adapter. The interpreter source-to-result measurements
include compiling, executing and checking one mixed batch, and teardown.

#### Shared handler timings

The run used one logical CPU of an AMD Ryzen 7 7435HS under Linux,
Rust 1.97.1, and LLVM 21.1.8. Each run recorded nine samples per
lane. Each steady sample repeated its batch 300 times for Core,
50,000 times for blocks, and 1,500,000 times for native code.

The following medians are from the first run, in nanoseconds per input.

| Lane | Accept | Decline | Mixed |
| --- | ---: | ---: | ---: |
| Core | 44,375.12 | 33,476.05 | 39,702.15 |
| Block ordinary | 484.98 | 314.89 | 404.74 |
| Block local | 341.11 | 316.82 | 334.08 |
| Ordinary `-O0` | 9.78 | 7.61 | 7.60 |
| Local `-O0` | 10.88 | 10.90 | 10.89 |
| Ordinary `-O2` | 7.58 | 7.76 | 9.29 |
| Local `-O2` | 5.22 | 5.24 | 5.22 |

Core's normalized time includes evaluator setup, trace and heap retention,
and constructing the result tuple in `main`. Native timings include the
same input loop and adapter for both representations.

The preparation column is source compilation through Core validation for
the interpreter lanes, and Clang compilation of both objects for native
lanes. The native link took about 41 ms and the checked process run about
1.3 ms. Preparation dominates one checked batch in all lanes.

| Lane | Prepare or compile (ms) | End to end (ms) |
| --- | ---: | ---: |
| Core | 6.78 | 8.20 |
| Block ordinary | 6.90 | 7.07 |
| Block local | 6.89 | 7.11 |
| Ordinary `-O0` | 55.91 | 105.54 |
| Local `-O0` | 55.05 | 104.88 |
| Ordinary `-O2` | 61.19 | 111.33 |
| Local `-O2` | 61.04 | 110.78 |

Paired savings below subtract local time from ordinary time in
nanoseconds per input. Positive values favor the local form. Both
runs and the common code artifacts are in the [measurement receipt][shared-results].

| Native level | Batch | Run 1 | Run 2 |
| --- | --- | ---: | ---: |
| `-O0` | accept | -1.10 | -3.21 |
| `-O0` | decline | -3.27 | -1.08 |
| `-O0` | mixed | -3.27 | -3.31 |
| `-O2` | accept | +2.37 | +2.37 |
| `-O2` | decline | +2.54 | +3.79 |
| `-O2` | mixed | +4.06 | +4.04 |

At `-O2`, every paired observation favors the local form in both
runs. The mixed savings range from 2.44 to 4.35 ns in the first run
and 2.31 to 4.17 ns in the repeat. The decline path also improves at
`-O2`, where the ordinary method skips the callback. The measured
difference covers a change to mask transport, tag decoding, and branch
shape together. At `-O0`, the local form takes longer in every pair.

A review repeat reproduced the input hashes, linked code, and direction
of every paired result. Its median mixed savings were 2.44 ns per input
at `-O2` and its median mixed cost was 1.01 ns per input at `-O0`. The
size of the timing difference varied across runs.

A separate review check timed the combined ordinary executable alongside
the two split `-O2` executables. It used the same CPU, mixed batch, loop,
adapter, and 1,500,000 rounds per sample. It ran each of the six lane orders
twice. Times are in nanoseconds per input.

| Form | Median | Range |
| --- | ---: | ---: |
| Ordinary split | 9.65 | 7.79–15.48 |
| Local split | 7.15 | 5.22–9.63 |
| Ordinary combined | 4.64 | 3.67–6.45 |

The combined ordinary executable was faster than the local split
executable in all 12 paired samples. The median paired difference was
2.10 ns per input. These samples use the same small fixture and include
the loop and adapter.

Block interpretation improves most on acceptance, where the local form
removes a worker activation. The native result supports the tagged return
for this split boundary. The combined-module control lets LLVM erase the
transfer through ordinary inlining.

[shared-results]: block-lowering/shared-handler-benchmark-results.json

#### Calls and allocation

The Core mixed batch entered 273 applications and retained 257 evaluator
heap cells. It peaked at four explicit evaluator frames. Both blocks and
native forms publish zero Ash heap cells. Each block worker activation
uses host argument scratch. The ordinary block mixed batch enters 32
methods and 16 success functions, plus its 32 dispatch activations.
The local block mixed batch enters 32 methods and its 32 dispatch
activations. Peak depth falls from three worker activations to two
on acceptance and stays at two on decline.

The two native split forms each execute one direct shared call per input.
Only the ordinary form transfers indirectly on acceptance, for 16 such
transfers in the mixed batch. On decline neither form invokes a callback.

#### Code shape and stack

| Split lane | Caller text | Method text | Accept stack | Decline stack |
| --- | ---: | ---: | ---: | ---: |
| Ordinary `-O0` | 125 B | 75 B | 48 B | 40 B |
| Local `-O0` | 155 B | 41 B | 18 B | 18 B |
| Ordinary `-O2` | 91 B | 21 B | 16 B | 16 B |
| Local `-O2` | 51 B | 24 B | 16 B | 16 B |

Text is the worker objects' `.text` size, including alignment. Stack depth
is the furthest address below the dispatch entry stack pointer, including
the return addresses from calls inside the worker. At `-O0` the ordinary
method reserves 24 bytes and takes an indirect call on acceptance. The
local method uses two bytes in the x86-64 red zone. At `-O2` every
dispatch still calls the shared method once. The ordinary accepting path
uses an indirect tail jump, so it adds no second return address. The
local caller saves the live mask in a callee-saved register. Both forms
push one word in the dispatch at `-O2`.

Both ordinary dispatches store the mask in their environment slot and
each invoked success function reads it once. The declined path skips
that read. At `-O0`, the local callers spill Boolean values to their own
scratch slots. At `-O2` they decode the tag with scalar instructions and
keep the mask in a register across the shared call. Clang removes the
local conditional branch at this level. The optimized combined-module
ordinary control has no calls reachable from either dispatch.

### Implications for a production LLVM backend

The two handler experiments motivate the
[ordinary-call baseline](#production-llvm-backend-proposal) and the
[tagged-return gate](#tagged-return-enablement). The combined worker
timings favor giving LLVM visibility where the packaging permits.
The split results justify testing the tagged form at hot boundaries
that retain the callback after optimization.

## Open questions

- Which representation wins once list preparation is charged to the same run?
- Which remaining lexical metadata matters for native requests and restricted
  captures when subsequent experiments admit those boundaries?
