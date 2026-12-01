# TASK-0077: Standalone LLVM builds

- ID: `TASK-0077`
- Status: complete on `main`
- Related: [AD-0018][decision],
  [DN-0072](../design/DN-0072-stage-0-native-executable-requirements.md),
  [DN-0077](../design/DN-0077-standalone-llvm-core-parity.md)

## Retained integration

[PR #334](https://github.com/dikini/ash-lang/pull/334) retained DN-0077 on
`main` at `bc80b087`. The retained commit and reviewed candidate `e7780411`
have the same tree, `b688aa7bff9165ab3d17668aa013b0ba5c1fd7b7`.
The final pre-merge `cargo xtask verify` gate passed seven fresh stages on
that candidate: formatting, metadata, check, build, Clippy, tests, and
documentation. The PR records the receipt and independent re-review.

At the retained `main` commit, the following reruns passed with one Cargo
build job. The linked suite passed all 14 tests and the CLI suite passed
the one localized rejection test for the retired backend.

```sh
cargo test --locked --test program_build_standalone -- --include-ignored --test-threads=1
cargo test --locked --test module_cli \
  retired_llvm_backend_is_rejected_with_localized_build_usage -- --exact
```

[AD-0018][decision] records the current build decision. [DN-0077][parity]
sets the standing parity requirement for new executable Core forms. Actual
host allocation failures outside the injected sites remain a coverage gap.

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
5. Admit ordinary exact Int arithmetic. Compare Fibonacci, factorial, and a
   small-promotion boundary case against Core. Audit the numeric runtime's
   native link inputs.
6. Share polymorphic map and fold over Boolean and managed nominal values.
   Verify their callback ABI and layout checks against Core, including
   refusal where an erased value would hide a different tuple layout.
7. From the integrated collection checkpoint, measure the three pure control
   programs in Core, hosted LLVM, standalone LLVM, and CPython. Then lower
   result-forwarding direct self-calls through the existing typed graph.
   Compare a generic list search with a captured predicate against Core, the
   original lowered graph, and the real standalone build. Check empty input,
   early and late hits, a miss, and a storage refusal before a later hit.
   Preserve the compiled depth refusal and inspect the native backedge.
8. Use the checked Core tuple-parameter proof for known calls with fresh
   arguments. Pass the proven fields to a typed entry, charge preparation
   before the first operand, and check depth after the last. Keep managed
   records for ordinary and escaping tuple uses. Compare the graph and
   executable against Core for mixed and polymorphic fields, captures,
   operand effects, and work and storage refusal. Measure Fibonacci,
   factorial, Boolean map/fold, and generic list search with identical
   source and native build settings.
9. Give binary callbacks a compatible tuple layout across the admitted word
   instantiations. Retain the checked field entry for a destructuring callee.
   Compare captured Boolean and nominal predicates, operand order, and
   backing refusal against Core.
10. Admit a tuple as an erased context under the checked word-layout
    invariant, and admit an instantiated known rank-1 callable as a value.
    Run the ordered graph search with a scalar route check and compare the
    first hit and exhaustion against Core.
11. Emit the closed nominal result from the native entry. Compare the
    unchanged ordered route and `Miss` at 72, 520, and 4,104 vertices against
    Core. Audit the native link and measure the four execution lanes.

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

The scoped native and combined fixtures compare a checked Core invocation,
execution of the lowered graph, and an executable linked with the C provider.
All three observe acquire, read, and release once in that order on both the
successful read and the null-reply path. The combined fixture runs an
interface-backed handler while the owner is live and declines the request
on the null-reply path. The provider validates the borrowed view and frees
its resource on release.

The CLI completed both combined cases with a static archive and with a
shared provider. Omitting the provider produced a link failure and left the
existing executable byte-for-byte intact. The static executable required
libc. The shared executable required libc and the declared provider.

The reservation fault checks cut the call before the provider receives
control. Refusal at acquisition has an empty provider trace. Refusal at
the subsequent read leaves the completed acquisition in the trace and
terminates before read or source release. Core, the lowered graph, and
the executable compare both the trace and the storage refusal reason.

Standalone implementation symbols use a reserved link namespace. The
provider exports `release`, which exercises ordinary foreign names that
previously collided with a standalone runtime symbol.

The workspace gate on `e81956e0` passed formatting, metadata, type checking,
build, and Clippy. Its test stage reported one failure. The 20,000-binding
evaluator stress test reaches its default Core validation work limit.
The original fixture reaches the same limit with the release runtime built
before the standalone backend changes. The fixture now shares its closed
literal in the Core graph and checks that all 20,000 bindings still evaluate
it on the same 256 KiB stack. The default validation budget still applies.

The standalone Int build matches Core on Fibonacci 22, factorial 400, and
a boundary computation that promotes past the immediate representation.
The reference graph returns the same values. The link map contains the
emitted program, the compiler's C integer object, and platform link inputs.
These executables require only libc as a shared dependency.

The polymorphic collection fixture uses one map body and one fold body at
Boolean and managed nominal element types. The reference graph and binary
agree with Core, including a captured mapper. A program that would hide a
tuple layout behind a polymorphic field is refused during preparation. The
Boolean control remains in the differential suite.

The workspace gate passed all seven stages on `04738fd1`. The merge at
`7b78c6e1` has the same tree. The [four-way baseline][baseline] uses that
tree. The search slice depends on its shared word ABI and keeps the existing
argument preparation, managed storage, failure status, and logical call
depth. Its proof requires an exact self-target without captures and a
success continuation that forwards the result unchanged. The search
predicate can capture the needle and pass through the shared word ABI.

The search slice passed all five standalone probes. The self-tail rewrite
checks that the existing argument matches the entry type and that the
failure edge forwards terminal failure. It retains shared return joins
and removes only the now-unreachable forwarding blocks. The reference
executor reuses the activation, and LLVM emits a loop in the linked search
function. The fixture matches Core across both element types, including
an injected callback allocation refusal before a hit and a skipped refusal
after a hit. The transformed recursion still reaches the existing compiled
depth limit. The [search measurements][search] record the native loop and
the larger backtracking fixture's current admission boundaries.

The complete workspace gate passed on `eddfbdda`. The merge at `ed4a2f0e`
retains the same tree and supplies the direct-argument baseline.

The direct-argument slice uses Core's certified tuple-parameter plan at
known fresh-argument calls. The fixtures pass mixed fields and captured
callables, share the rank-1 field entry at Boolean and nominal types, and
exercise existing tuples and whole-tuple capture through managed entries.
Core, the lowered graph, and native code agree on operand order and the
injected work and storage refusals. The lowered search retains its checked
tail transfer with field operands. All six standalone probes passed.
The [paired measurements][arguments] record the timing and allocation
changes, along with the separate admission gaps in the backtracking fixture.

The complete workspace gate passed on `6c72bc98`. The merge at `3113af34`
retains the same tree and supplies the baseline for the backtracking slices.

The binary callback gate passed all seven standalone probes. Ordinary
tuple records store word values in canonical word slots. Captures and
variant records keep their own layouts. A closure crosses compatible
tuple views field by field, and the adapter for a proven destructuring
callee loads the fields into its typed entry at the existing logical depth.
One generic caller handled captured Boolean and nominal predicates. The
native binary and graph matched Core on ordered arguments and injected
backing refusal.

The context gate passed all eight standalone probes. The executable
uses the unchanged recursive search implementation with a Boolean entry.
The entry checks that the selected route starts with edge 20, ahead of the
later shortcut, and returns false for an exhausted search. Core and the
lowered graph agree on both cases. The canonical layout also permits the
former erased tuple counterexample to recover the correct second field.
That checkpoint refused opaque tuple transport when a reachable type
application supplied a bare callable type argument.

The nominal result gate passed all nine standalone probes. At each of the
three graph sizes, the unchanged benchmark's first ordered route and
`Miss` matched Core and the graph executor. Observation uses the closed
instantiated type to generate typed renderers. A mixed nominal value checks
two instantiations of one data family and a backed `Int` field. Resource
refusal during observation leaves stdout empty even after a constructor
prefix has been buffered. The link maps and required shared libraries pass
the standalone audit.

The [four-lane graph benchmark][backtracking] completed at all three input
sizes for hits and misses. The separate paired standalone controls showed
no clear regression. The receipt pins the executable and source inputs
and records build time, execution time, and allocator calls separately.

The complete workspace gate and all nine standalone probes passed on
`2bdcb6de`. The local `main` merge at `f6c84460` retains that exact tree.
The [Core follow-up][core-scratch] reran the six graph cases and reproduced
the same standalone executable bytes.

The Core substitution change passed the full workspace gate on
`56f1681e`. Local `main` merged it at `37af33ea` with the tested source
and configuration and the independently added design notes. The
[callable provenance prototype][core-provenance] compared the six graph
cases and polymorphic map/fold and reproduced all seven standalone
executables byte-for-byte.

The accepted callable provenance API migration passed the complete workspace
gate on `79e50fdc`. Local `main` retains the exact verified tree at
`e6cf81f4`. The [grouped match follow-up][match-bindings] compared the same
seven inputs and reproduced all standalone executables byte-for-byte.

The grouped match branch passed the complete workspace gate on
`57dcfade`. Local `main` retains that exact tree at `e47a4c0e`.
[DN-0076][core-resumption] records the next evaluator experiment.

The callable parity slice uses one-word references for ordinary closures
and constructor functions. Generic tuple and nominal fields can carry those
references through erasure. Direct calls retain typed entries and the
checked field-argument path. Type applications of direct or forwarding
schemes use checked representation views, including local captured schemes
and imported polymorphic methods. At that checkpoint, the term work of
deferred prerequisite adapters still required a separate lowering.

The standalone probes compare results across Core, post-Core execution,
and native executables for opaque callable tuples, stored constructor
functions, a local captured scheme, the imported method product, Memory,
exceptions and outward forwarding, standard search, and pure Ticket. A
checked prerequisite adapter exercised that preparation refusal.
The existing scoped native and argument probes compare call order and
refusal. The executable probes audit the link map and shared dependencies.

The ordinary data slice lowers newtype conversions to their checked
representations and keeps the closed source type for result display. Packed
operations pass typed operands to native helpers. Invalid byte, index, and
UTF-8 results take ordinary constructor branches. Managed backing refusal
takes the terminal failure edge before publication. Each local recursive
group prepares one managed environment for its captured closures and data
slots. Guarded data initializes slots in source order and resolves them
on structural use.
Result rendering tracks the active path and prints shared acyclic values
at each occurrence.

The ordinary-data probe compares Core, the post-Core graph, and the linked
executable on newtypes, local mutual recursion, cyclic data, and packed
operations. It checks embedded NUL and Unicode rendering, persistent input
aliases, invalid byte and index alternatives, and invalid UTF-8. Packed
backing refusal and a work refusal during result rendering both leave
stdout empty.

The machine-scalar slice lowers signed and unsigned arithmetic and checks
division operands before the native operation. Checked I32 failure transfers
through ordinary calls to the nearest arithmetic boundary. Numeric probes
compare Core, post-Core execution, and linked binaries on operand order,
nested handlers, wraparound, zero divisors, and exact IEEE bit transport.

The interface-effects slice lowers deferred method adapters as captured
callables that run prerequisite applications at instantiation. Direct
schemes continue to use their checked representation views. The probes
compare imported equal-key handler slots and distinguish their behavior
when the slot arguments differ. They also compare swapped payload order,
outward forwarding, standard search exhaustion and results, and retained
Ticket completion against Core. The restricted equal-key fixture still
fails source checking.

The native ABI slice lowers authenticated scalar and readonly byte operands
through target C signatures. Signed and unsigned narrow lanes use the
target's extension rules. Floating-point lanes carry the checked IEEE bits.
The combined gate verifies scope-indexed continuations, their ordered C
observations, and explicit ticket and arena completion. The two C-oracle
mutations refuse a missing close and a close before the saved action.

The scalar and float-status fixtures compare the native result against Core
and C. Static and shared pointer and byte fixtures compare result values,
null and alias observations, call counts, and order. The shared-loader
refusal occurs before the provider runs.

The admission slice lowers retained checked Pure and Effect Core through the
same typed graph. Pure type operations enter their retained terms. Effect
Core quotation guards become terminal failure edges before the guarded
constructor and its operands. Paths that skip a guard continue normally.

The admission checks compare Core, post-Core execution, and linked binaries
for Pure Boolean map/fold, a captured Pure scheme used at Bool and Int, and
reached and skipped quotation guards. They run the linked executables after
removing the source and build scratch files.

The full workspace gate and three native provider checks passed on
`4a51f369`. Local `main` merged its exact tree at `226b657f`. The checked
Core admission probe passed again on the merge.

The follow-on integer lowering shares one path for direct and first-class
intrinsics. The probes compare base-256 parts and the negative alternative
against Core and check exact Work and Ack encodings from the network codec.
Standalone layouts use the full checked constructor ordinal. A 258-case
data type checks construction, matching, and rendering across the old
one-byte boundary. A 160-binding sequence verifies that lowering walks
straight-line bindings in one activation.

Beyond the shallow native call threshold, generated steps suspend and resume
in bounded explicit frames. The linked probes match Core for 520 direct and
captured calls, checked I32 failure handling at that depth, and observation of
a 700-link chain ending in a cycle. They also verify that explicit frame
exhaustion publishes no result. At that checkpoint, cycle checks still
scanned the active path at each recursive node.

The native import probe verifies shared libc declarations for `malloc` and
`free`, including a source `free(NULL)` call retained through LLVM optimization.
Incompatible signatures and reserved implementation names fail preparation.
The combined owned-search C oracle also passes when acquisition, replay,
ticket close, and arena release run beyond the shallow call threshold.

Standalone admits checked pure scoped callables. The lowering worklist
walks sequential bindings and exhaustive destructuring in order, and
schedules ordinary function bodies and deferred recipes with their lexical
native scopes. Its probes cover 152 destructuring binds, a 143-function
chain, short preparation work, and source rejection of an escaping scope.

Result observation generates shared workers for first-order type arguments
and specializes higher-kinded recipes with explicit captured renderers.
The recursive cases include growing and swapped type arguments, tuple
payloads, and a partial type constructor that captures an outer type
argument. A per-observation identity set tracks active recursive values.
At that checkpoint, recursive edges that expanded a higher-kinded recipe
could exhaust preparation work before observing a finite value.

Tail lowering recognizes result and failure forwarding across direct and
indirect calls. Compatible direct calls use LLVM tail transfers. The
explicit path preserves the return destination and replaces or reuses the
active frame. A 4 KiB control probe compares mutual, differing-signature,
and captured calls with Core. The untransformed graph reaches its capacity
boundary before publishing a result.

## Core parity checks

The parity target is the checked executable Core program on x86-64 GNU.
Compare the result and type, terminal failure, and ordered native effects
with the same library inputs. Verify that the final link uses the generated
object, the required non-Rust helpers, and the declared native inputs.

- Lower expressions, patterns, and layouts with explicit worklists. Compare
  the 129-term arithmetic chain and earlier binding and callable chains.
- Reuse one observer worker per nominal declaration. Compare expanding
  higher-kinded arguments, erased newtypes, shared and cyclic values, and
  results whose unused alternatives contain opaque foreign types.
- Save registers used across explicit control steps and grow control
  storage through checked allocation. Compare the 500,000-call non-tail
  execution and the injected control refusal before publication.
- Compile requests using the operations installed by checked native
  interpretations. Compare dormant callable observation, active requests,
  static and shared providers, and terminal native-resource failures.

Run the valid corpus with `cargo test --test corpus
standalone_matches_core_on_the_valid_corpus -- --ignored`. Run
`build::stage0::probe` and
`standalone_owned_search_and_native_completion_match_core_and_c` as ignored
library tests. Use the linked native tests for providers and machine scalar
boundaries. They supply the native inputs and compare modes under the same
contracts.

The full seven-stage workspace gate passed on `2ef4344f`. Local `main`
merged its exact tree at `fd062aa0`. The fixture sweep matched Core on all
304 entries that returned results under the sweep configuration. The
standalone probes, valid corpus, linked scalar and provider checks, and
combined effects and native resource gate passed again on the merge.

## DN-0077 delivery

The starting tree is `2abfda64`. Verify the linked build and Core with the
same target and native providers. The full delivery requires the positive
and negative checks in [DN-0077](../design/DN-0077-standalone-llvm-core-parity.md#evidence-required),
independent review, and the workspace gate on the integration candidate.

- **IR.** Validate the lowered graph before the first rewrite and after each
  rewrite. Reject graph mutations through standalone preparation. Compare
  the linked valid corpus, the source rejection corpus, and standalone probes.
- **Lowering.** Audit admitted Core forms and fix reproduced lowering or
  observation gaps. Check each affected form with a validated input and the
  linked executable.
- **Native binding.** Resolve symbol and ABI conflicts for both static
  archives and shared providers. Compare provider identity, native call order,
  and binding refusals under the same binding mode.
- **Runtime.** Preserve Core's resource defaults and decide the standalone
  diagnostic invocation contract. Compare injected refusals, publication,
  cleanup, and both entry emitters.
- **Retirement.** Preserve replacement coverage and migrate benchmarks, then
  apply the retirement decision and verify the workspace and final link.

The graph validator is the first production slice. The Core validator still
owns source admission. The standalone IR producer passes its graph to the
rewrites and emitter under a shared preparation meter. [AD-0018][decision]
records the resource defaults. Retirement requires its own disposition in
the build decision. Estimates depend on the binding and reporting designs.

The pre-change return-type mutation reached LLVM emission. The candidate
rejects it, a leaked success value, a mismatched variant layout, and invalid
instruction, closure, packed-test, and failure-edge shapes. Clippy, all 19
standalone probes, the linked valid corpus, and the paired source-rejection
corpus passed on the local candidate. The paired rejection check preserves
the previous output and creates no native build directory. Independent
Core graph refusal and full capture, storage lifetime, and cleanup evidence
remain open.

The verifier rejects a wider tuple view, a mismatched recursive slot owner,
unchecked packed indexing, the wrong native reply reservation, and a
deferred recipe whose feature flag is missing. It rejects a second write to
raw backing or a capture entry before LLVM emission. The two writes that
initialize a recursive capture must finish in the same block. Ordinary
reachable control edges are acyclic. Tail transfers keep their dedicated
representation. Independent re-review found no blocking issue in these
repairs.

Independently validated Effect Core exposed a lowering refusal for an
immediately applied, capture-free abstraction returning a nullary
constructor. Standalone now enters that body at the instantiation site.
Core, the graph executor, and linked LLVM agree on both this case and a
directly bound, unused canonical constructor scheme. The general treatment
of stored or captured noncallable abstractions remains in the lowering audit.
The repaired candidate passed 10 preparation and verifier tests, 20 linked
standalone probes, six native-interpretation validation tests, both source
corpus checks, the linked static and shared provider check, and Clippy.

The lowering delivery keeps explicit Effect value abstractions in managed
recipes. Instantiation runs the recipe with the checked captures, then
converts the result to the instantiated representation. A raw nullary
constructor scheme allocates its record when evaluated and forwards the
same record through a type application. The Core evaluator now recognizes
this value through a local alias, as specified by the constructor
instantiation rule.

Executable results are closed monotypes. The graph-only storage and
machine-operation result types have no Core source form, and erased root
types require an open type variable. Ordinary results therefore need no
new observer for these representations. Existing nominal renderers resolve
erased generic fields and toolchain probes cover recursive and
higher-kinded observations.

The standalone build preserves independent Core refusals for wrong dialect,
type, row, duplicate recursive binders, and altered method evidence. The
boundary fixture preserves an existing output and creates no native build
directory. Standalone preparation checks its input graph before either
rewrite. The verifier checks the work and placement of native pair reply
reservations and rejects recursive backing that can reach a normal exit
without initialization. Tag and field reads of tracked recursive references
require an initialized reference. Jump arguments preserve which edge carried
the reference, so a branch that contributes another value needs no write to
the recursive slot. Calls verify reachable captures and arguments. A slot
stores the concrete record produced by its guarded constructor. A tail-transfer
fixture retains native completion in the ordinary call continuation.

Content checks follow the constructor written to each reachable recursive
slot. Each value has one node per kind of check, including values in guarded
cycles. When a write does not dominate the use, the verifier follows origins
back to the use and stops at jumps that prove the write. A route that reaches
the use without such a jump fails the check.
Dominated uses can reuse completed slot checks that required no incoming-edge
assumption and checks that covered every alternative of a forwarded value.
Repeated joins share nodes while retaining their distinct incoming edges.

At the verifier checkpoint, two checked native operations with the same
compatible C spelling selected separate evaluator callbacks. The linked
standalone executable called the first archive's definition for both
operations. The three-call trace was `A, A, A` instead of Core's `A, B, A`.

Issue 3 keeps one lowered import per authenticated checked operation. The
[standalone provider assignments](../tools/ash.md#standalone-provider-assignments)
resolve the defining library to a selected static archive or shared object.
The archive's adapter binds to local definitions before the final link. The
shared setup checks the address owner before assigning callable pointers.
Both paths pass operands and results through the checked ABI at each call.
Ordinary linker inputs retain interposition and compatible libc imports.
Provider aliases retain one ABI per export. Static preparation identifies
the same archive by file identity. Shared startup checks loaded object
identity before allowing differently typed calls to the same export.
The split build API checks archive identity again before linking and matches
qualified selectors against retained canonical source paths. A native dependency
can use an unambiguous archive export through a weak symbol while the checked
call retains its local relocation.

### Issue 4 runtime diagnostics and failure parity

The Issue 4 starting commit is `be0cbd69`. The LLVM producer passes the
selected reason, phase, and available logical resource facts to the native
invocation owner. The owner retains the first failure and a separate teardown
failure, releases managed backing, then publishes a completed result or emits
one diagnostic. The build passes embedded messages from the source catalogue
and the source JSON schema version to the native writer. The linked reservation
and output probes exercise both boundaries.

The pre-change reservation probe reached the matching access-phase refusal
before the first native call. Core reported a two-cell request and completed
cleanup. Standalone emitted the reason code alone. The failed-write probe sent
stdout to `/dev/full`. Both paths exited with status `2`. The source CLI
reported `internal.output-write` with its explanation, and the standalone
executable emitted the code alone.

The Core and executable reservation probes match the first pair refusal, a
second pair refusal after acquisition, and a nullary refusal after the release
call. The compound observation probe injects Core's final observation-owner
refusal and standalone's memory-stream open refusal after acquisition, read,
and release. The native memory-stream teardown probes cover primary and
secondary teardown failure. Core's structural disposal uses different storage,
so those probes compare standalone's operation-specific facts with the source
runtime writer and rely on the Core disposal tests for evaluator behavior.

The startup and output checks compare Boolean and integer scalars and a
compound executable with the source CLI. They compare results and
write-failure diagnostics across
human, short, and JSON, both languages, option precedence, and locale fallback.
They check usage errors before native entry, ENOSPC and EPIPE on either
channel, and one attempted stderr write when that write returns EINTR.
The scoped probe disables allocation after the observation-owner refusal
and compares the report and exit status in every format.

Independent review reproduced three additional failures. A direct native
archive could supply the runtime's `write` or activate a memory-stream helper
unused by a scalar entry. The runtime now takes the process environment from
GNU startup and uses private Linux output and signal operations. The linker
selects stream support only when an entry uses it. The provider regression
checks that the same archive stays unused for Boolean and integer scalars and
supplies its checked `write` for an active source call. Scalar integers prepare
their decimal text without opening a memory stream. The syscall trace verifies
that the result writer retries EINTR and the diagnostic writer stops on EINTR.

Byte lookup, packed envelopes, and integer split now carry their result
reservation roles into the diagnostic. The linked probes compare the
resource, requested cells, and primary reason with Core for in-range and
out-of-range byte lookup, valid and invalid append, and the split result.

Focused verification passed.

- `cargo test --lib build::stage0::probe -- --ignored` (26 probes).
- `cargo test --lib eval::machine::native_pair_tests` and
  `cargo test --lib eval::machine::machine_storage_tests` (6 and 27 tests).
- `cargo test --lib standalone_owned_search_and_native_completion_match_core_and_c
  -- --ignored` and
  `cargo test --test program_build_native standalone_ -- --ignored`
  (1 and 7 linked tests).
- The `runtime_diagnostics`, `diagnostic_catalogues`,
  `diagnostic_reporting`, `effect_runtime`, and `region_scope_runtime`
  integration test binaries with `--include-ignored` (43 tests).
- `cargo test --test corpus standalone_matches_core -- --include-ignored`
  (17 valid and 25 rejected cases). Rejected inputs preserve the existing
  executable and create no native build directory.
- `cargo clippy --all-targets -- -D warnings`, formatting, and Markdown lint.

Injected limits target corresponding operations. Backend storage layouts
and cumulative work totals differ. The tests cover the named refusals,
the result-publication boundary, and the reported native traces. Actual host
allocation failures outside the injected sites remain a coverage gap. The
[retained integration](#retained-integration) records the final gate and reruns.

### Issue 5 hosted LLVM retirement

The starting commit is `8fe595dc` on `codex/dn-0077-implementation`.
The caller audit traced the hosted CLI and `BuildBackend::Llvm` through
`build_path`, the fixed-handler projection from checked interface linkage,
the emitter's private image coordinates, and the generated Rust entry's
evaluator callback table. The evaluator's private image, typed bridges,
runtime fingerprint, and ordinary handler elaboration have separate callers.
Standalone consumes the retained checked Pure or Effect program through
the public prepare and link path. Its control and observation emitters
both depend on the 512-frame native-stack threshold.

The retained coverage follows the published executables. The standalone
CLI fixtures compare exact typed results with source Core where available.
The shared handler matrix checks all 32 inputs, including decline and the
reply passed to a resumed suffix. The owned-search fixture checks the
result, two completion refusals, and native completion beyond the spill
threshold. The scalar fixtures compare the C ABI, including flat pointer
pairs, against the evaluator and C. The provider matrices cover archive
and shared-link identity, loader and binding failures, and call order.
The standalone fixtures inspect native build artifacts and run the
published program after deleting source or build inputs.

The migrated nominal-result fixture reproduced an observation defect.
Standalone rendered the built-in null address as `HiddenAddress : Address`.
Source Core rendered it as `<address> : Address`. The built-in declaration
has a private constructor. Its authenticated address identity must choose
the opaque renderer before nominal constructor observation.

Before retirement, the 41 standalone library checks, the 17 valid and 25
rejected linked corpus cases, the linked native provider and scalar checks,
and the owned completion probe passed. After moving the threshold into
standalone and fixing opaque address observation, all 14 migrated CLI
tests passed, including the scalar and nested address result controls.

The replacement benchmark runners passed against the release compiler at
`8fe595dc`, with frozen compiler inputs. The full suite passed 90 samples
across 19 cases with one round and no warmup. The backend probes passed
28 samples across 14 cases. Standalone rejected positional argv with
`invocation.usage` and status `2`, as expected. The graph measurements pass
inputs in source for both Ash builds. The float probe links `libm.so.6`
explicitly. Search verified hit and miss at depths 6, 9 and 12 through
source Core, the built evaluator, standalone and CPython. These runs
establish command and oracle coverage.

The suite commands use `benchmarks/suite/run_suite.py full --repeats 1
--warmups 0` and `benchmarks/suite/run_suite.py probes`. The search commands
use `benchmarks/search/run.py --standalone --repeats 1 --warmups 0`, with
and without `--goal miss`. The receipts are under `target/dn0077-issue5`
in `suite-full-final`, `suite-probes`, `search-hit` and `search-miss`.
The dashboard rendered the current receipts alongside the unchanged
historical hosted LLVM receipts and kept their labels distinct.

The retirement candidate keeps the evaluator image and typed bridges.
The CLI rejects the retired backend with English and Bulgarian usage.
The hosted-only qualification script and callback-table fixtures are
available in the starting tree. Shared evaluator reservation tests and
standalone linked failure probes continue to cover their respective paths.

The candidate's `ash build --backend standalone` linked and ran Fibonacci
and the float probe. Fibonacci printed `17711 : Int`. The float probe
linked the declared provider archive and `libm.so.6` and printed `0.1 : F64`.
Both ELF executables matched their pre-retirement bytes. The link maps show
the generated `ash-program.o` and GNU startup. The dynamic dependencies
are `libc.so.6` for both executables and `libm.so.6` for the float probe.
The map, symbol and image marker checks found no Rust runtime dependency
or embedded Core image. The repeated audit used a read-only copy of the
verified default compiler and matched its hash before and after the
builds. See `target/dn0077-issue5/final-link-reviewed.log` and the link
maps under `target/dn0077-issue5/final-link-reviewed`.

`cargo xtask verify` passed all seven fresh stages on the first review
snapshot in 931 seconds. See `target/dn0077-issue5/verify/latest.json`.
The explicit LLVM reruns on that snapshot passed 41 standalone library
checks, the owned completion probe, and 24 linked integration tests.
The workspace gate also ran the source rejection corpus and the
localized retired-backend rejection.

Independent review found a missing standalone stdout oracle on dashboard
measurement cards and ambiguous labels on the historical coverage
assessment. The dashboard now shows the typed lane oracle and labels the
historical hosted assessment. Three suite and four dashboard unit tests
passed. The mixed dashboard rendered both receipt generations and kept
their raw receipts byte-identical. The reviewer also checked the repeated
link audit with the pinned compiler. Re-review found no blocking findings
on the repaired patch (`47589f6d2bf0a3b62dede22e7f24530d4e9fea39d337311c624c217be78d7e80`).
The fresh gate for the final candidate, including this evidence record,
is recorded in `target/dn0077-issue5/verify-final/latest.json`.

[decision]: ../decisions/AD-0018-standalone-llvm-builds.md
[parity]: ../design/DN-0077-standalone-llvm-core-parity.md#parity-target
[verification]: ../design/stage-0/README.md#run
[baseline]: ../design/stage-0/README.md#four-way-baseline
[search]: ../design/stage-0/README.md#generic-list-search
[arguments]: ../design/stage-0/README.md#direct-tuple-arguments
[backtracking]: ../design/stage-0/README.md#ordered-graph-backtracking
[core-scratch]: ../design/stage-0/README.md#core-type-substitution-on-the-graph-benchmark
[core-provenance]: ../design/stage-0/README.md#callable-provenance-prototype
[match-bindings]: ../design/stage-0/README.md#grouped-match-bindings
[core-resumption]: ../design/DN-0076-core-continuation-resumption.md
