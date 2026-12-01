# DN-0077: Standalone LLVM parity with Core and retirement of hosted LLVM

- ID: `DN-0077`
- Status: accepted
- Related: [AD-0018](../decisions/AD-0018-standalone-llvm-builds.md),
  [TASK-0077](../tasks/TASK-0077-standalone-llvm-builds.md),
  [DN-0072](DN-0072-stage-0-native-executable-requirements.md),
  [DN-0071](DN-0071-block-lowering-experiment.md)

This note records the parity target for standalone LLVM, the implementation
questions that governed the work, and the evidence required for retirement.
[AD-0018](../decisions/AD-0018-standalone-llvm-builds.md) governs current build
behavior and records the retirement of hosted LLVM.
[PR #334](https://github.com/dikini/ash-lang/pull/334) retained the standalone
parity delivery and hosted LLVM retirement on `main` at `bc80b087`.
[TASK-0077](../tasks/TASK-0077-standalone-llvm-builds.md#retained-integration)
records the reviewed tree match, pre-merge gate and retained test rerun.
The specification governs Core admission and execution.

## Parity target

On the supported x86-64 GNU target, every independently validated executable
Pure or Effect Core program must be accepted for standalone lowering. Every
program that fails Core validation must be rejected before standalone lowering.
Reuse the independent Core validation boundary for both dialects. A lowering or
representation limitation on a validated program is a parity defect. When Core
admits a new executable form, its standalone lowering and differential evidence
belong in the same delivery.
[Core validation](../../spec/elaboration.md#validation-boundary)

For the same admitted native bindings, standalone must preserve the result
and its displayed type, or the terminal failure at the corresponding point
in execution. Compare which work completed, the order of native calls and
releases, and the outcome of managed teardown. A valid program can fail when
the build or runtime resolves a required native binding. Compare binding
failures under the same binding mode and report them at the point of
resolution.
[Core execution and native-binding admission](../../spec/dynamic-semantics.md#initial-configuration)

Use equivalent target, toolchain, and provider conditions when comparing builds.
Record tool, linker, loader, and host resource failures at their own boundaries.
Keep standalone executables free of Rust runtime dependencies and embedded
Core images. Compiler-host transformer invocation is a separate entry contract
from executable Pure and Effect Core.
[DN-0072](DN-0072-stage-0-native-executable-requirements.md)

## Parity work and evidence

[TASK-0077](../tasks/TASK-0077-standalone-llvm-builds.md#core-parity-checks)
records a 304-entry sweep of fixtures that returned results, a valid-corpus
comparison, and separate linked probes for effects, scalars, native completion,
tail transfers, and explicit control. The delivery also checks Core validation
refusals and terminal failures.

The following work items record the questions and starting observations that
guided the completed delivery.

### Confirm lowering and observation gaps against validated Core

Effect Core admits function materialization, inert constructor values and
variables, transparent type-operation wrappers, and authenticated method adapters
with restricted bodies. It rejects arbitrary tuple and nominal construction
inside a type abstraction. Recursive polymorphic function initializers require
one abstraction directly over a function or intrinsic. Ordinary composite fields
and entry results cannot contain nested schemes. Use the
[abstraction rules](../../spec/elaboration.md#explicit-rank-1-operations)
and [validation rules](../../spec/elaboration.md#validation-boundary) to qualify
fixtures before changing the representation.

Audit admitted abstraction and instantiation forms against
[standalone scheme lowering](../../src/build/stage0/lower/scheme.rs). If an
admitted form needs a new representation, use the smallest one that preserves
capture retention, evaluation at each deferred instantiation, and failure
order. For each entry representation excluded in
[lowering](../../src/build/stage0/lower.rs), show why Core validation rules
it out or retain a validated example that standalone must support.

The [current observer](../../src/build/stage0/lower/observe.rs) shares one worker
per nominal declaration and passes renderer arguments at runtime. The
[observation probe](../../src/build/stage0/probe/generic_observation.rs) covers
recursive higher-kinded arguments that expand, higher-kinded newtypes, and deep
values. Use these as controls. A preparation exhaustion claim needs a reproducer
against the current implementation and a measurement of which phase spends
the work.

### Preserve native binding identity and ABI

The evaluator dispatches through bindings associated with original checked
symbols. Standalone emits native references in the platform link namespace.
Its [current collision checks](../../src/build/stage0/native_symbols.rs)
protect process entry points, C stream objects, and runtime ABI signatures, and
allow compatible libc declarations. The build renames and localizes generated
helpers before linking providers. Existing
[linked tests](../../tests/program_build_native.rs) exercise provider symbols
with names that overlap generated helpers.

Keep the process and libc ABI checks while finding a way to admit valid Core
bindings that cannot be represented safely by a direct reference. Compare direct
references with isolated bindings or typed indirection where needed. Check
selected provider identity as well as the ABI. Include static and shared inputs,
interposition, compatible libc imports, and conflicting names and signatures.
A blanket helper-prefix reservation would reject currently supported providers
and would leave the libc and process collisions to solve.

Static linking reports an unresolved required symbol at link time and preserves
any existing executable. An explicitly loaded library reports failure when the
runtime opens it or resolves its required symbols, before any call through
that binding. Shared dependencies of a built executable use the platform
loader. A missing dependency can stop the process before Ash execution.
[Native deployment](DN-0072-stage-0-native-executable-requirements.md#native-bindings-and-deployment)
[Native link inputs](../tools/ash.md#native-link-inputs)

The [explicit native-binding evaluator entry](../../src/driver.rs) admits a
caller-supplied table with missing entries. If execution reaches one, Core
evaluates the request operand and selects the exact symbol before reporting
`runtime.foreign-binding`. A local probe with an empty table returned Unit on
the skipped branch and reported this failure on the reached branch. With a
direct reference and no provider, standalone reported an undefined
`fixture_touch` symbol at link time. These outcomes follow their respective
binding modes.

### Align runtime resource behavior and diagnostics

Ordinary Pure and Effect evaluation start with an unbounded work meter and
check actual frame reservations. Standalone also starts with a maximal work
meter and has no finite default for explicit control storage.
[AD-0018](../decisions/AD-0018-standalone-llvm-builds.md) calls for bounded
producer work and checked explicit activation storage under Core's default
runtime limits. Compare work and storage refusals in equivalent conditions.
The [evaluator](../../src/eval/machine.rs) and
[standalone emitters](../../src/build/stage0/llvm.rs) use different storage
representations, so match injected refusals at corresponding operations.
Compare refusal before publication, including reservation before a native
call, completed effects before refusal, and failure during observation.

The source CLI supplies the structured diagnostic reference. Generated
evaluator hosts print plain errors. Both standalone entry paths initially
printed bare reason codes, including for output-write failure. Cover the
[scalar entry](../../src/build/stage0/llvm.rs) and
[compound entry](../../src/build/stage0/llvm/observe.rs) with the same reporting
contract. Preserve the primary reason, phase, resource facts, cleanup status
and any teardown failure. Match the source CLI's human, short, and JSON
formats, English and Bulgarian wording, and locale selection. Specify how a
built executable selects those settings, including explicit locale and
environment precedence. Use the canonical catalogue and JSON schema, with
preparation before execution and allocation-independent reporting on failure.
One candidate is to generate localized message data at build time for a small
native writer.
[AD-0010](../decisions/AD-0010-human-diagnostic-presentation-and-localization.md)

### Validate post-Core IR at each consumer boundary

Establish the initial graph contract by construction or validate it before
the first transform. Validate each transform's output before its next
consumer. Check termination, SSA dominance, block argument types, call
signatures, layout and tag refinements, success-only values, and lifetime and
cleanup obligations on transfers. Include the instantiation rewrite performed
during [lowering](../../src/build/stage0/lower.rs) and the
[tail rewrite](../../src/build/stage0/tail.rs).
[DN-0072 validator contract](DN-0072-stage-0-native-executable-requirements.md#validator-and-llvm-boundary)

### Retire hosted LLVM

The following criteria governed the completed retirement.

Retire hosted LLVM after the replacement passes the parity and retained
coverage gates below and the build decision records the retirement. Audit
the CLI and Rust build API, including fixed-handler linkage, generated-host
entry points, and evaluator hooks. Move the 512-frame spill threshold to an
owner used by standalone before removing its hosted definition. Preserve
behavioral coverage for handler replies, native completion, scalars, and
provider binding. Remove tests for retired implementation details after
checking their remaining callers.

Migrate the [suite benchmark](../../benchmarks/suite/run_suite.py) and the
[search benchmark](../../benchmarks/search/run.py), including their tool and
output expectations. Update the tool documentation, localized usage and
diagnostics, and architectural decisions as part of retirement. Existing
benchmark receipts describe their recorded backend and revision.

## Evidence required

- Compare validated Pure and Effect Core inputs through Core execution,
  the lowered graph where applicable, and the linked standalone executable.
  Keep the [valid corpus](../../tests/corpus.rs) as a standing check and
  add qualified Core fixtures when source cases cannot reach an admitted form.
- Test the independent Core validator with wrong dialect, forged authority or
  evidence, and invalid type, row, or recursive-binding structure. At the build
  entry boundary, verify that Core refusal stops standalone lowering and
  emission. The standalone preparation API takes checked Core.
- Check missing required symbols at static link time and missing shared
  dependencies at load time. For explicit dynamic binding, check library-open
  and required-symbol failures when the binding is resolved. For a mode that
  accepts incomplete callback tables, check reached and skipped requests.
- Compare terminal failures across evaluation, reservation, observation,
  output and teardown. Check reason, failure point, result publication,
  process status, and external call and release traces as applicable. Include
  both entry paths for diagnostic format and output-write failures.
- Mutate post-Core graphs at the transform boundaries to check rejection of
  invalid dominance, edge arguments, call signatures, unrefined field reads,
  leaked success-only values, and invalid lifetime or cleanup transfers.
- Audit the final link and exercise the replacement build and benchmark
  commands before retiring the hosted option. Confirm that preserved
  behavioral tests reach the actual standalone executable.

Actual host allocation failures outside the injected sites remain a coverage
gap. The [runtime diagnostics evidence](../tasks/TASK-0077-standalone-llvm-builds.md#issue-4-runtime-diagnostics-and-failure-parity)
records the scope of the injected checks.
