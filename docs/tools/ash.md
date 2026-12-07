# The `ash` Executable

`ash` loads and runs one modular Ash program:

```text
ash [--message-format human|short|json] [--locale NAME] [--cache-dir DIR|--no-cache] [--root name=path]... <entry-file>
```

The invocation requires exactly one entry path. Options must precede that
path. The executable reads UTF-8 Ash source files and does not read a program
from standard input.

## Source-hole synthesis

The source driver fills a checked `?name` during Core lowering. The default
provider tries in-scope bindings and a bounded set of literals. Source bytes
retain the hole. `--no-synthesis` rejects a source hole at lowering, including
when a synthesis-enabled build previously cached that module.

Use `--synthesis-input FILE` on `ash` or `ash build` to supply snippets or an
explicit choice. Paths are relative to the JSON file. The optional `offset`
is the byte offset of `?` and can distinguish repeated labels in one file.
Each selector must match exactly one hole. After source edits shift a hole,
refresh a recorded offset before replaying its choice.
Supply one expression per snippet. Write newtype declarations and fresh
scope expressions in the surrounding source so the compiler can verify their
source coordinates.

```json
{
  "holes": [
    {
      "file": "chooser.ash",
      "label": "body",
      "candidates": ["left", "right + 1"],
      "selected": "right + 1"
    }
  ]
}
```

`ash --review-synthesis [--synthesis-input FILE] ENTRY` compiles the source
and emits JSON review records. A record includes the typed request when the
checker reaches the hole. The request names the expected value type and
effect row, visible typed bindings, active lexical evidence and enclosing
obligations. The record also includes the selected expression, its Core and
bounded candidate-checking results.
The command stops after compilation. If a hole remains unresolved, its
review record has a null selection and reports any rejected candidates and
whether a work budget was exhausted. Each module allows up to 32 candidate
selection trials. Discovering typed requests uses a separate compiler work
budget. A failed combination can carry a
compilation diagnostic even when an individual candidate's status is
`unchecked`. Supply a successful review result as `--synthesis-input` to
replay its selected expressions through ordinary checking. Inputs can be up
to 16 MiB, with up to 65,536 bytes of candidate and selected snippet text.
Use the compact manifest form above to replay choices from a larger review.
The private cache binds the producer's retained selections to its verified
Core and checks the selection inputs before reuse.

## Revision-bound compiler services

On Linux, `ash mcp --workspace DIR` serves the configured workspace over
stdio. Use `--root NAME=DIR` to configure additional import roots and
`--cache-dir DIR` or `--no-cache` to select the verified module cache. The
server negotiates MCP and advertises four tools. Its stdout carries only
newline-delimited JSON-RPC messages. See the [MCP stdio transport][mcp-stdio].

- `check_skeleton` takes `entry` and an optional `assumption_policy` of
  `allow` or `deny`. Supply `selections` as authored fills or `replay` as
  an exact saved selection. The response includes a revision, discovery and
  checking coverage, and reached holes.
- `inspect_hole` takes `revision` and a `hole` with the returned `file`,
  `label`, and byte `offset`. Set `expanded: true` to include all visible
  bindings.
- `check_candidates` takes `revision`, an exact `hole`, and ordered
  `candidates`. An optional `max_trials` sets the trial quota. The response
  includes reports in candidate order and a replay when a checked candidate
  has only conclusive rejections before it.
- `run_spec_test` takes `revision`, optional `replay`, and a `spec` request.
  Complete source checking, assumption admission and independent Core
  validation precede execution.

[mcp-stdio]: <https://modelcontextprotocol.io/specification/2025-11-25/basic/transports>

A fill contains a `hole` coordinate and an `expression`. The compiler
checks fills as read-only overlays. Repeated labels use the offset of each
question mark. The first owning error can stop discovery or body checking
before it reaches a hole. Inspect returns only the holes the checker reached.
The compact view ordinarily shows eight bindings, ranking checker-known
permissions, resolved proposition references, lexical Scope support, and
matching value or callable result types. Bindings with restricted copying or
dropping and resolved proposition dependencies stay in the compact view even
when they exceed eight. Permission flags describe the type. For a terminal
hole with a known straight-line prefix, `residual_use` gives the remaining
requirement for a restricted binding. The same field can describe a terminal
Boolean match arm when the incoming demand is known through its scrutinee.
A hole that fills the sole initializer block can also report `no_further_use`
when the enclosing equation directly returns its restricted parameter afterward.
`scope_phases` can report `Unissued`
for a fresh Scope. It can report `Live` after a direct imported acquisition
called with `()`, and `Closed` when the next initializer passes the acquired
owner to a checked retirement. `scope_apartness` reports the pair of Scope
identities when the terminal prefix establishes two nested fresh Scopes.
An opaque prefix, including an earlier authored hole, can leave these fields
absent.

`pending_call_precondition` can report a checked imported callee's input
clause when the hole is the only expression in the block passed as its
whole argument. In the clause, `arg` denotes the value supplied by the hole.
The report includes byte ranges for the defining callee and clause in
the provider, and for the call and argument block in the caller.

`active_scoped_assumptions` can report checked explicit assumptions at a
terminal `Unit` hole reached through a simple block prefix. Each entry
includes the proposition, its byte range, and the same identity used in
completed-check notices. An empty array records a checked scope with no
active assumptions. The field is absent when checking cannot establish
the scope within the inspection limits.

Expanded inspection pages through all visible bindings. Continue with
`binding_start` set to the last response's `next_binding`, using the same
revision, hole, and expansion mode. Each page contains at most 32 bindings
and reports how many visible bindings are outside the page.

Responses have `schema_version`, pinned `revision`, `status`, the last
completed stage, coverage, diagnostics and separate assumption notices.
Coverage lists the workspace producers the compiler validated.
`coverage.producer_artifacts` maps each checked module path to one artifact
digest computed from both its Core and execution metadata digests. Use this
combined digest to compare producers across replay and trial results.
A canceled request can have partial coverage. A changed import route or
source makes a live revision stale. An evicted revision or an unreached
hole is unavailable.

The server retains the eight most recently opened distinct revisions.
Each discovery can retain at most 4 MiB of workspace source bytes and 4,096
filesystem lookup observations. Send requests under 256 KiB. Reports have
a 256 KiB payload budget and the complete framed response has a 1 MiB
budget. The server bounds its queue at four requests in addition to the
active request. Candidate requests allow up to 16 ordinary expressions
of at most 4,096 bytes each, with at most two concurrent trials. Each
trial uses the compiler's ordinary work limits and an isolated checking
state. Authored and saved overlays allow up to 64 fills and 65,536
expression bytes in total. Candidate trials write no verified module cache.

Reapply a returned `selection` with `check_skeleton` or `run_spec_test`.
Applying a selection creates a new revision. For exact replay, keep the same
entry, workspace, roots, compiler, sources, policy and sibling fills. For a
new check of edited sources, pass the saved expression as an authored fill
using the current hole's coordinate.

The command-line equivalents for opening a revision, applying exact replay
and explicitly running a specification test are:

```sh
ash check-skeleton --workspace ./project main.ash
ash check-skeleton --workspace ./project --replay-input selection.json main.ash
ash test --workspace ./project --replay-input selection.json \
  --spec-input fixture.json main.ash
```

For authored fills, pass an array of fill objects with `--selection-input`.
Use the same root configuration and assumption policy in all replay commands.
`ash`, `ash build`, `ash check-skeleton` and `ash test` accept
`--assumption-policy allow|deny`. The default policy is `allow`. Ordinary runs
and builds write notices for checked explicit assumptions to stderr under the
allowing policy. JSON format uses a separate notice record for each
assumption, including its
defining source coordinate and import route. Standard output still
carries the observation or executable path.
`ash` and `ash build` also accept `--deny-assumed` for strict admission.

A fixture manifest names a normal result and its displayed type or a stable
runtime failure code. For example, `fixture.json` can contain:

```json
{
  "kind": "fixture",
  "expected": {"kind": "result", "value": "42", "value_type": "Int"},
  "work_limit": 100000
}
```

Use `{"kind": "failure", "reason": "runtime.work-budget-exhausted"}` as the
expected observation to check bounded execution. `ash test` emits JSON.
Target execution starts on this explicit request. Compiler syntax
transformers retain their compile-time boundary.

`ash test` and MCP `run_spec_test` run fixture manifests in the Core
interpreter. For a fixture that requires an explicit native provider,
supply the provider to `ash build`, run the resulting executable, and compare
its result or failure with the expected observation.
[Native link inputs](#native-link-inputs)

### Property manifests

Use a property manifest to evaluate a checked contract against a subject
with matching input and result types. Select public names by source module
route and declaration name. For example, with `provider.ash` in the
entry's directory, `provider.split` names its exported contract.
For a provider reached through a configured root, use a route such as
`@std.library.provider.split`. The module must be in the pinned entry graph.
`provider.faulty` can name a different callable with the same types.

```json
{
  "kind": "property",
  "property": {"kind": "contract", "declaration": "provider.split"},
  "subject": "provider.faulty",
  "boundary": [{"kind": "int", "value": "0"}],
  "generator": {"kind": "integer_range", "minimum": "1", "maximum": "65536"},
  "shrinker": "structural",
  "cases": 32,
  "shrink_steps": 32,
  "work_limit": 100000
}
```

Pass the manifest through `ash test --spec-input` or the MCP
`run_spec_test` request. Set `--result-dir DIR` to choose where to write
receipts and reusable results. Otherwise the runner uses the module cache's
`spec-test-results` subdirectory when a module cache is selected. With
`--no-cache` or no selected module cache, it falls back to
`$XDG_CACHE_HOME/ash/spec-test-results` if `XDG_CACHE_HOME` is absolute, then
`$HOME/.cache/ash/spec-test-results` if `HOME` is absolute. If neither base
path is available, a property request needs `--result-dir`. The `--no-cache`
flag disables module caching. Property receipts and cached test results
still use the selected result directory.
Contract declaration and subject names can use a pinned named-root route
such as `@std.math.split`. That route must reach a public term in the
checked revision.
The runner prepares a checked executable for the selected proposition
and runs it only after admission. The property profile uses no native
providers.

To test a law, set `property` to
`{"kind":"law","instance":"RightIdentity(good)"}`. Write the instance in
the entry module's namespace. The operation arguments in the instance
select the callables to execute. The companion must be able to access
those callables. An imported interface method uses the implementation
selected by the original law instance. The companion replays the authored
qualification and implementation selectors and checks each direct call.
This route admits monomorphic method selections with scalar interface
arguments. Method input and output can use Unit, Bool, Int, bare visible
nonrecursive data, and tuples of these sorts. The supported whole-argument
integer delegation also checks the exact selected prerequisite method.
A law can omit `subject`.
If supplied, it names an operation already selected by the instance. Case values supply leading
`forall` binders in declaration order. Use the binder's value directly
for one binder, a tuple for several, or Unit for a closed proposition.

The runner checks boundary inputs first. It then draws the specified
number of generated attempts. The precondition can discard a case.
A completed pass requires at least one admitted case. A false oracle
returns a typed counterexample. An exhausted or cancelled run has its
own status. A structural shrink checks smaller inputs in tuple and
payload order. The report retains the original failure and the last
smaller input that reproduced it.

Mathematical `Int` inputs use signed decimal text. Booleans have
`{"kind":"bool","value":true}`, Unit has `{"kind":"unit"}`, and
tuples have `{"kind":"tuple","fields":[...]}` in source order. A
constructor case names its canonical defining `module`, `nominal`,
and constructor `name`, with `payload` present when the constructor
takes one. A `samples` generator chooses from its typed `values`
array with the recorded seed. `shrinker: "none"` preserves the first
failure without attempting smaller cases.

For a contract with leading `forall` binders, use a tuple case. Put the
whole callable argument first, followed by the leading `requires` binders
and then the leading `ensures` binders, each in declaration order. A tuple
argument remains one field. Use `samples` to generate these tuple cases.
For a contract without leading binders, supply the whole argument
directly. Preparation rejects a quantifier inside the proposition. A
sampled universal precondition can admit a test case. The subject call
still needs its full ordinary precondition when it declares one.

Without an explicit seed, the runner draws a fresh seed before cache lookup.
It persists the actual seed and pinned inputs under `runs/` before
executing the first case. To replay a batch, supply the report's
sixteen-digit hexadecimal `seed` and its `fingerprint` as
`exact_replay`. Supply `force_rerun: true` to execute again on matching
inputs even when a result exists. To retry a concrete failure, use the
typed value from `counterexample.original` or
`counterexample.smallest_found` as `concrete`. That request
executes only the supplied case.

A completed pass or counterexample can satisfy a cache lookup after the
current revision and assumption-policy checks. A cache hit sets
`cached: true`. The inputs include the complete executable revision,
oracle, seed, generator, boundary cases and limits. A provider body edit
changes the executable revision. Test outcomes carry no proof authority.

Requests can specify up to 256 generated attempts, 256 boundary cases,
2,048 shrink attempts and 10,000,000 work units per case. The runner
keeps receipts and reusable results until the result directory is removed.

## Known checker issue with opaque logical sorts

An imported `pub opaque type` retains its nominal identity and hides its
constructors. A proposition that uses such a type for quantification and
equality only needs the defining module's sort admission. The current checker
tries to derive admission from the importer's constructor metadata and rejects
the type with `contract.fragment`.
[Propositions and laws](../../spec/static-semantics.md#propositions-and-laws)
and [public, private, and opaque declarations](../../spec/name-resolution.md#public-private-and-opaque-declarations)
describe the sort and visibility rules.

Save this as `provider.ash`.

```ash
no prelude
pub opaque type Token = Token(Int)
pub law Reflexive = forall (t : Token). t = t
prove checked = Reflexive
```

Save this as `main.ash` in the same directory.

```ash
no prelude
import provider as P

law LocalReflexive = forall (t : P.Token). t = t
prove check_local = LocalReflexive

main : Unit -> Unit
main () = ()
```

Run `ash check-skeleton --workspace . --no-cache main.ash` from that directory.
The provider's own proof checks. The importer's proposition is rejected even
though it only mentions the type and compares a value with itself. Replacing
the two local law and proof lines with `prove imported = P.Reflexive` reproduces
the rejection through the public law. Changing `pub opaque type` to `pub type`
makes both importer variants check.

## Known checker issue with preconditions in methods

The checker rejects a direct call from an implementation method to a global
with an explicit `requires` clause. It reports `contract.fragment` before
trying to prove the precondition, even for an effect-free method over `Int`.
The [ordinary caller rule](../../spec/static-semantics.md#callable-contracts)
requires a proof for the actual argument at each direct call.

Save this as `main.ash`.

```ash
no prelude
id : Int -> Int requires 0 <= arg
id x = x

interface Step<A> {
    step : A -> A
}
impl Step<Int> {
    step input = id(0)
}

main : Unit -> Unit
main () = ()
```

Run `ash check-skeleton --workspace . --no-cache main.ash`. The method call
reports `contract.fragment` with either `requires 0 <= arg` or `requires true`.
The same direct call in a top-level function checks with either clause. With
`requires 0 < arg`, that top-level call reports `contract.precondition`. The
method call also checks when `id` has only `ensures result = arg`.

## Known checker issue with postcondition order

The checker reads local contract signatures before checking bodies, then
checks bodies in source order. A caller on a normal return can use a callee's
postcondition only after the callee's proof is established. The current
schedule can reject a valid caller whose callee appears later in the file.
[Callable contracts](../../spec/static-semantics.md#callable-contracts)
defines when a postcondition is available to a caller.

Save this as `main.ash`.

```ash
no prelude
use : Int -> Int ensures result = arg
use x = id(x)

id : Int -> Int ensures result = arg
id x = x

main : Unit -> Unit
main () = ()
```

Run `ash check-skeleton --workspace . --no-cache main.ash`. The checker reports
`contract.postcondition` at `use`. Moving `id` above `use` makes both proofs
check.

The agreed correction is to check callee groups before callers, independent
of declaration order. Check mutually recursive functions as one group so
the checker terminates. Calls within the group still establish preconditions,
and proofs inside the group may only use postconditions from established
contracts outside it.

## Known parser issue with `<=`

The [proposition grammar](../../spec/syntax.md#grammar) spells the
comparison operator `<=`. The parser also accepts a space or tab between
`<` and `=` and treats the pair as `<=`.

```ash
no prelude
law Bound = 0 < = 0
prove bound = Bound

main : Unit -> Unit
main () = ()
```

Save this as `main.ash` and run
`ash check-skeleton --workspace . --no-cache main.ash`. The checker accepts
the spaced spelling. The correct behavior is to reject whitespace inside
`<=` and continue to accept whitespace around it, as in `0 <= 0`.

## Incremental module cache

`ash` and `ash build` use the private incremental cache at
`$XDG_CACHE_HOME/ash` when `XDG_CACHE_HOME` is absolute. An unset, empty, or
relative `XDG_CACHE_HOME` falls back to `$HOME/.cache/ash` when `HOME` is
absolute. Without an absolute path from either variable, there is no default
cache location.

A nonempty `ASH_CACHE_DIR` overrides the default location. An explicit
`--cache-dir DIR` overrides both. Use `--no-cache` to skip private cache reads
and writes regardless of the environment. Supply at most one cache option,
before the entry path.

With the experimental `resource-calibration` feature, setting
`ASH_CALIBRATION_OBSERVE` or `ASH_CALIBRATION_LIMIT` skips automatic cache
discovery. `ASH_CACHE_DIR` and `--cache-dir` still select an explicit directory.

Cached containers are private to the exact compiler revision and keyed by
canonical module identity, source text, resolved dependency graph, dependency
semantic hashes, and selected syntax hashes (including procedural transformer
helper closures). The shipped `@ash.prelude` module is cached through the same
path. Entries are published via unique same-directory temporary files and atomic
`rename()`. Ash rebuilds corrupt, truncated, or mismatched entries from source
and continues if private cache storage is unavailable.

A contract-bearing private container carries a separate audit section.
Ash checks an audited producer against its exact source and its selected
inputs, including contracts, and independently validates the resulting
Core. It compares the stored container with that checked result before
reusing the stored Core and execution metadata for linking. Within the
same compiler process, an eligible unchanged consumer can reuse an exact
container that process has already checked. This shortcut covers consumers
of callable contracts with complete premise keys that contribute no local
contracts, law proofs, or assumptions.

Exposed contract facts participate in importer cache keys. An updated
producer supplies its current assumptions even when an unchanged consumer
reuses its check. Ash applies the current graph's checked inventory before
entry execution, native emission, and cached test-result reuse.

## Explicit Core artifacts

`export-core` checks a source graph and writes one verified dependency as
an `.ashm` file. `admit-core` checks a source entry using the supplied
dependency artifact and prints the evaluation result.

```text
ash export-core --module dep.ash --output dep.ashm entry.ash
ash admit-core --prebuilt dep.ash dep.ashm --receipt-dir ./receipts entry.ash
```

In the second command, `dep.ash` names the producer's canonical module path.
Its parent directory must exist and the entry's import must resolve to that
identity under the usual owning-root rules. The producer's source file may
be absent. Supply one `--prebuilt SOURCE ARTIFACT` pair per supplied dependency.
Both commands accept the usual diagnostic options and repeatable
`--root name=path` options before the entry path.

`export-core` withholds artifacts from graphs that require source-backed
checking for laws, contracts, or explicit assumptions. This can prevent
exporting a dependency with none of those declarations when another module
in the graph requires source-backed checking.

**Known diagnostic bug.** When this restriction withholds the requested
artifact, `export-core` can report that the module is "outside the checked
source graph" even when the module was checked and belongs to that graph.

The source-free profile admits ordinary monomorphic runtime terms with
primitive, tuple and function types. Strict assumption admission and
the use of law or contract proofs require authenticated producer provenance.
`admit-core --deny-assumed` reports this dependency error before execution.
The runtime-only profile does not supply proof or assumption provenance.
Exported syntax,
producer quote and transformer hosts, local nominal and foreign declarations,
and Core that uses interface method evidence require source-backed admission.
The loader checks the Ash milestone, Effect Core dialect, container revision,
compiler fingerprint, canonical identity, dependency premises, and selected
syntax fingerprints. Input containers may use up to 16 MiB, with each decode
phase capped by the compiler's type-work limit. The regular module graph limits
apply across the graph. An incompatible, invalid, or unsupported artifact
produces a dependency diagnostic.

The consumer checks the artifact's Core against its summary and derives and
compares its execution metadata. Source correspondence remains a producer
premise. It includes the source spellings, visibility, selected syntax
census, and the original text behind retained diagnostic coordinates. The
consumer uses unknown capture facts in source checking when a capture graph
requires source-elaboration evidence.

With `--receipt-dir`, keep the directory in the consumer's local trust domain.
A receipt is keyed by the SHA-256 digest of the complete container and the
matching compiler fingerprint. Later loads recheck graph and syntax premises
and the dependency source bounds before using it. In the absence of a
matching receipt, the consumer checks
the Core again. Omitting `--receipt-dir` verifies every load without writing
receipts. The explicit artifact flow does not use the private incremental
cache.

## Building an executable

The default program-build path generates a Rust host containing private
checked Core, the existing evaluator and typed native bridges on Linux x86-64
GNU. Foreign calls support Address/Bytes pointer arguments, Address or flat
Address-pair results, Unit as C void, and by-value machine scalars.

```text
ash build --output ./program [--backend evaluator|standalone] \
    [--target TARGET] [--cargo-target-dir PATH] [--cache-dir DIR|--no-cache] \
    [--native-static-for LIBRARY=PATH]... \
    [--native-shared-for LIBRARY=PATH]... \
    [--native-static PATH]... [--native-shared PATH]... entry.ash
./program
```

The target is `x86_64-unknown-linux-gnu`. Repeatable `--root name=path` options
configure imports as in ordinary execution. Diagnostic options may precede
`build` or follow it, before the entry path.
Build options must precede the entry path. Supply `--output` exactly once.
Success prints the executable's absolute path. The executable runs without
the original Ash sources. An evaluator executable prints the result value.
A standalone executable prints the result value and its type.

Evaluator builds package independently checked Core and reconstruct it
with fresh identities at startup. Building an evaluator host requires the
matching Ash checkout, Rust toolchain and cached Cargo dependencies.
Cargo runs offline with one build job.
`--cargo-target-dir`
selects a reusable build cache; otherwise the tool uses `CARGO_TARGET_DIR` or a
cache inside the generated project. Generated Rust, its manifest and the native
tool log remain in a fresh `.ash-build` directory beside the requested output.
After copying, the build removes only its generated Cargo root package from a
shared cache, including executable aliases and leaf build metadata. Shared
dependencies and current test executables remain. A private cache inside the
generated project is removed completely. Publication follows successful cleanup.
Failed linking preserves an existing output executable and its diagnostic log,
while cleanup retires partial generated Cargo artifacts. A cleanup failure also
preserves the existing destination and records its cause in the native build log.
A compiler/runtime
configuration mismatch rejects during Rust compilation, before publication;
startup checks compatibility again.

The Rust API separates `driver::compile_path`, `build::prepare_program` and
`build::build_prepared`. The prepared phase owns generated inputs and is
consumed by linking. Reusable compiled programs retain the source provenance
needed by preparation. Set `BuildConfiguration::backend` to
`BuildBackend::Evaluator` or `BuildBackend::Standalone`. Use
`build::build_path` to run all three phases in one call.

`BuiltProgram::generated_source` and `BuiltProgram::build_log` still return
retained working records. Callers own their lifetime: keep useful records while
a PR or checkpoint is live, then preserve lasting conclusions and scoped results
in documentation and discard obsolete build/review history when the PR closes.
Keep records needed by another live PR or checkpoint until that need ends.
The generator does not infer PR closure or delete published executables.

### Standalone LLVM builds

Select `ash build --backend standalone --output ./program entry.ash` on
x86-64 GNU. The profile observes Boolean, Int, Unit, machine scalars, Bytes,
String, tuples, and ordinary nominal data. Module and local newtypes
use their checked representations. Results keep the original nominal type
spelling. Function and address values render as `<function>` and `<address>`.
The profile supports recursion, higher-order calls with captures, and guarded
recursive data. Recursive data renderers accept reusable renderer closures for
type arguments, including partially applied type constructors. Observation
tracks active value identities and renders a repeated value on that path as
`<cycle>`. The build uses `clang-21` version 21.1.8, `opt-21`, `llvm-ar-21`,
`llvm-objcopy-21`, and the GNU platform startup and linker. It uses
`llvm-nm-21` when a checked foreign symbol requires renaming runtime helpers.

With the private cache enabled, standalone builds reuse
`libash_rt_v1.a` for the matching compiler and target. Eligible modules also
reuse ELF objects and their version 2 Native Binding Records. The object
profile supports monomorphic exports with Unit, Bool, Int, machine scalars,
eligible pure first-class closures, and supported module-defined nominal values.
A flat tuple of two to eight Boolean or machine scalar arguments crosses the
module boundary in separate scalar slots. Defining modules provide the result
observers for nominals, including opaque types and newtypes. After a private
layout edit changes a Core premise, a caller object can be reused if the
caller lowers to identical LLVM and its binding and ELF checks pass.

Programs outside the object profile use whole-program lowering. Explicit
native providers keep their archive or shared-library binding rules.
`ash` and `--backend evaluator` require source or verified Core for execution.
Private native cache entries cannot substitute for either input.

A built executable accepts the following startup options, in either order.

```text
./program [--message-format human|short|json] [--locale NAME]
```

The default format is `human`. Human and short reports use the same English
and Bulgarian catalogue as the source CLI. JSON emits one schema-versioned
object per diagnostic and is independent of locale. The executable contains
the prepared messages.

An explicit locale overrides the first nonempty value of `LC_ALL`,
`LC_MESSAGES`, and `LANG`, in that order. Locale selection accepts POSIX
spelling and tries the requested locale, then its supported parent.
`C`, `POSIX`, missing, unsupported, or malformed names select English.
An empty explicit locale also selects English.

Unknown or repeated options, a missing option value, an invalid format, and
positional arguments are usage errors. They produce `invocation.usage` on
standard error and exit with status `2` before evaluating the program. A usage
error honors exactly one valid format supplied before the first unexpected
positional argument. Otherwise it uses human output. Locale selection proceeds
independently, and a repeated or missing locale option uses the environment.

A runtime failure exits with status `2`. The report retains the primary
reason and available resource details, the cleanup outcome, and the first
secondary teardown failure. Evaluation or observation failure publishes no
result. A failed result write can produce one `internal.output-write`
diagnostic. Result writes retry interruptions. Diagnostic writes stop at the
first failed write to standard error, including an interruption.

Nested calls and result rendering switch to compiled steps with explicit
frames at depth 512. Explicit control storage grows with checked native
allocation. Its compiled call frames save values used across steps. Proven
ordinary tail calls use a compatible native tail call or replace the current
explicit frame. Scoped callable contracts retain their checked authority during
lowering, including in programs with no native imports.

The standalone Int profile supports exact addition, multiplication, equality,
and base-256 splitting, including uses as function values. Small values travel
in one machine word. Larger results use
invocation-owned digit storage. Both paths pay the operand-magnitude
arithmetic charge. The linker takes integer support from the runtime archive
when the lowered graph uses Int.

Canonical Bytes and String operations preserve byte length, exact equality,
checked byte indexing and append, and UTF-8 validation. Copies use managed
backing owned by the invocation. The linker takes packed and integer support
from the runtime archive when the lowered program uses packed values.

Machine scalars retain their exact widths and bits. The build lowers
checked integer arithmetic, comparisons, conversions, and the sealed
`i32_handle` boundary. Floating-point literals and bit conversions preserve
the original IEEE payload.

Known rank-1 functions can share one body across value instantiations.
Type-parameter fields and tuple slots hold one machine word. Boolean and
Unit use their bits, Int uses its tagged representation, and records and
callables use addresses. A captured callable stores its call entry and
captures in one managed record. Capture-free callables, including payload
constructors, use static records. Local schemes and imported method
evidence can share the same word ABI. A known consumer can use the fields
of a freshly constructed tuple directly. Deferred polymorphic adapters
retain their captures and run prerequisite applications at instantiation.

The standalone profile also accepts checked interface-backed installations
whose handlers and continuations lower to admitted ordinary calls. Handler
selection is explicit in the generated code.

Native calls support opaque addresses, readonly Bytes and by-value machine
scalar arguments, including mixed signatures. Bytes and scalar slots require
an unscoped symbol with an empty phase contract. Scoped signatures use
address-like slots and address, flat pointer-pair or void replies.
The compiler uses the original checked declarations installed by the
program's native interpretations, keeps byte backing
live through the call, and reserves pointer-pair result backing before
invoking the provider. Link archives and shared libraries with the native
input options below. The executable entry and process ABI names retain
their platform roles. Generated helpers use names distinct from checked
provider symbols. The build uses `llvm-objcopy-21` to localize the helpers
after joining its generated objects and before linking provider objects.
Direct imports can share the fixed signatures of C runtime functions such as
`malloc` and `free` when their checked ABIs are compatible. They use normal
native linker binding, including symbol interposition.
A callable with a latent native request can be observed without a linked
provider when the program never installs an interpretation for the request.

Preparation lowers validated Core to typed blocks. The executable starts
through the platform C startup, runs generated code, and prints its result
with its type. Compound results use renderers generated for the checked
type. The executable finishes rendering before writing the result to stdout.
It links with the platform C library and the declared linker inputs. The
build retains the executable glue, any newly emitted module LLVM IR,
the module objects, the localized `ash-program.o`, the native link map,
and the native build log in `.ash-build`. For incremental native links, the
log records module cache hits and phase timings. The Cargo cache option
applies to evaluator builds.

Preparation accepts retained checked Pure Core and Effect Core. A retained
compiler quotation guard reports `runtime.foreign-binding` if execution
reaches it. A path that skips the guard runs normally.
Standalone build admission reports unsupported programs before linking.

### Native link inputs

Use `--native-static PATH` for a regular static archive and `--native-shared PATH`
for a shared library. Both build-only options may repeat before the entry path.
Mixed occurrence order and duplicates are preserved in the native linker inputs.
Paths retain operating-system bytes, including spaces and non-UTF-8 names.

```sh
ash build --output ./program --native-static ./libcounter.a \
    --native-shared ./libhelper.so entry.ash
LD_LIBRARY_PATH="$PWD${LD_LIBRARY_PATH:+:$LD_LIBRARY_PATH}" ./program
```

Rust callers configure the same ordered inputs with
`build::BuildConfiguration::native_inputs`, using
`build::NativeLinkInput::StaticArchive(PathBuf)` and
`build::NativeLinkInput::SharedLibrary(PathBuf)` before `build::prepare_program`.
Ordinary `ash entry.ash`, `driver::execute` and `driver::run_path` refuse required
source-native bindings before Ash execution; they do not compile or link a host
implicitly. The native-input options are unsupported by ordinary execution.

For an existing authored `entry.ash` and regular static archive
`libcounter.a`, a Rust caller can build the linked program with:

```rust
use ash::build::{BuildConfiguration, NativeLinkInput, build_path};
use ash::driver::RunConfiguration;
use ash::module::ModuleRoots;

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let mut build = BuildConfiguration::new("./program".into());
    build.native_inputs.push(NativeLinkInput::StaticArchive("./libcounter.a".into()));
    let source = RunConfiguration {
        entry: "entry.ash".into(),
        roots: ModuleRoots::empty(),
        cache_dir: None,
    };
    let program = build_path(source, build)?;
    println!("{}", program.executable().display());
    Ok(())
}
```

This builds the executable; run `./program` separately. The C linkage integration
fixture in `tests/program_build_native.rs` constructs both supported input kinds
and uses the separate compile, prepare and build phases.

Native preparation retains the exact encoded Core and expected-contract bytes
once. The build writes them to fixed files in its generated project and embeds
them at Rust compile time. The executable reads neither these files nor the
original Ash sources at startup. Failed linking retains the generated project
and its diagnostics without replacing an existing output executable.

Each link input names an existing whole-program native file. Preparation
canonicalizes the paths and checks the supported file kind: a regular static
archive or an ELF64 little-endian x86-64 shared library. It preserves input
order, including archive dependency order. These inputs do not supply Ash
contract facts or prove that a binary follows the authored signature and foreign
assumptions. The generated host sets up the linked bridge registrations and their
compiler-established associations before Ash execution.

Ordinary shared dependencies use the system loader. The build emits no
automatic rpath. Install dependencies in the loader's search path or set
`LD_LIBRARY_PATH` explicitly for the generated process. A missing shared
dependency can prevent the host from starting.

#### Standalone provider assignments

Use `--native-static-for LIBRARY=PATH` or `--native-shared-for LIBRARY=PATH`
to assign one provider to a defining Ash `foreign library`. Use
`SOURCE#LIBRARY` in place of `LIBRARY` when multiple required libraries share
that declaration name. `SOURCE` uses the defining file's UTF-8 canonical path,
which can be written relative to the build working directory. The Rust API
matches the retained path even after the source file has been removed. It
exposes the same assignments as
`NativeLinkInput::StaticProvider` and `NativeLinkInput::SharedProvider`.
Assignments apply to the original checked library, including operations imported
through aliases or re-exports.

ABI-compatible direct imports with the same link name share the ordinary
linker binding. Use explicit assignments to distinguish providers for that
name. One selected provider can supply an export to multiple
checked operations when their ABIs agree. This also applies when paths refer to
the same archive or open the same shared object.

A static assignment resolves each required symbol within the specified archive
during linking. Unambiguous C exports from selected archives remain available
as weak symbols for ordinary native dependencies. Checked calls use the selected
definition. The final link preserves native input order. A failure preserves an
existing output. The build retains each selected archive's adapter and partial
link map alongside the final link map.

A shared assignment records the provider's absolute pathname. The executable
opens that file and resolves its required exports before running Ash. The
provider's dependencies use the platform loader search rules. A failure to open
the file, load its dependencies, or resolve a callable owned by that file exits
with status 2 and reports `runtime.foreign-binding`. A dependency export at a
different address owner cannot supply the checked binding. Ordinary
`--native-shared` inputs still use platform startup and interposition.

### Supported foreign execution

A passive foreign library states the `"x86_64-unknown-linux-gnu"` profile and
symbols with source signatures and native link names. For example:

```ash
import @builtin.foreign as F

pub foreign library Fixture {
    profile "x86_64-unknown-linux-gnu"
    symbol Make : Unit -> F.Address {
        name "fixture_make"
        callable make
    }
    symbol Echo : F.Address -> F.Address {
        name "fixture_echo"
        callable echo
    }
    symbol EchoBytes : Bytes -> F.Address {
        name "fixture_echo_bytes"
        callable echo_bytes
    }
    symbol Release : F.Address -> Unit {
        name "fixture_release"
        callable release
    }
}
```

A client importing this module as `Raw` calls `Raw.make ()`. The ordinary
callable retains its exact native requirement and signature. Generated hosts
interpret required native symbols synchronously. Imports are passive and
compilation alone supplies no executable binding.

`@builtin.foreign` exports opaque nominal `Address` and pure `null`, `is_null`
and `equal`. Pointer equality proves neither allocation identity nor validity.
Address has no constructor, integer conversion, arithmetic, dereference or
automatic release. It carries no ownership or resource escape authority.

Whole Unit means zero C arguments. Whole Address or Bytes means one pointer.
Bytes pointers and by-value canonical machine scalar arguments or results
require an unscoped symbol with an empty phase contract. A flat tuple supplies
its arguments in source order. Address results preserve pointers including
null. Unit results use actual C void. A flat
`(Address, Address)` result uses the supported two-pointer ABI. Its actual
managed fields and heap slot are prepared before C; after a successful call,
publication is infallible. Exact symbol bindings, ABI and explicit Scope checks
still apply. Bytes is argument-only. Mathematical `Int` slots, String inputs,
Unit tuple slots, nested tuples, out-pointers, callbacks, variadics and general
structs by value are unsupported.

Bytes supplies a readonly pointer whose backing is held through the synchronous
call. No length, terminator or encoding is implicit. Empty Bytes promises no
readable byte. Native code must not mutate or free managed backing. If it retains
or returns that pointer, the binding module must keep the original Bytes alive
for every subsequent use; returning Address does not infer that relation.
There is no Address-to-Bytes/String or arbitrary memory-access API.

The signature and link name assume the C ABI and behavior; the compiler does
not verify them. Binding authors express null/length checks, ordinary errors
and explicit release calls in Ash. A returned Address alone is no allocation witness.
Internal work/storage failures remain terminal. Failure after a completed native
call neither retries it nor undoes external effects. Ordinary capture, lexical
authority, compiler validation and work/depth rules remain in force.

### Execution support

The interpreter, generated evaluator hosts and standalone executables support
ordinary managed values, explicit typed continuation protocols and the admitted
native signatures. The interpreter needs admitted callbacks for native calls.
Builds resolve native inputs through their selected backend. Checked Effect
images retain supported generic metadata and method evidence. Legacy cell,
Store, worker, implicit handler and automatic cleanup facilities are retired.

### Generated-host linkage checks

`tests/program_build_native.rs` exercises the same pointer/Bytes/void fixture
with static and shared native inputs, source-independent embedded Core startup,
repeated execution and loader/linker refusals. It observes real allocation,
null return, pointer identity, readonly Bytes and explicit Ash release calls.
These checks establish observed behavior rather
than native validity or lifetime guarantees.

The required SQLite canary links the runtime library directly and calls
`sqlite3_libversion(void)` and `sqlite3_sourceid(void)` as Address-returning
functions. It checks non-null and repeated pointer equality without a C wrapper,
header dependency, numeric shim or text dereference. This is not full SQLite
coverage: interpreting the returned text needs an unsupported memory-read or
Address conversion. Both `sqlite3_open` and `sqlite3_prepare_v2` require
out-pointers, which remain outside the supported signature forms.

Use the normal workspace verification gate for connected source, Core, images,
bridges and examples. Native-origin artifacts use the existing validation and
build machinery; no FFI receipt, protected-launch or security admission protocol
is required. Link success does not establish that the native binary obeys its
declared signature or behavior.

## Diagnostic formats and locales

Diagnostics use human-readable explanations by default. Explicit options select
the format and locale:

```text
ash --message-format human --locale bg entry.ash
ash --message-format json entry.ash
```

`human` gives localized explanations and source context; `short` gives compact
localized text. `json` writes one locale-independent JSON object per diagnostic,
with `schema_version: 1`, the original reason, responsibility, named facts and
causal labels. Runtime records retain resource details, the first teardown
failure and cleanup status. Output remains on standard error; selecting a format
does not change success output or exit status.

Contextual unknown-type and unknown-constructor diagnostics retain the actual
name and lookup scope. When available, their labels also identify the syntax
invocation and definition. For a presentable missing-profile or unsupported-member
foreign-library failure, the JSON `contract_cause` fact records the existing
cause; a duplicate profile follows the unsupported-member path. These facts
describe the original failure and do not change admission.

Diagnostic options must precede the entry path and may each occur only once.
An explicit locale overrides the first nonempty `LC_ALL`, `LC_MESSAGES` or
`LANG`. English and Bulgarian are supported. POSIX locale spelling and parent
fallback are accepted; unsupported, malformed, `C`, `POSIX` and absent locales
select English. Supplying only `--locale` selects human output.

If a failure lacks facts or source context required for presentation, an
exceptional JSON fallback retains its original reason and diagnostic details
under `developer_details`, with a marked `presentation_error`. An unavailable
catalogue also falls back to JSON, preserving available structured facts.
Neither path recursively reports a diagnostic-write failure. Automation should
select `--message-format json` and inspect reasons, facts and causal labels,
not human wording.

The entry file's containing directory is the implicit root for its relative
imports. A relative import maps dotted segments to child directories and adds
the `.ash` extension: `import helpers.math as Math` selects
`./helpers/math.ash` relative to the importer.

Each repeatable `--root name=path` option configures a lowercase Ash identifier
as a named root. For example, `import @std.collections.list as List` selects
`collections/list.ash` beneath the path configured as `std`. Root names must be
distinct. The executable canonicalizes configured roots and loaded sources,
rejects targets outside their owning roots, and loads each canonical source
once.

`builtin` cannot be configured as a root. `--root builtin=path` reports
`invocation.reserved-root`. Its fixed public modules are `bytes`, `string`,
`integer`, `machine`, `foreign`, and `compiler.syntax`. Other paths report
`module.unknown-builtin`.
Aliases, targeted imports and re-exports preserve defining identity.

`ash` is reserved for the shipped `@ash.prelude`. By default the tool selects
its operator syntax and `Int` evidence in each source module. The directive
`no prelude` before the imports turns off those selections for that module.
For example, this program selects only standard addition:

```ash
no prelude
import @ash.prelude (syntax addition, impl Add)

main : Unit -> Int
main () = 20 + 22
```

Using an operator with no selected syntax reports
`parse.missing-operator-syntax`. Conflicting operator selections report
`resolve.import-conflict` even when the operator is unused.

Source `region` and allocation-selection `using` are no longer admitted.
`@builtin.regions`, including targeted and facade import routes, reports
`module.unknown-builtin`. Ordinary construction uses managed backing and adds
no `DefaultAlloc` row or source-selectable lifetime. Declaration-macro
`=> using transformer` remains an ordinary macro form.
Actual field/capture support and explicit foreign Scope obligations remain.

## Imported expression syntax

A module may export a public expression matcher as a template or a checked
Ash transformer. An importing module activates it with a targeted `syntax`
item; a complete import alone does not. The following files are the
parenthesized application and precedence case checked by
`imported_if_preserves_boundaries_nesting_and_line_endings`:

```ash
pub syntax if $condition:expr then $yes:expr else $no:expr => {
    match $condition {
        true => $yes
        false => $no
    }
}
```

Save that file as `acceptance_if_forms.ash` beside this entry module:

```ash
import acceptance_if_forms (syntax if)
apply : Int -> Int
apply value = value
main : Unit -> Int
main () = apply (if true then 40 else 0 + 1) + 2
```

Running `ash entry.ash` prints `42 : Int`. The final capture includes `0 + 1`;
the enclosing parentheses make the invocation an argument to `apply`.
Malformed captures and missing matcher literals report syntax failures rather
than falling back to ordinary application. An unused template is checked for
syntax, while its free names resolve in the defining context when expanded.
An unbound template splice reports `parse.unknown-template-capture` with the
capture spelling and source location in human and JSON diagnostics.

Computed transformers use the canonical `@builtin.compiler.syntax` interface.
Its data, operations, input ownership, and execution boundary are specified in
[syntax expansion](../../spec/syntax-expansion.md#canonical-syntax-interface).
Compiler diagnostics retain their ordinary reasons and facts with relevant
syntax invocation, definition, and causal labels; `--message-format json`
exposes these relationships for tools. Authored rejection text remains the
transformer's message. Expansion happens during compilation and the generated
executable does not run syntax services.

## Imported declaration syntax

A declaration form can capture caller syntax and emit ordinary module
declarations. For example, save this as `forms.ash`:

```ash
pub syntax declaration: (ones) $( $name:ident ),+ => {
    $(
        pub $name : Unit -> Int
        $name () = 1
    )+
}
```

Then run this entry module:

```ash
import forms (syntax ones)
ones first, second
main : Unit -> Int
main () = 40 + first(()) + second(())
```

It returns `42 : Int`. A matcher can also capture an expression, type, pattern,
or one complete braced declaration. Repetitions may be nested. The compiler
reports an ambiguous matcher, missing template driver, unequal driver lengths,
empty one-or-more matcher, or trailing separator at the relevant source; JSON
diagnostics retain the invocation and definition relationships where applicable.
An introduced signature can use a nominal visible to its defining module
without importing the nominal into the caller.
An imported declaration syntax template or one of its repetitions can bind
state-threaded generators with a `with` clause. A step receives its state and
returns the next state and an expression fragment; repeated reads in one
iteration reuse the fragment. The step needs no compiler input parameter;
helpers receive their values as ordinary arguments. The
[declaration syntax specification](../../spec/syntax-expansion.md#imported-declaration-syntax)
describes generator scope, checking, and the caller-quotation boundary.

A procedural declaration transformer can inspect nested repeated captures and
use `declaration_syntax` and `parse_declaration` to traverse or parse a complete
declaration. Parsing syntax does not expand macros, resolve names, or type-check
it. A transformer can handle `ParseRejected` or return its `ParseFailure` as a
`SyntaxDiagnostic`; the latter preserves the parser reason and relevant source
labels. An invalid or exhausted invocation does not publish partial output.

## Imported derives

The compiler also accepts imported derives on top-level types and newtypes.
For example, the fixed [derive fixture](../design/macros/fixtures/derives/README.md)
imports `marker` and `tagged` and applies both to the original subject:

```ash
type Color = Red
    | Blue
    deriving (marker, tagged)
```

A derive definition uses `pub syntax derive: (name)` and can bind the subject
name with an optional `$target:ident`. A checked transformer receives the
complete Declaration at capture 0 and that optional Identifier at capture 1.
Derives run in list order; their declarations are checked by the ordinary
compiler. The [derive specification](../../spec/syntax-expansion.md#derive-syntax)
describes capture behavior and ordering.
An introduced implementation method head uses its authenticated syntax
context; the [name rules](../../spec/syntax-expansion.md#names-and-hygiene)
describe how an unbound head selects an interface member.
Generator clauses and matcher-capture reads in escaped derive code remain
under development.

## Quotation in declaration expansion

During checked declaration expansion, an ordinary helper can construct an
expression fragment with `syntax { ... }`. A `$name` inside the quote inserts
the fragment stored in that ordinary variable. An imported declaration
syntax template can run a single inline expression or a multiline block in
`${ ... }`. The inline form does not change ordinary block syntax. Escaped
code can read in-scope captures and generator values and pass them to ordinary
helpers. Its result can be an expression, identifier with origin,
type, pattern, or declaration fragment, and is admitted in its actual output
position. The code is checked as ordinary Ash; integers and other primitive
values are not implicitly converted to syntax.

A reached quotation needs the compile-time syntax host. Running it in an
ordinary program without that host fails. A procedural expression transformer
can return the token and group view of a quoted capture for reparsing. The
supported protected quote round trip preserves its syntax boundary. A
caller-owned quoted seed can retain ordinary caller references when its output
is resolved in the completed caller. A checked imported transformer can call an
ordinary helper that constructs a quote, including a helper retained in a parsed
and emitted declaration. Some nested syntax invocation and quotation paths
remain under development. See
[quotation and template escapes](../../spec/syntax-expansion.md#quotation-and-template-escapes)
for the current boundary.

## Complete module-tree example

Given this tree:

```text
example/
|-- app/
|   `-- main.ash
`-- standard/
    `-- answer.ash
```

`app/main.ash` imports `answer.ash` through the named root:

```ash
import @std.answer as Answer

main : Unit -> Int
main () = Answer.value(())
```

`standard/answer.ash` exports the referenced function:

```ash
pub value : Unit -> Int
value () = 42
```

Run the program from `example`:

```text
ash --root std=standard app/main.ash
```

The exact standard output is:

```text
42 : Int
```

## Successful output

Success writes one line to standard output and exits with status `0`:

```text
value : Type
```

Integers, Booleans, and unit use their Ash spellings. Function values render as
`<function>` because function identity and captured bindings are not observable
Ash values. Function types use right-associated arrows and parenthesize a
function-valued domain. Tuples and ordinary nominal data render structurally.
A module `newtype` renders its representation value because its wrapper erases,
while the separately reported result type retains the nominal declaration
spelling. Rendering uses `<cycle>` only when a heap location repeats on the
active structural path.

The executable test `tool_module_newtype_observation_has_exact_cli_output`
runs this complete module:

```ash
newtype UserId = UserId(Int)

increment : UserId -> UserId
increment (UserId value) = UserId(value + 1)

main : Unit -> UserId
main () = increment(UserId(41))
```

Its exact standard output is:

```text
42 : UserId
```

The integer is the representation value; `UserId` is the statically retained
source result type. The executable performs no conversion-time registry lookup
and allocates no wrapper cell. This statement does not expose heap inspection
or promise a general ABI representation.

The executable test `tool_success_example_has_exact_cli_observation` runs this
module:

```ash
increment : Int -> Int
increment value = value + 1

fn double(value : Int) -> Int {
    value * 2
}

main : Unit -> Int
main () = double (increment 20)
```

Its exact standard output is `42 : Int` followed by a newline.

Global functions have module-wide recursive scope. The executable test
`tool_recursive_example_has_exact_cli_observation` runs this mutually recursive
module, in which the earlier equational definition refers forward to the later
inline operational definition:

```ash
first : Unit -> Int
first ignored = second ()

fn second(ignored : Unit) -> Int {
    let saved : Unit -> Int = fn(value) {
        first value
    }
    42
}

main : Unit -> Int
main () = first ()
```

Its exact standard output is also `42 : Int` followed by a newline.

Parameterized nominal result types retain their spelling and render structural
arguments. The executable test `tool_rank_one_example_has_exact_cli_observation`
runs:

```ash
type Option<A> =
    None
    | Some(A)

id : A -> A
id value = value

main : Unit -> (Option<Int>, Bool)
main () = {
    let local = fn(value) {
        value
    }
    (id(Some(42)), local(false))
}
```

Its exact standard output is:

```text
(Some(42), false) : (Option<Int>, Bool)
```

The global signature quantifies `A` implicitly. Each use of `id` and `Some`
instantiates its outer scheme. The unannotated local anonymous function is the
only local initializer form that generalizes. Pure execution erases these type
operations. Effect execution retains lexical instantiation so a generic
operation request matches the corresponding concrete handler; no type becomes
a source-inspectable runtime value.

Declaration parameters may state monomorphic kinds. `Type -> Type` admits a
unary type constructor such as bare `Option`; omitted kind annotations remain
fixed at `Type`, and the current language does not infer function kinds from
use. This is a phase-dependent language constraint rather than a permanent
restriction on future declaration-local inference.

Explicit type parameters emitted by a declaration template retain their syntax
contexts when references in the declaration are resolved. The
`declaration_type_capture` tests exercise the public driver with generated and
handwritten globals, nominal types, interfaces, implementations and effects,
and check that an unrelated caller type is not captured.

The executable test `tool_higher_kinded_example_has_exact_cli_observation`
runs a higher-kinded interface, implementation, constrained global, and
operational global through the same command-line path:

```ash
type Option<A> =
    None
    | Some(A)

interface Transform<F : Type -> Type> {
    transform : (Int -> Int, F<Int>) -> F<Int>
}

impl Transform<Option> {
    transform (function, None) = None
    transform (function, Some(value)) = Some(function(value))
}

increment : Int -> Int
increment value = value + 1

apply_transform<F : Type -> Type> : (Int -> Int, F<Int>) -> F<Int> where Transform<F>
apply_transform pair = transform pair

fn relay<F : Type -> Type, A>(value : F<A>) -> F<A> {
    value
}

main : Unit -> (Option<Int>, Bool, Unit)
main () = (relay(apply_transform((increment, Some(41)))), true, ())
```

Its exact standard output is:

```text
(Some(42), true, ()) : (Option<Int>, Bool, Unit)
```

Selected interface evidence flows as ordinary function values and applications.
It adds no interface-specific runtime state. Pure execution erases scheme
instantiation; Effect execution retains ordinary lexical type/row instantiation
for exact operation matching. Neither adds a source-inspectable type value, CLI
configuration, runtime lookup, or output field.

### Method-local type parameters

An interface method may declare one complete ordered type-parameter list after
its name. The parameters scope only over that method signature. An omitted kind
is `Type`; the executable does not infer method-binder kinds or missing method
binders.

This `api.ash` module exports a higher-kinded method scheme and a constrained
global that uses it at two unrelated instantiations:

```ash
pub interface Functor<F : Type -> Type> {
    map<A, B> : (A -> B, F<A>) -> F<B>
}

to_bool : Int -> Bool
to_bool value = value == 42

to_int : Bool -> Int
to_int true = 42
to_int false = 0

pub map_pair<F : Type -> Type> : (F<Int>, F<Bool>) -> (F<Bool>, F<Int>) where Functor<F>
map_pair (numbers, flags) = (map((to_bool, numbers)), map((to_int, flags)))
```

Its sibling `carrier.ash` exports a generic implementation:

```ash
pub import api (Functor, map)

pub type Box<A> = Box(A)

pub impl Functor<Box> {
    map (function, Box(value)) = Box(function(value))
}
```

The `entry.ash` module imports the constrained global and explicitly selects
that implementation:

```ash
import api (map_pair)
import carrier (Box, impl Functor)

main : Unit -> (Box<Bool>, Box<Int>)
main () = map_pair((Box(42), Box(true)))
```

From the directory containing those files, run:

```text
ash entry.ash
```

The exact output is:

```text
(Box(true), Box(42)) : (Box<Bool>, Box<Int>)
```

Method parameters add no command-line option, runtime configuration, registry,
dispatch, or output field. Their schemes and authentication records are
compiler facts. Pure execution erases generated type operations; Effect
execution retains lexical instantiation without a runtime interface registry.

An absent method parameter list keeps the predecessor meaning: it binds no
method-local parameter. This complete module is rejected with
`interface.method-parameter`:

```ash
interface Project<I> {
project : (I, A) -> A
}

impl Project<Int> {
project (owner, value) = value
}

main : Unit -> Int
main () = project((0, 42))
```

Adding the complete explicit list migrates the declaration:

```ash
interface Project<I> {
project<A> : (I, A) -> A
}

impl Project<Int> {
project (owner, value) = value
}

main : Unit -> Int
main () = project((0, 42))
```

The migrated module prints `42 : Int`. The executable has no compatibility
mode and introduces no implicit method binder.

Interfaces, implementations, and global requirements do not add invocation
options or runtime configuration. The compiler selects method evidence during
checking, validates it before Core construction, and lowers it to ordinary Core
functions and applications. Successful programs therefore retain the same
output contract; the executable performs no runtime implementation
registration, lookup, or dispatch.

The executable test `tool_function_result_uses_opaque_rendering` runs a module
whose `main` result is a function:

```ash
identity : Int -> Int
identity value = value

main : Unit -> (Int -> Int)
main () = identity
```

Its exact standard output is:

```text
<function> : Int -> Int
```

The executable test `tool_cyclic_data_uses_structural_rendering` runs:

```ash
type Stream =
    Next(Int, Stream)

main : Unit -> Stream
main () = {
    let rec ones : Stream = Next(1, ones)
    ones
}
```

Its exact standard output is:

```text
Next(1, <cycle>) : Stream
```

## Failures

The reason codes below identify failures independently of their presentation.
All formats use the same failure classifications.

A source rejection writes structured diagnostics to standard error, writes no
success value to standard output, and exits with status `1`. Human output starts
with an explanation and includes causal source labels and the stable reason
code. JSON exposes these fields separately.

Source-caused loading failures include `module.unknown-root`,
`module.not-found`, `module.path-escape`, `module.unknown-builtin`, and
`module.import-cycle`. The primary
label identifies the import that caused the failure. Syntax, resolution,
access, interface, implementation, constraint, type, pattern, coverage, and
entry-contract rejections also use status `1`. Interface-related source reasons
include `interface.*`, `impl.*`, and `constraint.*`; the stable reason
identifies the judgment that first established the rejection. Related labels
may identify the interface, implementation, method, implementation method, and
name import occurrences that caused it. When an explicitly selected
implementation crosses a facade, related labels identify each import or public
re-export hop in the authorization route. The route labels remain attached to
the same structured diagnostic at the programmatic and executable boundaries.

A targeted name import alone does not select implementation evidence, so a
method use that needs that evidence can report `constraint.unsatisfied`. A
missing or private interface named by `impl Interface` reports
`resolve.unavailable-export`; selecting a public declaration from another
namespace reports `resolve.interface-kind`. These source failures identify the
selector that established the rejection. An unavailable private or unselected
implementation is reported without exposing that declaration's metadata.

Entry failures are ordered as `entry.missing-main`, `entry.main-polymorphic`,
`entry.main-domain`, `entry.main-effects`, `entry.main-open-result`, and
`entry.main-constrained`. Ordinary construction adds no allocation requirement;
exact native interpretation discharges required admitted symbols.
Any residual ordinary effect requirement or open entry row is a source rejection.
Separately supplied native callback entries are checked against original symbols
before Ash execution; generated hosts set up their compiler-established bridge
associations. A selected native invocation requires its exact entry; a missing
entry is a terminal runtime failure after operand evaluation and boundary
selection. Ordinary execution refuses entries requiring native interpretation
rather than building or linking implicitly. Execution has no source-level
unhandled-operation outcome.

Effect declaration and resolution failures use `effect.operation-shape`,
`effect.unknown`, `effect.kind`, `effect.duplicate`, and
`effect.resume-outside-clause`. Effect-row and handler checking failures use
`effect.row-union-ambiguous`, `effect.row-exclusion`, `effect.handler-missing-input`,
`effect.handler-coverage`, `effect.handler-refutable-pattern`,
`effect.resume-not-consumed`, `effect.resume-already-consumed`, and
`effect.resume-capture`.

`effect.row-exclusion` means that a row substitution would insert an effect
instance forbidden by the tail's existing exclusions. For example, a signature
containing `{Bonus | R}` excludes `Bonus` from every occurrence of `R`, including
a callback's row. Human output explains the exclusion; JSON identifies the
offending requirement as `excluded_effect_requirement` and, when available,
the expected type as `expected_type`. Exclusion uses exact instances, including
their type arguments.

Kind failures use `kind.not-applicable` when an applied type does not have a
function kind, `kind.argument` when a type or interface argument has the wrong
kind, and `kind.expected-type` when a value-type position receives a residual
function kind. The structured diagnostic retains expected and found kinds and
labels the causal type occurrence and the declaration that fixed its kind when
one exists.

The executable test `tool_source_rejection_uses_status_one_and_stderr` checks
that this module reports `type.argument` on standard error:

```ash
main : Unit -> Int
main () = true + 1
```

The executable test
`cli_renders_the_structured_interface_diagnostic_without_reclassifying_it`
checks that an unsatisfied method occurrence exits with status `1`, begins
standard error with `constraint.unsatisfied`, and renders the same structured
diagnostic returned by the programmatic driver:

```ash
interface Render<A> {
render : A -> Int
}

main : Unit -> Int
main () = render true
```

Invocation, input, compiler-internal, resource, validation, and runtime-internal
failures exit with status `2`. Malformed root options and missing or extra entry
paths print this exact usage line:

```text
usage: ash [--root name=path]... <entry-file>
```

Duplicate, invalid, or unavailable named roots instead report an
`invocation.*` reason. An entry file that cannot be read, an invalid UTF-8
source, and comparable non-source input failures report an `input.*` reason.
An imported file can retain its causal import label even when the input failure
uses status `2`.

Exhausting the graph-wide interface-and-constraint work budget reports
`internal.resource.constraint-work` with status `2`. Invalid retained evidence
reports an `evidence.validation.*` internal failure. Both are compiler
failures, not runtime selection failures.

Detectable runtime resource failures terminate with status `2`, without source
continuation, source cleanup, retry or rollback. Their bounded diagnostic keeps
the original reason code and identifies the resource cause, phase and resource,
with requested and available amounts when known. Causes distinguish
`runtime.capacity-exhausted`, `runtime.allocator-refused`,
`runtime.work-budget-exhausted` and `runtime.storage-reservation-failed`. The
last means the storage API did not distinguish allocator refusal from a
representation bound; it does not identify a RAM-quota violation.
If host teardown also fails, the report retains the original failure, the first
teardown failure and the observed cleanup status. Localized runtime messages are
prepared before execution; reporting does not allocate or invoke the catalogue,
and does not retry a failed write. External termination, including termination
inside an infallible host allocation API, cannot guarantee an in-process report.

An output write or flush failure also exits with status `2` and attempts to
report `internal.output-write` on standard error. Standard-output bytes accepted
before the failure may contain part or all of the success line; the executable
cannot withdraw them. If writing the fallback diagnostic also fails, status `2`
remains the only guaranteed observation.

Exact diagnostic colors, gutters, and prose are presentation details. Stable
reason codes and causal source labels remain structured before rendering.

## Maintaining diagnostic messages

Reuse the phase's reason, facts and spans. Declare a message and its typed
arguments in `src/message.rs`; for example, the existing term lookup message is:

```rust
resolve_unknown_term => "resolve-unknown-term" { name: &'a str = "missing" },
```

The example value supplies the generated catalogue test. Add the same key and
arguments to both `locales/en-US.ftl` and `locales/bg.ftl`:

```text
resolve-unknown-term = No term named `{ $name }` is in scope.
```

The phase selects `Message::resolve_unknown_term(name)` from its retained facts;
the presentation adapter supplies semantic JSON facts and label relationships.
Renderers do not need a new message-specific branch. To change wording or a
translation, edit the appropriate catalogue entry, retaining its key and named
arguments. Update exact-wording assertions where applicable; do not change JSON
reasons or facts just because the prose changed.

Run the catalogue tests and the affected phase's human/JSON tests together.
Runtime messages additionally require pre-execution preparation and tests of the
separate allocation-independent reporter; do not format them after failure.
