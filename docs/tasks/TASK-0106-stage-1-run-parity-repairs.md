# TASK-0106: Repair Stage-1 run parity in the implemented profile

- ID: `TASK-0106`
- Status: completed
- Related: [AD-0006](../decisions/AD-0006-front-end-semantic-boundaries.md),
  [AD-0007](../decisions/AD-0007-typed-core-dialects.md),
  [AD-0024](../decisions/AD-0024-stage-1-workspace-layout-and-scaffolding.md),
  [TASK-0101](TASK-0101-stage-1-evaluator-and-run-cli.md),
  [TASK-0102](TASK-0102-stage-1-machine-scalars-indices-and-methods.md),
  [TASK-0103](TASK-0103-stage-1-polymorphic-evidence-and-higher-kinded-types.md),
  [TASK-0104](TASK-0104-stage-1-interface-backed-effects-and-handlers.md),
  [Differential testing](../tools/differential-testing.md)

> This task organizes work. It does not define Ash semantics.

## Dependencies

The diagnosis uses local `main` at `3ad6f09cbedf` and the Stage-0 `0.1.3`
oracle built from that revision. Use the existing Stage-1 workspace and strict
Stage-0 host toolchain described in the [Stage-1 guide](../project/stage-1-guide.md).
The delivery implementer owns the integrated `ash1 run` path and its
regressions. The independent reviewer checks the typed handoffs, the exact
source rejections, and a rebuild and replay on the retained tree.

The existing feature gaps include procedural syntax, guarded recursive data
(the evaluator's recursive binding path supports closures), other machine
widths and float execution, FFI, laws and full contracts, and general usage
and index admission. Stage-0 graph-budget and native-cache test failures are
separate baseline observations.

## Work

Start each slice by reproducing its focused failure through the native
launcher. Retain the source inputs as regressions using the existing Stage-1
fixture and native test paths. For inputs embedded in Rust tests, replay the
Ash source string from the named test.

### 1. Check the source entry before building the executable entry

[Entry typing](../../spec/static-semantics.md#globals-and-modules) requires a
local monomorphic `main` with a `Unit` domain, an admitted closed effect row,
a closed result, and no interface requirements. The order of these checks
controls which diagnostic the entry reports.

`elaborate_decls` in [module_check.ash](../../stage1/src/types/module_check.ash)
moves source requirements into leading evidence lambdas and publishes a
lowered `CoreGlobal` with an empty requirement list. The original source
domain of a constrained `main` is consequently unavailable in the lowered
scheme. [loader.ash](../../stage1/src/module/loader.ash) links and validates
the fragments without checking an entry scheme. Then `eval_entry_main` and
`make_main_call` in [machine.ash](../../stage1/src/eval/machine.ash) discard
the scheme's binders and requirements and return a bare reference when its
lowered type is anything other than a `Unit` arrow. The CLI reports that
reference as a successful function observation.

Carry the entry module's checked local source scheme, binder and signature
name span into entry admission before independent Core validation. Keep
source scheme information at the checked module boundary, including for a
private `main`. Use the admitted binder to generate a `Unit` application
with the checked closed result type and pass that entry through independent
validation before evaluation. Keep expression-level evaluator tests on an
expression-level path if their input is deliberately a raw Core value.

Replay [both entry rejections](../../tests/compiler_work_reporting.rs#L92)
with exact `entry.main-domain` and `entry.main-constrained` reasons,
`source` responsibility, and the `main` name span. Also check a generic
`main<A> : Unit -> Phantom<A>` and the existing missing-entry case.
Use a private `main : Unit -> Int` that returns 42 and an imported library
that defines a non-entry `main` as controls. An imported `main` alone
must produce `entry.missing-main`. Include a mixed-invalid signature to
exercise the prescribed diagnostic precedence.

### 2. Use typed coverage at each pattern admission site

[Coverage and block typing](../../spec/static-semantics.md#patterns-matches-and-coverage)
require each match arm and equation clause to add coverage. A local `let`
needs a pattern that covers its entire binding type.
The [equation syntax](../../spec/syntax.md#global-function-presentations)
requires a positive, consistent pattern count and preserves curried arrows.

In [elaborate.ash](../../stage1/src/types/elaborate.ash),
`synth_block_item`, `cps_block_let` and `cps_effectful_let` call
`check_pattern` and immediately extend the environment without checking
singleton coverage. `elaborate_eq_arms` splits out only the first pattern
and delegates the rest to `elaborate_clause_pats`. Each arm can consume a
different number of arrows, and coverage sees only the first column. In
[pattern.ash](../../stage1/src/types/pattern.ash), `check_redundancy` only
tracks an earlier syntactic catch-all, independently of the typed
`matrix_covers` procedure. Two exhaustive Boolean rows followed by a
duplicate Boolean row therefore pass.

Reuse typed row specialization for usefulness against previous rows and
singleton binding coverage. Preserve constructor families and provenance.
Check the full equation shape before lowering. Use the typed vector of
domains and patterns for clause coverage, within the existing curried
interface and evaluation order. Use the same coverage rule at ordinary and
CPS source sites. A bounded analysis must distinguish exhaustion of analysis
work from success.

Replay the [refutable local](../../tests/data_and_adts.rs#L400), the
[mixed-arity group](../../tests/data_and_adts.rs#L429), and the
[third Boolean row](../../tests/diagnostics.rs#L2644). On the baseline,
Stage-1 returns 1, 42, and 1 respectively. Require `pattern.refutable-binding`
on the local binding, `equation.arity` on the group, and
`coverage.redundant-case` on the third arm, with exact source diagnostic
responsibility and primary spans. Add controls for a tuple binding, a
single-constructor binding, a complete two-arm Boolean match, and the
existing same-arity curried case. Exercise a group which partitions coverage
on its second pattern. With `choose : Bool -> Bool -> Int`,
`choose _ true = 42` and `choose _ false = 41`, `choose false true`
returns 42 in Stage-0 and reports `type.redundant-pattern` in Stage-1.
Also check a local binding on the CPS path and rerun the nested-pattern
and non-exhaustive cases with the shared rule.

### 3. Preserve the schemes of polymorphic prerequisite methods

[Constraint selection](../../spec/static-semantics.md#constraint-satisfaction-and-checked-evidence)
gives an exact current selection the current implementation's abstract
prerequisites. [Interface-evidence lowering](../../spec/elaboration.md#interface-evidence-lowering)
requires a complete method scheme in each polymorphic evidence position.
Concrete and exact-current adapters retain distinct substitutions at their
individual occurrences and pass prerequisites in declared order.

In [solve.ash](../../stage1/src/types/solve.ash), `solve_one_term` can reuse
a given but otherwise uses the general implementation branch.
`EvImpl` carries a chosen identity and prerequisite terms without a
rigid current-implementation selection or an explicit head substitution.
In [module_check.ash](../../stage1/src/types/module_check.ash),
`alloc_ev_params_for_methods` and `lower_ev_constraint_methods` use the
method body monotype and discard the method binder list.
`lower_ev_term_method` builds a hidden method reference type from its
prerequisite arguments and requested occurrence type.
`elaborate_impl_methods` quantifies the implementation head variables
and the method variables together. The same canonical method variable is
free in the prerequisite domain and bound by that outer scheme. For the
concrete `Score` call, the use of `Bool` pins the method argument while
the forwarded prerequisite must still accept any `X`.
`check_scheme_instance` in [validate.ash](../../stage1/src/core/validate.ash)
then rejects the reconstructed reference as `core.type-mismatch`.
`validate_lambda` also treats every variable in a parameter named `$ev` as
quantified, including free enclosing head variables.

Retain the checked method-specific binders and occurrence instantiations and
the selected head arguments through zonking. Preserve the exact-current
case and its ordered references to active abstract prerequisites. Give
generated evidence slots their own authenticated nested schemes and lower
polymorphic exact-current and concrete adapters against those schemes.
Forward an existing matching abstract method directly. Derive and check
evidence-position types independently from retained identities and schemes,
including scope, binder order and kinds and capture-free adapter renaming.
Keep ordinary monotype comparison exact. The evaluator can erase the type
operations for this profile once the Core consumer has checked them.

Replay the Ash programs in
[`exact_current_polymorphic_adapter_reuses_abstract_prerequisites`](../../tests/core_validation.rs#L614)
and [`nested_same_implementation_selections_keep_distinct_polymorphic_adapters`](../../tests/core_validation.rs#L678).
Require `42 : Int` and `82 : Int` through the real launcher. The baseline
fails at the `score` use in `main` in both cases. Changing
`score<X> : (A, X) -> Int` to `score : (A, Bool) -> Int` already yields 82
on both stages. A version with only `score((value, ignored))` in the
`Some(value)` arm still fails Core validation, so the repair must cover a
polymorphic prerequisite even without the recursive source call. Retain
[`polymorphic_evidence_forwards_directly_between_matching_domains`](../../tests/core_validation.rs#L554)
and check the lowered Core for one direct
abstract forward at the exact current use and distinct adapters for the
nested substitutions. Check that independent validation rejects a wrong
prerequisite binder, a changed free head argument, and a wrong method
binder kind.

### 4. Determine call keys before selecting handler slots

[Fixed callables](../../spec/static-semantics.md#fixed-effectful-callable-signatures)
use the call's instantiated slot keys. The owning constraint closure can
determine a key for either an exact or predicate selector. The
[determination rule](../../spec/static-semantics.md#constraint-satisfaction-and-checked-evidence)
uses one snapshot of eligible obligations following ordinary unification.

`cps_fixed_call_arg` in [elaborate.ash](../../stage1/src/types/elaborate.ash)
checks `convert (1)` against the fresh `ask<E>` domain. This enqueues
`Convert<Int, E>` with `E` still unsolved. `emit_fixed_call` calls
`match_fixed_slots` immediately. `allocate_group` in
[effect_handlers.ash](../../stage1/src/types/effect_handlers.ash) prepends
each key. `lookup_active_slot` commits the first successful trial against
that reversed list, setting `E = Int` for `(Pass<Bool>, Pass<Int>)`.
`check_handler_uses` then sees no use of `Pass<Bool>`. The later
`solve_constraints_with_evidence` call sees `Convert<Int, Int>` and
rejects it. Predicate discovery also runs ahead of determination.
`probe_polymorphic_keys` and `probe_expr_type` return only the immediate
unification result. `resolve_interface_decl` in
[resolve.ash](../../stage1/src/resolve/resolve.ash) already discards the
surface determinant information, and `solve_from_impls` matches the
whole goal without a determinant improvement phase.

Carry resolved determinant positions and the owning evidence context to
closure, including through checked summaries when an interface is
imported. Let the ordinary argument and result typing and the specified
determinant improvement produce complete keys before matching slots.
Retain pending fixed-call and selector uses when their keys depend on this
closure, with their original binder scope and source spans. Then select
against the installed exact keys, record the responsible slot binders,
and discharge the exact-use and predicate coverage checks before publishing
ordinary CPS Core. Agree on the pending-to-closed boundary at the first
executable slice. Preserve slot order, nearest installed handler,
predicate forwarding and argument evaluation order. A candidate key
cannot constrain an unresolved determinant or serve as evidence of its
own use.

Replay [`determined_shared_scope.ash`](../../tests/fixtures/interface-effects/determined_shared_scope.ash)
and assert `(41, 41) : (Int, Int)` for the original, reversed selector
list, a literal `ask true` and a typed `Bool` local. The last three
already match. An unannotated `let converted = convert (1)` followed by
`ask converted` still fails on the baseline. Also keep the passing
`matching (IPass.pass : Bool, IPass.pass : Int)` variant, giving the
runner two handler slots and supplying `Handler(41)` to both. Add a
predicate whose key requires improvement without a payload qualifier,
a case with no usable determinant source, and another with a conflicting
dependent. Keep absent exact selection and effectful-argument tests in
[`test_effects.py`](../../stage1/scripts/test_effects.py).

### 5. Preserve trace arguments and render canonical observations

[Algebraic index typing](../../spec/static-semantics.md#algebraic-indices)
preserves event identities, order, and multiplicity. The checked closed
result type accompanies its evaluated value at
[observation](../../spec/dynamic-semantics.md#observation). The
[`run` comparator](../tools/differential-testing.md#normalization-rules)
compares the rendered text exactly.

The token-complete CST already contains trace event paths. In
[project_type.ash](../../stage1/src/surface/project_type.ash),
`project_type_2` reads a string token from `TraceLiteral`, which has
event path children and no string token. The result is an empty
`TypeTrace` through `RTypeTrace` and `TyTrace`. Also,
`project_type_atomics` turns consecutive atoms of an index expression
into `TypeTuple`, losing `++`. The output `P<>` reflects information
lost before checking. The two event identities `[R]` and `[S]` can
currently compare equal.

Project the trace events and concatenation from the existing CST and resolve
names to event identities. Carry the normalized trace word through type
substitution, comparison, and the checked entry result. Supply event
spellings from the defining module for rendering. Use the source string in
[`eval_trace_indices.ash`](../../stage1/tests/eval_trace_indices.ash#L42)
and strengthen that test to check the closed type as well as the value.
Require `P(42) : P<[R]>`. Require `P<[R] ++ [S, R]>` to display as
`P<[R, S, R]>`, and permit `P<[R] ++ [S]>` as an argument expecting
`P<[R, S]>`. Reject passing a `P<[S]>` local to a `P<[R]>` domain.
The baseline accepts that last case and rejects the concatenation
equivalence. Exercise event identity as well as spelling in a module graph.

The other observations retain the input values. [format.ash](../../stage1/src/eval/format.ash)
prints only the length of `VBytes`, escapes a subset of string bytes, and
prints the name of a `VCtorFn`. In `format_ctor_value`, the constructor
payload tuple check sees a retained Stage-1 newtype tag before the recursive
formatter strips it. This produces the extra parentheses around the nested
tuple. Use the pinned oracle's
[`Value` display](../../src/eval/value.rs#L612) for byte lists and
scalar-aware string escapes. Render constructor functions as `<function>`.
Use the representation value at the observation boundary before deciding
how many constructor fields to render. Keep the evaluator's pattern
matching and the nominal result type independent of the formatting decision.

Replay the [Unicode/Bytes case](../../src/build/stage0/probe.rs#L2907),
the [nested generic observation](../../src/build/stage0/probe/generic_observation.rs#L46),
and the [constructor function](../../tests/region_scope_runtime.rs#L121).
For quick discrimination, returning `("a\0\n", S.to_utf8("a\0\n"))`
with `import @builtin.string as S` must produce
`("a\0\n", [97, 0, 10]) : (String, Bytes)`. The larger case includes
combining characters, NUL, quotes and multibyte printable scalars. Compare
empty and same-length unequal byte values. Check the nested newtype case
for `Obs(Wrap(42), true)` and the constructor function case for
`(<function>, 42) : (Int -> Item, Int)`. Keep applied constructors and
top-level newtype representation observations as controls.

## Integration and verification

The acceptance path is the built native `stage1/scripts/ash1 run`
launcher through module loading, resolution, source checking, linked
independent Core validation, evaluation, and JSON. Source checking owns
pattern usefulness and entry shape diagnostics. It publishes only completed
effect slot decisions, typed evidence and the closed entry type. Linking
preserves those identities and validates the produced Core. Evaluation uses
the validated entry, and the formatter uses its closed type and the loader's
defining names. Source rejections exit with JSON `exit_code: 1` and empty
program stdout. The tool process exits successfully with well-formed JSON
under the [candidate contract](../tools/differential-testing.md#candidate-invocation-contract).

- Compare the focused regressions and controls using `ash-diff oracle run FILE`
  and `stage1/scripts/ash1 run FILE`, with the same roots on both calls. For
  successes check exact stdout and no unexpected diagnostics. For the
  admission cases check reason, responsibility and primary span.
- Retain independent Core positive and malformed-evidence cases, plus
  source-to-Core tests that inspect closure results and the retained entry
  type. Where the repair adds finite total operations, check their laws
  with `prove` under `--deny-assumed`. Use seeded properties where the
  repair changes recursive coverage, substitution or validation.
- Run `ash doctor`, strict `ash check --manifest stage1/Ash.toml --deny-assumed`
  and `ash test --manifest stage1/Ash.toml --deny-assumed`, the
  `python3 stage1/scripts/test.py` and `python3 stage1/scripts/test_effects.py`
  runners, and the indentation check on touched Ash files.
  Build with `./stage1/scripts/build.sh` before the native replay.
- Run `ash-diff compare` for `lex`, `parse`, `parse --tree`, and `run`
  with `--manifest tests/stage1-diff/manifest.json --candidate stage1/scripts/ash1`.
  Retain all 767 frontend matches on each comparison and the existing
  17 matching run cases. The canonical run manifest also has five
  procedural-syntax divergences and `std-tier3/entry` with missing
  `U32` exports. Record the focused regression results separately from
  those six known divergences.
- Independently review and rerun affected checks after integration.
  Acceptance includes all repaired cases on the retained tree and the
  existing module, effect, evidence, and observation controls.

Estimated remaining effort is 5–9 implementer days including tests,
integration, review and retained verification. Entry, coverage and
observation account for about 2–3 days. The rest depends chiefly on how much
method-scheme and pending-key information must cross existing Core and
constraint boundaries. This is a planning estimate. Confirm those
boundaries on the first narrow end-to-end pass before refining it.

## Progress

- 2026-12-09. Replayed the focused failures and controls against the
  existing Stage-0 and Stage-1 binaries at `3ad6f09cbedf`. The switch in
  handler outcome when reversing the exact selectors and the monomorphic
  evidence control isolate the two checking failures. The unequal trace
  control confirms the loss also affects type checking. Repairs and their
  delivery gates are pending.
- 2026-12-09. Implemented the five repairs in the Stage-1 working tree. The
  launcher evaluates the independently validated entry application. Coverage
  checks each source row before typing its body and tests full equational
  pattern vectors. Core checks polymorphic adapters and rejects storage of
  their nested schemes. Fixed calls close their keys after ordinary
  unification and interface determination. Trace words and value
  observations preserve event identity and runtime contents.
- The same-spelled, distinct trace-event control is rejected by both
  stages. Stage-0 reports `type.argument` and Stage-1 reports
  `type.mismatch`.
- A separate baseline import discrepancy remains. With a public
  `Convert<Int, Bool>` implementation in another module, a caller
  importing only `convert` gets `constraint.unsatisfied` in Stage-0
  and `true : Bool` in both the baseline and repaired Stage-1. An
  explicit `impl Convert` selection through a re-export passes on
  both stages and is covered by the handler tests.
- [TASK-0107](TASK-0107-stage-1-import-visibility-and-trace-diagnostics.md)
  tracks the Stage-1 visibility and diagnostic follow-ups.
- 2026-12-09. Verified the reviewed working tree with Stage-0 `0.1.3`
  at runtime fingerprint `47eedaf34bc5e27c` and the differential oracle
  from `3ad6f09cbedf`. Doctor, strict manifest checking, and the native
  build passed. Both the strict manifest test command and
  [the fixture runner](../../stage1/scripts/test.py) passed 57 entries.
  [The focused parity runner](../../stage1/scripts/test_run_parity.py)
  passed 25 cases and [the effect runner](../../stage1/scripts/test_effects.py)
  passed 26. Inspection of the lowered nested `Score` program found one
  direct abstract forward and two adapters with distinct interface arguments.
  Lex, parse, and parse with concrete trees each matched 767
  of 767. Run matched 17 of 23. The five known procedural-syntax cases
  and `std-tier3/entry` account for the six mismatches. The worktree
  changes contain Ash, Python, the Stage-1 manifest, and task records.
- Retained on local `main` in `a71dc96c` alongside TASK-0107. TASK-0107
  resolved the import visibility discrepancy recorded above and added the
  Stage-1 human trace diagnostic. The [differential testing guide](../tools/differential-testing.md#same-spelled-trace-events)
  records the remaining diagnostic differences.
