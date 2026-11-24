# TASK-0066: Effects and Resources Syntax Sugar and DX

- ID: `TASK-0066`
- Status: CP-0042 slice complete
- Related: [TASK-0065](TASK-0065-effects-through-ordinary-interface-composition.md),
  [DN-0063](../design/DN-0063-resources-through-typed-capabilities-and-handlers.md),
  [syntax and DX design](../design/effects-resources/effect-interface-elaboration-proposal.md),
  [CP-0032](../proposals/CP-0032-row-indexed-handler-contexts.md),
  [DN-0062](../design/DN-0062-hygienic-surface-macros.md),
  [DN-0070](../design/DN-0070-interface-backed-effects-and-handlers.md).

CP-0042 describes the bounded source transition and is retained in Git
history. The [specification](../../spec/elaboration.md#interface-backed-requests-and-fixed-callables)
describes the implemented lowering. The broader resource syntax work
remains separate.

## Dependencies

Build on the [accepted bounded foundation](TASK-0065-effects-through-ordinary-interface-composition.md#bounded-scope-acceptance-2026-11-21).
It exposes ordinary callable, interface, lexical service, dependency and
completion contracts. Source sugar must expand to valid ordinary expressions
under those contracts.

CP-0042 supplies the source transition. Production sugar targets the
verified ordinary operations and existing Core validation.

Use existing hygienic expression expansion for the library forms. CP-0042
specifies the additional matcher features and checked compiler target.

## Work

1. Specify effect and selected resource conveniences as syntax-directed forms
   over the same explicit base. Give complete ordinary target signatures and
   bodies, lexical service selection and continuation/completion boundaries.
2. Preserve syntax categories, lexical bindings, and provenance during macro
   expansion. Use checked effect identities and callable layouts in the
   compiler's later lowering step.
3. Preserve one form and one contract per function. State deliberate source
   restrictions, handler-context changes and effect-declaration formation;
   compare useful lost programs rather than preserving them through workers.
4. Establish structural idempotency and unchanged manual CPS through the same
   syntax rules. A marker is permissible, but expanded output must be a fixed
   point; once-only scheduling or rejecting a second input is insufficient.
5. Preserve causal source contracts and roles through generated code, imports,
   transforms and diagnostics. Distinguish malformed sugar, ordinary target
   errors and invalid compiler output; no second effects/resource checker or
   opaque-body replay is introduced solely for DX.
6. Record the delivery map, owners, estimate and checkpoint before launch;
   retain implementation, source specification updates and verified evidence
   together under the accepted source proposal.

## Progress

### CP-0042 delivery checks

Use one product writer and Cargo job in `codex/dn-0070`. Run the ordinary
runners through the public file driver before attaching the syntax. Use
the existing shared Cargo target directory for compatible artifacts.

1. Configure `std` and run the shared route body with three policies and the
   exception callback through current Ash.
2. Connect the source registry, checker, and lowering. Run an effect request
   through a handler and independently validated ordinary Core. Check exact
   identity and imported fixed signatures.
3. Run the same examples through block and suffix macros. Check grouped
   catch, open tails, and nested forwarding.
4. Run the separately compiled recursive search under all three handlers.
   Verify route costs `5`, `20`, and `2` through its published contract.
5. Review the connected candidate and run the full pinned verification gate
   before integration.

The artifact boundary is source syntax and resolved registry identity into
the checker, checked signatures and slot keys into the importer, and
ordinary typed functions and calls into Core. Each producer retains
source provenance and rejects an unsupported contract before publication.
The compiler path remains the unmeasured part of the delivery estimate.

The ordinary library checkpoint is demonstrated. The configured `std`
root loads the search and exception modules through the public driver.
The same imported recursive body gives costs `5`, `20`, and `2`. The
exception runner passes both branches to its finish callback. Both
fixtures first failed with `module.not-found` and now execute.

Named expression templates now support protected type captures and
balanced matcher groups. The caller-defined nested type fixture and the
parenthesized and braced group fixture both return `42`. The focused
continuation, expression macro, declaration matcher, type capture, and
operand-first suites passed 135 tests.
The library unit suite passed 1,812 tests in the same Cargo invocation.
The integrated source-effect verification remains a separate gate.

Source declarations now bind exact interface-backed identities. The checker
retains the `uses` application, classifies backing methods, and admits the
effect in rows across imports. `std.Choice` and `std.Exception` declare
their abstract effects. Invalid backing shapes fail in source resolution.
The declaration fixture uses both effects through a renamed re-export. A
separate driver probe checks a row with source effects on both sides of
a foreign declaration. A standalone build with a source effect row runs
and returns `42`. The worktree passes 1,812 unit tests and 239 focused
integration tests.

The compiler forms now lower local requests through ordinary interface
calls. The Memory fixture allocates, writes, and reads through one installed
runner. The same Memory implementation reaches the existing private image
metadata limit in a standalone build, including the ordinary continuation
version without an effect declaration. The exception fixtures check payload
selection, shared slots, and forwarding to an enclosing installation. The
compiler checks a continuation
skipped by an abortive request with the ordinary type checker.

Local selection uses explicit requests and their known forwarded keys.
When the key or shared group is already determined, payload predicates
that depend on the runner's handler or answer type are checked against
those types in ordinary elaboration.

The separately checked route module publishes one fixed recursive entry.
The client uses it under DFS, BFS, and `A*` and observes the route costs
`5`, `20`, and `2`. The `A*` case stores the fixed callable in a local
binding first. A separate import checks that two polymorphic slots keep
their argument positions when both become the same exact key. Ordinary
calls cannot gain a custom callback slot through a row-tail substitution.
Fixed equations take one source argument pattern, which can be a tuple.
The macro checkpoint `f77f7616` retains the block and short `with`
forms, single-clause `try`, and bare and mapped `catch`. Both Memory
forms return `42`.

Both `with` forms now forward method predicates and the continuation
runner marker. The Exception library builds a private tagged error sum for
several typed catch clauses and passes one public `Outcome` to the caller.
Its adapters reuse the ordinary `run_exception_to` runner. The exception
fixtures check all three failure branches and success, caller bindings,
missing payload annotations, shared slots, and chained suffixes.
Nested `with` and `try` retain caller-authored syntax in both directions,
including a nested `with` in a repeated catch-body capture. The
declaration-output refusal remains covered.

The polymorphic Exception runner retains the ordinary row required by the
body. Bare catch selects from known instances. Its acceptance fixture
preserves an open tail and rejects an attempt to select from that tail.
The search syntax fixture runs the same separately checked entry under
all three policies, returning costs `5`, `20`, and `2` and `NoSolution` on
each empty frontier. The abstract-handler capture control fails with
`type.value-usage`.

The local handler tests verify the Memory result `42`, operand order,
shared and separate runner slots, exact payload selection, nested forwarding,
and source errors. The current worktree passes 1,812 unit tests and 304
focused integration tests, including the declaration and quotation controls.

### Checked payload selection

The resolver retains candidate keys when the runner's types can disambiguate
a predicate. Ordinary checking binds the selected keys to generated slots in
predicate order. A singleton predicate can fix a shared inference variable
before the checker retries an ambiguous predicate. Requests enter ordinary
evidence, usage and Core validation through the selected binder.

The driver fixtures run groups with and without explicit key lists. They
cover a generic runner answer and verify that a continuation runner forwards
an unrelated effect or the unselected candidate to an outer installation.
An exact outer selector with a provisional key checks that an occurrence
actually reached it. The shared runner tests preserve the distinction
between a key that was forwarded and one handled by the inner installation.
The independent review found that a closed plain runner could still publish
provisional outward keys. The closure fixture reproduced the rejection.
Plain runners now keep those keys inside the boundary, and exact selectors
retain at most one presence check per key.

The frozen regression run passed 1,812 unit tests and 314 integration tests,
including all 48 continuation tests. The earlier native host run mixed source
versions and failed its compiler/runtime fingerprint check. The same native
tests passed on frozen inputs. CLI probes rendered the absent-key diagnostic
with its source location in English and Bulgarian.

### Checked fixed calls

A direct call with several compatible exact lexical keys retains the published
slot scheme and the candidates until ordinary checking. The callee occurrence
records its instantiated arguments, with the same inference identities used
for evidence and the lowered arrow. After checking the source argument and
continuation, the checker substitutes and normalizes the published keys,
looks up each lexical handler, and builds the ordinary argument tuple. Two
slots that resolve to one key keep both argument positions. Routed calls
check the complete backing interface application in the installation's
ordinary evidence scope. Removing the implementation import fails even when
the opaque callee has its own selected evidence.

The imported fixed-choice fixture checks both branches, reversed key order,
a resumable argument, and coalesced slots with a second key in the body.
The absence and missing-handler controls reject calls whose checked keys
differ from the installation. The direct fixture initially failed with
`effect.interface-contract` before its argument was checked.

When a predicate-only body has generic calls with no exact candidates at
resolution, it allocates one callback slot per predicate. Each checked call
contributes its instantiated keys to those lexical slots. The checker
counts equal keys once for predicate selection and still emits each callable
argument position. The fixture runs typed predicates and short catch, with
controls for missing, ambiguous, and duplicate selections.

The frozen regression run passed 1,812 unit tests and 359 integration tests.
After changing the exact-key fixture to a block layout, all 53 continuation
tests passed again. Strict Clippy at that checkpoint reported four lints in
the parser and effect lowering.

### Mixed predicate bodies and outward keys

Direct requests and fixed calls now supply the same predicate group inside a
mixed body. The lowered call retains its eligible lexical slots. Ordinary
checking observes an exact key when it constructs a handler argument. A
nearer selected exact slot takes precedence. An enclosing bare predicate
counts only the keys that reach it after a nested selection.

The production fixture combines an abortive request, a resumable operand,
a monomorphic fixed call, and an imported generic call. The outward fixture
returns the same values with a bare enclosing selector as with an exact
one. A second key reaching that bare selector makes it ambiguous. Both
positive fixtures failed before checked routing shared these requirements.

Payload matching can use the fixed callable's handler type to establish an
inferred runner type. The checker tests handler and payload equalities in
one rollback transaction and commits the equalities only for the unique
match. Viable unresolved payloads participate in ambiguity checking. A
control has a later branch determine the runner answer after a first key
would otherwise have been accepted by two predicates.

Fixed calls on both the resolver-selected and delayed paths check installation
evidence in the ordinary lexical scope. The evidence check follows ordinary
argument checking so the installed handler can determine its ABI type. The
search and coalesced fixtures import the required implementation explicitly.
Removing it fails even when the callee was compiled with its own evidence.

On frozen inputs, strict library Clippy and 1,812 unit tests and 378
integration tests passed. The integration run included all 58 continuation
tests, the effect row and runtime suites, and native preparation.

### Forwarding between checked predicate groups

A continuation-taking installation keeps enclosing lexical routes. Each
checked key tries the nearest exact bindings and predicate group before
any enclosing routes. Only the selected binder records a key. A plain
runner or a source function value closes the surrounding routing scope.

The imported fixed-choice fixture returns `(40, 42)` with a bare outer
predicate and a typed inner predicate. The controls reject two distinct
keys reaching the bare predicate and a key leaving a plain runner. A
second fixture checks routing from a typed predicate to an enclosing
exact key and that provisional requirements inside a closed function
stay inside that function.

Strict library Clippy passed on the frozen candidate. The regression run
passed 1,812 unit and 398 integration tests, including all 62 continuation
tests and the capture, usage, scoped evidence, and native preparation suites.

### Exact selectors with checked predicates

A reachable predicate for the backing interface defers a generic key
whose parameter appears in the source argument or result type. The
fixed-choice test runs the Boolean branch through an outer exact selector
and the integer branch through the inner predicate. Replacing the
Boolean argument with an integer rejects the now absent outer key.

An exact key can still supply parameters that appear only in a different
slot's key and are absent from the ordinary value types. The control runs
a call with both kinds of slot and a call whose key is supplied entirely
by the exact selector. Plain runner bodies, source functions, and lexical
evidence methods close the enclosing predicate scope. In each closed scope
the installed key gives an overloaded argument its expected type.

The frozen run passed strict library Clippy, 1,812 unit tests, and 400
integration tests. All 64 continuation tests passed again after tightening
the closed-scope fixture. The verified Rust inputs stayed fixed.

### Interface-determined exact keys

The caller retains an unresolved exact route until its existing evidence
owner closes. After the owner improves and selects authored evidence, resolve
the key, check the fixed slot type and installation evidence, and replace the
temporary typed variable with the selected lexical binder. The final Core
capture and usage checks see that actual use. The call retains its lexical
evidence head and checks absence only after all its possible uses settle.

The temporary variable uses a real in-scope binder. The deferred path uses
only exact, unqualified handlers whose settled types contribute unrestricted,
support-free captures to early closure checking. It also leaves inferred
scoped authority to the ordinary path.

The `Convert<Int, Bool>` fixture routes `choose(true, convert(1), 42)`
without annotating the conversion output. It runs in both slot orders,
including a nested evidence owner. The controls reject a determined key with
no lexical route, an absent exact selector, and a second determination
whose determinant was open at snapshot time. A separate fixture requires
the scoped installation evidence from the call's original lexical head.
Removing that evidence produces `constraint.unsatisfied`.

The frozen regression run passed strict library Clippy, 1,812 unit tests,
and 509 integration tests, including all 68 continuation tests. The
bounded review checked the owner marker, lexical evidence, and variable
replacement before final capture and usage.

### Keys inferred through lowered branches

A generated join keeps one monotype across its callers. Its evidence closes
with the enclosing source owner, after the branches constrain the domain.
The imported fixed-choice fixture routes a resumable match argument in both
branches. It gets `43` from the request and `40` from the literal branch.

### Row variables inside fixed keys

Ordinary evidence selection now accepts rigid tails inside goal type
arguments. Repeated implementation parameters compare those types and
tails structurally. Candidate heads still use the existing binder kinds.
The resolver leaves row parameters inside fixed keys for ordinary call
instantiation. The fixture instantiates a closed row in an imported
call, forwards it through a rigid row parameter to another fixed function,
and runs a direct request through repeated-parameter evidence. The controls
report `constraint.unsatisfied` for distinct rigid tails and `type.argument`
for incompatible join branches.

The frozen run passed strict library Clippy, 1,812 unit tests, and 538
integration tests, including all 69 continuation tests.

### Late predicate selection

Deferred calls retain the eligible predicates and their checked handler
types in lexical order. The owner checks the settled key and substituted
payload through the existing predicate and evidence rules. If the generated
handler closure has finished, retain its observation until the owner
settles its pending routes. Ordinary and deferred calls observe the same
key for presence and ambiguity.

The fixtures cover typed predicates in both orders, an absent predicate,
coalescing a late key with an already observed key, and distinct keys
reaching a bare predicate. The nested fixture forwards the late key past
an inner typed predicate and reaches the enclosing bare predicate. A CLI
control rejects two predicates that select the same late key.

The frozen run passed strict library Clippy, 1,812 unit tests, and 540
integration tests, including all 71 continuation tests.

### Deferred keys with a known handler binder

If every candidate names the same settled binder, emit that ordinary
variable with its actual Core type before checking the closure. The
call retains its ordinary expected field type while interface
determination settles the key. The evidence owner then checks the
chosen key, slot type, and installation evidence.

The fixture installs one nominal handler for two exact keys inside a
lexical Scope. Both match branches return `41`. At that checkpoint,
the controls rejected an uninstalled key and a scoped runner that supplied
distinct binders.
The eager and late predicate ambiguity control still reports both keys.
A CLI probe also runs an indexed `Handler<S>` with exact and typed
predicate selectors.

The frozen run passed strict library Clippy, 1,812 unit tests, and 541
integration tests, including all 72 continuation tests.

### Late choices that preserve closure facts

Check the ordinary permissions and retained support of possible handler
bindings. A choice between unrestricted, support-free values does not
change the closure qualification contributed by the handler. Scoped
authority inference also needs a common settled type so its Core variable
metadata is exact before inference. Routing uses that common type in Core
and retains the expected source type for the ordinary evidence snapshot.
The owner checks the chosen type and installs the actual variable use.

The scoped runner now supplies separate nominal values and returns
`(41, 42)`. Reversing the slots still produces `(41, 42)` and exercises
replacement of the late variable. The same runner also works without the
lexical Scope. A CLI probe with `Handler<S>` uses the lexical Scope in the
common type and gives the same results in both orders. A control with
different settled types accepts eager routing and rejects the late case.

The frozen run passed strict library Clippy, 1,812 unit tests, and 541
integration tests, including all 72 continuation tests.

### Late choices between fields of one runner parameter

The checker records the parameter that introduces each actual handler
binding. Fields of one parameter are bound or free together. When their
settled types are equal, retargeting a late use preserves the permissions
and support that the handler contributes to closure typing. The evidence
owner still installs the selected variable before final Core checks.

The new scoped file-driver fixture checks two `Handler<A>` values that
retain `support(A)`. Eager and interface-determined calls return
`(41, 42)` in both slot orders. A different-type control returns
`(41, 42)` with an eager key and rejects the late key. A CLI control
places identical supported fields in separate nested installations and
also accepts the eager key while rejecting the late choice.

The frozen run passed strict library Clippy, 1,812 unit tests, and 542
integration tests, including all 73 continuation tests.

### Exact candidates at closed handler boundaries

A plain runner body, an ordinary function, and a lexical evidence method
start with a fresh handler candidate scope. Resolution hides the surrounding
exact candidates alongside the surrounding predicates. A plain runner's own
exact list stays visible in its body, and its runner expression resolves in
the surrounding scope. A continuation-taking handler can still forward
enclosing candidates from its current scope.

The file-driver regression puts an exact Boolean installation inside an
exact integer installation in each of the three closed forms. A generic
fixed call gets its key from the inner list. The other branch exercises the
outer integer handler. A generic call after the closed bodies checks that
the outer candidate is visible again. Before the fix, the plain variant
failed with `effect.handler-selection` and the two callable variants
attempted to forward through a closed body.

The frozen resolver run passed strict library Clippy, 1,812 unit tests,
and 542 integration tests. The continuation suite was rerun with the
explicit restoration check.

### Late selection and the scoped inference boundary

The checker retains every lexical route for exact selection. A settled
handler type limits which bindings can inform early closure checks. Two
nested installations with supported handlers exercise both the inner and
forwarded outer routes in a contextually checked continuation. The same
tests compare eager keys with keys settled by interface determination.
A route that changes capture facts still requires a checked contextual
contract or a proof that the inferred contract is stable.

Inferred scoped continuations can still need resolved call metadata during
authority inference. A CLI probe with a generated match join returns
`(41, 42)` with an eager key and reports `type.value-usage` when the
call inside that join needs late interface determination.
An ordinary local function in a lexical Scope reproduces the same failure
when a tuple field still needs interface determination. The eager control
returns `41`. The refusal occurs before effect selection and follows the
existing complete-metadata requirement for inferred Scope authority.
The independent review traced both failures to the ordinary authority
check. The bounded transition retains that rule.

### Unknown operation diagnostics

The resolver retains the unknown operation's name and origin under
`effect.interface-contract`. The presenter uses its existing locale and
expansion-frame paths to render the new message. A file-driver regression
checks the operation token, invocation in the calling file, and imported
`with` definition in JSON. It previously failed at presentation with
`Unsupported`. CLI checks also cover an unknown selector operation
and short output in English and Bulgarian.

The frozen run passed strict library Clippy and 176 focused tests,
including the locale catalogues, diagnostic presentation, imported
macros, and all 74 continuation tests.

### Backing method diagnostics

An effect declaration checks method types after substituting its `uses`
arguments. An incompatible shape and a method-local type parameter have
separate diagnostic causes under `effect.interface-contract`. The primary
label marks the application in the `uses` clause. The related label marks
the method signature in its defining file. The file-driver regression
checks both labels for a local shape failure and an imported method with
type parameters. Both cases previously reached the presentation fallback.

The CLI rendered both causes in English and Bulgarian. Retaining the
method name uses the existing resolver work budget for diagnostic names.
The frozen run passed strict library Clippy and 176 focused tests, including
all 74 continuation tests.

### Completion evidence

Every remaining resolver rejection under `effect.interface-contract`
carries a typed cause and a source label through the ordinary presenter.
The declaration regression checks the repeated installation binder.
The sealed-effect regression checks direct requests and installation
against a foreign effect and the compiler Syntax effect.

The search client reaches independent Core validation through the file
driver. The publication review traced one checked global scheme with its
fixed callable contract under the recursive search binder. The importer
uses that retained entry for all three runners.

The coalescing control keeps both positions in its successful unrestricted
call. The affine variant fails the ordinary rule that a restricted value
cannot instantiate the interface's unrestricted handler parameter.

The workspace gate exposed missing calibration traversal and ownership
inventory entries. Calibration now visits effect declarations, fixed
clauses, direct forms, and authored children of grouped macro captures.
The architecture inventory records the new fields and the source-only
effect-header authentication boundary.

The connected review covers the final lowering, diagnostics, and
specification. The pinned full workspace gate and retained tree comparison
establish the integration checkpoint.

## Verification

During planning, check authority, IDs, links and independence from base
acceptance. During delivery, test complete positive/negative pairs, structure
and diagnostics rather than evaluation equivalence alone. Cover open rows,
nested arrows, lexical services, returned/stored functions, admitted resource
scope/completion and imported expanded code. Check structured reasons and spans
separately from rendering. Use the agreed focused/checkpoint gate cadence.

## Discoveries

The original effect-sugar design mixed foundation questions with conversion
selection and source diagnostics. Splitting them permits the base to be
specified and exercised directly while those presentation choices remain open.
Manual CPS is already a target form; syntax expansion must not reinterpret it
merely because it contains effectful arrows or resembles generated code.

## Deviations

This work no longer belongs to TASK-0065's base acceptance. It inherits neither
the frozen worker implementation nor its calling convention or acceptance.
Semantic gaps return to the shared design/base proposal or the separate source
proposal according to their actual owner.
