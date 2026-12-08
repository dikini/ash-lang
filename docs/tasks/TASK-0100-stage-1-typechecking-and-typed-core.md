# TASK-0100: Stage-1 bidirectional typechecking and typed Core

- ID: `TASK-0100`
- Status: completed
- Related: [AD-0006](../decisions/AD-0006-front-end-semantic-boundaries.md),
  [AD-0007](../decisions/AD-0007-typed-core-dialects.md),
  [AD-0008](../decisions/AD-0008-explicit-evaluator-machine.md),
  [AD-0023](../decisions/AD-0023-stage-0-baseline-and-cli-services.md),
  [AD-0024](../decisions/AD-0024-stage-1-workspace-layout-and-scaffolding.md),
  [TASK-0099](TASK-0099-stage-1-surface-projection-and-name-resolution.md),
  [Stage-1 guide](../project/stage-1-guide.md),
  [Static semantics](../../spec/static-semantics.md),
  [Name resolution](../../spec/name-resolution.md)

> This task organizes work. It does not define Ash semantics.

## Dependencies

- Pinned Stage-0 `0.1.x` toolchain installed and healthy (`ash doctor` reports
  `status: ready`, per
  [AD-0023](../decisions/AD-0023-stage-0-baseline-and-cli-services.md)).
- Completed Stage-1 front end (`TASK-0099`, retained on `main` at `c46a7ad6`),
  whose `@stage1.resolve.resolve` pass emits a spanned, recovery-free
  `ResolvedModule` (`stage1/src/resolve/resolved.ash`) with stable identities
  (`stage1/src/resolve/ids.ash`).
- Normative static rules in [Static semantics](../../spec/static-semantics.md),
  front-end boundaries in
  [AD-0006](../decisions/AD-0006-front-end-semantic-boundaries.md), and Core
  representation and validation boundaries in
  [AD-0007](../decisions/AD-0007-typed-core-dialects.md).

## Work

1. **Semantic types, rule interfaces, and typed Core dialect (`stage1/src/types/`, `stage1/src/core/`)**:
   - Define semantic kinds, monotypes, schemes, effect rows, support bounds,
     and constraints (`stage1/src/types/ty.ash`) distinct from surface
     `ResolvedType`, along with structured `TypeDiagnostic` data (semantic
     reason code, primary `ByteSpan`, related spans, expected/found types, and
     justified help independent from rendering per
     [AD-0006](../decisions/AD-0006-front-end-semantic-boundaries.md#decision)).
   - Implement isolated semantic rule modules (`stage1/src/types/unify.ash`)
     for kind checking, structural type equality, unification, effect-row
     normalization, function-type exposure, and rank-1 instantiation and
     generalization with the value restriction, without collapsing type
     equality into host equality.
   - Define the closed typed Core dialect (`stage1/src/core/core.ash`) per
     [AD-0007](../decisions/AD-0007-typed-core-dialects.md#decision): every
     node and binder exposes its structural type, function types store domain
     and codomain, values and computations are separated with an explicit typed
     operation-family boundary, causal source provenance and presentation
     origins (equational vs. operational, clause vs. explicit `match`) are
     retained, and no host closure represents an Ash function.
   - Implement the independent Core validator (`stage1/src/core/validate.ash`)
     checking node types, binder scope, dialect membership, application/match
     typing, and provenance, plus an identity traversal and at least one
     validated local Core transform
     ([AD-0007](../decisions/AD-0007-typed-core-dialects.md#verification)).

2. **Bidirectional elaboration and shared pattern/coverage rules (`stage1/src/types/pattern.ash`, `stage1/src/types/elaborate.ash`)**:
   - Implement one bidirectional typed elaborator consuming `ResolvedModule`
     and emitting typed Core directly (no separate fully typed surface tree,
     per [AD-0006](../decisions/AD-0006-front-end-semantic-boundaries.md#decision)).
   - Provide explicit synthesis and checking entry points propagating expected
     types into lambdas, contextual numeric/float literals, blocks, `match`
     arms, and call arguments.
   - Implement shared pattern typing, exhaustiveness, and redundancy/coverage
     checking (`pattern.ash`) used identically by equational clauses,
     operational parameters, `let` bindings, and explicit `match` expressions,
     while preserving presentation-specific provenance.
   - Elaborate core expressions and declarations: primitives, machine scalars,
     tuples, constructors, module and local `newtype`, `let` / `let rec`
     (including mutual recursion), `scope<S>` lexical escape and `support(A)`
     checks, named source holes (`?name`) with local context/expected-type
     capture, and explicit `unsafe assume` tracking for strict `--deny-assumed`
     admission.

3. **Interfaces, constraint satisfaction, effects, and modular checking (`stage1/src/types/solve.ash`, `stage1/src/types/module_check.ash`, `stage1/src/core/link.ash`)**:
   - Implement interface, method, and `impl` checking, interface `implies`
     prerequisites, relational determination, scoped lexical evidence (`with`),
     and deterministic constraint satisfaction over the `ImplFact` routes and
     ranks retained by `ResolvedModule`.
   - Check effect rows, effect operations/requests, qualified captures, and
     bounded local proposition/law/contract obligations per
     [Static semantics](../../spec/static-semantics.md).
   - Implement dependency-ordered modular checking (`module_check.ash`) per
     [AD-0006](../decisions/AD-0006-front-end-semantic-boundaries.md#decision)
     and [AD-0007](../decisions/AD-0007-typed-core-dialects.md#decision):
     check dependencies before importers, publish live body-free
     `ModuleSummary` values (removing hand-supplied summaries for checked
     source dependencies) alongside `CheckedModuleExport` typed signatures and
     lowered Core module fragments, and relocate/link fragments
     (`stage1/src/core/link.ash`) into one Core program validated once by the
     independent Core validator.
   - Keep foreign-library native ABI lowering and procedural syntax-transformer
     execution (`=> using transformer`) explicitly gated on Stage-1 evaluation
     and emission (`stage1/src/eval/`, `stage1/src/emit/`).

4. **Pure in-memory tests and workspace documentation (`stage1/tests/`, `stage1/Ash.toml`, `stage1/README.md`)**:
   - Register focused pure test entries in `stage1/Ash.toml` under
     `[test].entries` covering Core validation/transforms, bidirectional
     typing, pattern/coverage parity, interfaces/effects/scoping, structured
     diagnostics, and multi-module check-and-link pipelines.
   - Keep `stage1/src/types/`, `stage1/src/core/`, and all tests free of
     `foreign library`, `@cabi`, and `unsafe assume`, and obey Stage-0
     authoring constraints (`match` nesting at most 3 levels per function,
     one ADT layer per `let`, single-line effect rows) per
     [Stage-1 guide](../project/stage-1-guide.md#4-stage-0-compiler-limits-and-authoring-gotchas).
   - Update `stage1/README.md` and `docs/trajectory.md` once implemented.

## Delivery boundary and named checkpoints

This milestone follows
[connected delivery planning](../project/agent-workflow.md#connected-delivery-planning).
Each checkpoint must compile under `--deny-assumed` and pass its focused checks
before advancing to the next.

### Named checkpoints

1. **Checkpoint A — Semantic types, Core dialect, and independent Core validator**:
   - Delivers `stage1/src/types/{ty,unify}.ash` and
     `stage1/src/core/{core,validate}.ash`.
   - Proves kind checking, structural equality/unification, closed Core
     dialect structure, independent rejection of malformed Core (scope,
     node-type, application-type, dialect, and provenance violations), and
     validation preservation across identity traversal and one local transform.
2. **Checkpoint B — Bidirectional elaborator and shared pattern/coverage rules**:
   - Delivers `stage1/src/types/{pattern,elaborate}.ash`.
   - Proves bidirectional synthesis/checking, expected-typed lambdas and
     literals, paired equational/operational convergence with distinct
     provenance, shared pattern/coverage outcomes across clauses and `match`,
     `scope<S>` escape checks, assumption tracking, and Core validator
     acceptance of elaborated modules.
3. **Checkpoint C — Constraints, effects, live module summaries, and linked Core**:
   - Delivers `stage1/src/types/{solve,module_check}.ash` and
     `stage1/src/core/link.ash`.
   - Proves interface/impl/scoped-evidence checking, effect-row checking,
     dependency-before-importer checking with live `ModuleSummary` and
     `CheckedModuleExport` publication, and single independent Core validation
     of linked multi-module programs.

### Producer and consumer interfaces

| Boundary | Producer | Consumer | Transferred data and ownership | Failure and unresolved scope | Integration check |
| --- | --- | --- | --- | --- | --- |
| Resolve → Types / Elaborate | `@stage1.resolve.resolve` (`ResolvedModule`) | `@stage1.types.elaborate` / `@stage1.types.module_check` | Spanned, recovery-free `ResolvedModule` with stable IDs and `ImplFact` routes, plus dependency `CheckedModuleExport` views. | Emits structured `TypeDiagnostic` (reason, spans, expected/found types, help); never panics or inspects error strings. Procedural transformers remain gated on Stage-1 eval. | End-to-end `lex -> parse -> project -> resolve -> check` pure tests over single and multi-module graphs. |
| Checked dependency → Importer resolve & check | `@stage1.types.module_check` (`CheckedModule`) | `@stage1.resolve.resolve` (`ModuleSummary`) and `@stage1.types.module_check` (`CheckedModuleExport`) | Body-free `ModuleSummary` for name resolution plus verified typed schemes, nominal/interface/effect/impl exports, and lowered Core module fragments. | Rejects dependency errors before importers run; importers never re-check dependency bodies or coverage. | Multi-module tests where dependency compilation feeds live `ModuleSummary` and `CheckedModuleExport` to importers. |
| Elaborate / Link → Core Validator | `@stage1.types.elaborate` and `@stage1.core.link` (`CoreProgram`) | `@stage1.core.validate` (`validate_program`) | Closed typed Core program with explicit structural types on every node/binder, value/computation separation, and causal provenance. | Rejects scope, node-type, application-type, dialect, or provenance violations as structured `CoreValidationError`. | Positive validation on all elaborated/linked outputs + negative malformed-Core rejection suite + transform preservation test. |
| Validated Core → Evaluator | `@stage1.core.validate` (`ValidatedCore`) | Next Stage-1 milestone (`stage1/src/eval/`, [AD-0008](../decisions/AD-0008-explicit-evaluator-machine.md)) | Independently validated typed Core program with inspectable code, binders, and explicit operation-family boundary. | Evaluation machine, `ash-diff compare run`, and native code emission remain out of scope for `TASK-0100`. | Verified by `ValidatedCore` structural invariants and `AD-0007` verification checks. |

## Progress

- Implemented Checkpoint A (`stage1/src/types/{ty,unify}.ash`,
  `stage1/src/core/{core,validate,transform}.ash`): semantic types/schemes/rows,
  isolated structural equality/unification/exposure/instantiation rules, closed
  typed Core dialect (`DialectPure` / `DialectEffectful`) with value/computation
  separation and causal provenance, independent Core validator (`ValidatedCore`),
  identity traversal (`map_core_identity`), and validated local simplification
  (`simplify_core_identities`).
- Implemented Checkpoint B (`stage1/src/types/{env,pattern,elaborate}.ash`):
  typing environment with `@builtin.*` signatures, shared pattern typing and
  exhaustiveness/redundancy coverage checking across equational clauses and
  explicit `match`, single bidirectional elaborator over `ResolvedModule`
  preserving `OriginEquationalClause` vs. `OriginInlineOperational`, `scope<S>`
  escape checking, named holes, and `unsafe assume` tracking.
- Implemented Checkpoint C (`stage1/src/types/{solve,module_check}.ash`,
  `stage1/src/core/link.ash`): deterministic interface constraint satisfaction
  over `ImplFact` route ranks, impl head-argument substitution on method bodies,
  Core zonking, dependency-ordered checking publishing live `ModuleSummary` and
  `CheckedModuleExport`, and single-boundary fragment linking + validation.
- Added nine registered pure test entries (`core_validation.ash`,
  `types_bidirectional.ash`, `types_diagnostics.ash`,
  `types_patterns_exhaustive.ash`, `types_patterns_coverage.ash`,
  `types_constraints.ash`, `types_scopes.ash`, `types_assumes.ash`,
  `types_multimodule_link.ash`) and updated `stage1/README.md` and
  `docs/trajectory.md`.
- Verified all `TASK-0100` gates: `ash doctor` (`0.1.2`, ready),
  `ash check --manifest stage1/Ash.toml --deny-assumed`,
  `ash test --manifest stage1/Ash.toml --deny-assumed` (`33/33`),
  `python3 stage1/scripts/test.py` (`33/33`),
  `python3 tools/ash_indent.py --check` (`0` files needed changes),
  `./stage1/scripts/build.sh`, and `ash-diff compare` for `lex`, `parse`, and
  `parse --tree` (`767/767`, `0` divergences).

## Verification

All checks below must pass before marking `TASK-0100` completed:

1. **Toolchain and strict admission**:
   - `ash doctor` reports `status: ready`.
   - `ash check --manifest stage1/Ash.toml --deny-assumed` exits `0`.
   - `ash test --manifest stage1/Ash.toml --deny-assumed` passes all registered
     pure in-memory tests.
   - `python3 stage1/scripts/test.py` confirms every registered pure test entry
     returns `true : Bool` under strict fixture admission.
   - `./stage1/scripts/build.sh` builds `stage1/build/ash1` on the `standalone`
     backend under `--deny-assumed`.
   - Zero `foreign library`, `@cabi`, or `unsafe assume` occurrences in
     `stage1/src/types/`, `stage1/src/core/`, and `stage1/tests/`.
2. **Front-end and Core verification evidence**
   ([AD-0006](../decisions/AD-0006-front-end-semantic-boundaries.md#verification),
   [AD-0007](../decisions/AD-0007-typed-core-dialects.md#verification)):
   - **Bidirectional typing tests**: synthesis, checking, expected-typed
     lambdas and literals, function exposure, argument checking, structural
     type equality, and rank-1 generalization/value restriction.
   - **Presentation and pattern parity tests**: paired equational and
     operational definitions converging to shared Core function structure while
     retaining distinct source provenance; equivalent clause and explicit
     `match` inputs producing identical pattern typing and coverage outcomes.
   - **Constraint, effect, and scope tests**: interface/impl selection with
     `implies` prerequisites, relational determination, scoped `with` evidence,
     effect-row unification and operation requests, `scope<S>` escape
     rejection, named source holes, and explicit assumption tracking.
   - **Structured diagnostic tests**: verify semantic reason codes, primary
     and related spans, expected and found types, and justified help
     independently from rendering.
   - **Independent Core validation and transform tests**: every elaborated and
     linked Core program passes `validate_program`; malformed Core cases
     (scope, node-type, application-type, dialect, provenance) are rejected;
     identity traversal and at least one local Core transform preserve
     validation; operation-family boundary isolates effect operations from pure
     node definitions.
   - **Live multi-module pipeline tests**: dependency-ordered checking produces
     live `ModuleSummary` and `CheckedModuleExport` consumed by importers and
     links fragments into one validated Core program without re-checking
     dependency bodies.
3. **Formatting and existing differential parity**:
   - `python3 tools/ash_indent.py --check` exits `0` across all `stage1/src/`
     and `stage1/tests/` `.ash` files.
   - `ash-diff compare lex`, `ash-diff compare parse`, and
     `ash-diff compare parse --tree` against
     `tests/stage1-diff/manifest.json` continue to report `767/767` matched
     with `0` divergences.

## Discoveries

- Destructuring an ADT inside a tuple function parameter alongside a recursive
  type (such as `Subst` / `Ty`) exhausts Stage-0's `coverage-work` budget;
  destructuring one ADT layer per `let` binding and splitting `transform.ash`
  from `validate.ash` avoids the limit cleanly.
- Keeping pure end-to-end test entries to 1–3 small source modules per file
  stays within `stage1/tests/expected_true.json`'s per-fixture runtime step
  budget under `stage1/scripts/test.py`.

## Deviations

- None yet. If Stage-0's typechecking or Core validation diverges from
  [Static semantics](../../spec/static-semantics.md), record the divergence and
  fix Stage-0 (`0.1.x`) per
  [AD-0023](../decisions/AD-0023-stage-0-baseline-and-cli-services.md) instead
  of reproducing a non-spec quirk in Stage-1.
