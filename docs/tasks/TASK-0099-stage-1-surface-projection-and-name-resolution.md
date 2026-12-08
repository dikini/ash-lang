# TASK-0099: Stage-1 surface projection and name resolution

- ID: `TASK-0099`
- Status: completed
- Related: [AD-0005](../decisions/AD-0005-parser-architecture.md),
  [AD-0006](../decisions/AD-0006-front-end-semantic-boundaries.md),
  [AD-0023](../decisions/AD-0023-stage-0-baseline-and-cli-services.md),
  [AD-0024](../decisions/AD-0024-stage-1-workspace-layout-and-scaffolding.md),
  [TASK-0098](TASK-0098-stage-1-parser.md),
  [Stage-1 guide](../project/stage-1-guide.md),
  [Name resolution](../../spec/name-resolution.md),
  [Syntax expansion](../../spec/syntax-expansion.md),
  [Syntax](../../spec/syntax.md)

> This task organizes work. It does not define Ash semantics.

## Dependencies

- Pinned Stage-0 `0.1.x` toolchain installed and healthy (`ash doctor` reports
  `status: ready`, per [AD-0023](../decisions/AD-0023-stage-0-baseline-and-cli-services.md)).
- Completed Stage-1 CST parser (`TASK-0098`, retained on `main` at `1c2220ad`),
  whose `Parsed` output (`stage1/src/parse/cst.ash`) retains the token stream,
  `lexical_diagnostics`, `parse_diagnostics`, optional `resource_failure`, and
  the token-complete, error-bearing `ConcreteNode` root.
- Normative language rules in [Name resolution](../../spec/name-resolution.md)
  and [Syntax expansion](../../spec/syntax-expansion.md), and front-end
  architectural boundaries in
  [AD-0005](../decisions/AD-0005-parser-architecture.md) and
  [AD-0006](../decisions/AD-0006-front-end-semantic-boundaries.md).

## Work

1. **Spanned surface representation (`stage1/src/surface/`)**:
   - Define the spanned surface AST (`ast.ash`) for modules, headers
     (`no prelude`, `import` / `pub import`), declarations (equational and
     inline operational globals, `type`, `newtype`, `interface`, `effect`,
     `impl`, `foreign library`, `foreign abstract`, `index`, `law`, `syntax`,
     `deriving`), expressions, patterns, types, effect rows, kinds,
     propositions, and contracts.
   - Preserve exact source `ByteSpan` values, presentation provenance
     (equational vs. inline operational definitions, qualified vs. unqualified
     occurrences), and syntax-context metadata hooks needed by expansion and
     diagnostics.
   - Exclude recovery placeholders (`Error`, `Missing`, `ErrorElement`) from
     the surface AST types by construction.

2. **Recovery-rejecting CST projection (`stage1/src/surface/project.ash`)**:
   - Implement pure projection from `Parsed` (`@stage1.parse.cst`) to
     `ProjectionOutcome` (`Projected(SurfaceModule)` or structured
     `ProjectionFailure`).
   - Reject any `Parsed` value that contains a `resource_failure`, non-empty
     `lexical_diagnostics` or `parse_diagnostics`, a missing root node, or any
     `Error` node, `Missing` placeholder, or `ErrorElement` anywhere in the
     concrete tree. Recovery-bearing syntax must never reach expansion or name
     resolution ([AD-0005](../decisions/AD-0005-parser-architecture.md#decision),
     [AD-0006](../decisions/AD-0006-front-end-semantic-boundaries.md#verification)).
   - Keep `match` nesting at most 3 levels per function and destructure one ADT
     layer per `let` binding per
     [Stage-1 guide](../project/stage-1-guide.md#4-stage-0-compiler-limits-and-authoring-gotchas).

3. **Module header discovery and syntax-expansion boundary (`stage1/src/module/`, `stage1/src/expand/`)**:
   - Separate fixed import-header discovery from body parsing per
     [AD-0005](../decisions/AD-0005-parser-architecture.md#decision) and
     [Syntax expansion](../../spec/syntax-expansion.md#definitions-and-imports):
     discover `no prelude`, `import` / `pub import` paths, and the implicit
     `@ash.prelude` dependency without executing transformers or permitting
     expansion to add imports.
   - Define the canonical module-path and acyclic dependency-graph boundary
     (entry root, configured named roots, reserved roots `ash`, `builtin`, and
     `foreign`, deterministic dependency order).
   - Define the immutable imported matcher environment interface passed from
     checked dependency headers into body parsing (`stage1/src/parse/`) and the
     syntax-expansion stage (`stage1/src/expand/`) that runs before ordinary
     name resolution.
   - Keep template/transformer execution explicitly bounded: ordinary template
     expansion and syntax-context tracking cross the expansion boundary before
     resolution; checked Ash procedural transformers (`=> using transformer`)
     and live dependency export summaries remain gated on Stage-1 typechecking
     and evaluation (see named checkpoints below).

4. **Stable binder identities and scope lookup (`stage1/src/resolve/`)**:
   - Define stable identity types (`ids.ash`) distinct from source spelling:
     `ModuleId`, `BinderId`, `NominalId`, `ConstructorId`, `InterfaceId`,
     `MethodId`, `EffectId`, `OperationId`, `ImplId`, `ImplMethodId`,
     `RequirementId`, `LexicalEvidenceId`, and `TypeVariableId`.
   - Define the spanned resolved surface representation (`resolved.ash`) and
     structured `ResolveDiagnostic` data (reason code, primary `ByteSpan`,
     related spans, and causal context independent from rendering).
   - Implement `resolve.ash` over an expanded `SurfaceModule` and an explicit
     dependency-summary input (`ModuleSummary` views, including compiler-owned
     `@builtin.integer`, `@builtin.bytes`, `@builtin.string`,
     `@builtin.foreign`, `@builtin.machine`, and `@builtin.compiler.syntax`):
     - Allocate module-level nominal, interface, effect, operation,
       implementation, requirement, and global identities in interleaved
       declaration source order before resolving bodies.
     - Allocate `TypeVariableId` identities in declaration source order and
       binder encounter order, enforcing explicit vs. implicit global and
       implementation parameter lists, explicit method parameter lists,
       `scope<S>` lexical identities, `support(A)` projections, and
       module/block `newtype` constructor-name and opacity rules.
     - Enforce distinct file-wide namespaces, local lexical shadowing,
       complete vs. targeted imports (`as` renames, `impl Interface` route
       selection, `syntax` local name reservation), public re-exports preserving
       defining identities, and opaque/private access checks.

5. **Pure in-memory tests and documentation (`stage1/tests/`, `stage1/Ash.toml`, `stage1/README.md`)**:
   - Register focused pure test entries in `stage1/Ash.toml` under
     `[test].entries` covering projection rejection, header/matcher boundary
     checks, binder/use resolution, and structured diagnostics.
   - Keep `stage1/src/surface/`, `stage1/src/module/`, `stage1/src/expand/`,
     `stage1/src/resolve/`, and all tests free of `foreign library`, `@cabi`,
     and `unsafe assume`.
   - Update `stage1/README.md` with the new directories and verification
     commands once implemented.

## Delivery boundary and named checkpoints

This milestone follows
[connected delivery planning](../project/agent-workflow.md#connected-delivery-planning).
Each checkpoint must compile under `--deny-assumed` and pass its focused checks
before advancing to the next.

### Named checkpoints

1. **Checkpoint A — Surface AST and recovery-rejecting CST projection**:
   - Delivers `stage1/src/surface/` and pure CST projection from `Parsed`.
   - Proves that every valid CST form projects with complete spans and
     presentation provenance, and that any recovery-bearing CST (`Error`,
     `Missing`, `ErrorElement`, lex/parse diagnostics, or `resource_failure`)
     is rejected at projection before reaching expansion or resolution.
2. **Checkpoint B — Module header discovery and imported-syntax boundary**:
   - Delivers fixed header discovery (`no prelude`, imports, canonical paths,
     reserved-root checks, acyclic dependency ordering) and the immutable
     imported matcher environment handed to body parsing and pre-resolution
     expansion.
   - Proves that header discovery does not execute transformers, selected
     imported syntax reaches body parsing without falling back to ordinary
     application on syntax failure, and recovery-bearing syntax is rejected
     before expansion ([AD-0005](../decisions/AD-0005-parser-architecture.md#verification)).
   - Explicit boundary: live execution of checked Ash procedural transformers
     (`=> using transformer`) and generation of live checked `ModuleSummary`
     exports from source dependencies depend on Stage-1 typechecking and
     evaluation (subsequent milestones). Until those land, Checkpoint B and C
     consume explicit pre-checked `ModuleSummary` and syntax-export values
     (including built-in `@builtin.*` summaries and test-supplied dependency
     summaries) through the production interface.
3. **Checkpoint C — Name resolution and structured diagnostics**:
   - Delivers `stage1/src/resolve/` consuming expanded `SurfaceModule` plus
     dependency `ModuleSummary` views and producing `ResolvedModule` or
     structured `ResolveDiagnostic` values.
   - Proves stable identity allocation, binder-use lookup, namespace/import
     rules, opacity/privacy enforcement, and structured diagnostic reasons and
     spans against [Name resolution](../../spec/name-resolution.md) and
     [AD-0006](../decisions/AD-0006-front-end-semantic-boundaries.md#verification).

### Producer and consumer interfaces

| Boundary | Producer | Consumer | Transferred data and ownership | Failure and unresolved scope | Integration check |
| --- | --- | --- | --- | --- | --- |
| CST → Surface | `@stage1.parse.parser` (`Parsed`) | `@stage1.surface.project` (`project`) | Token-complete `Parsed` with owned `List<Token>` and `ConcreteNode`. | Rejects any `Error`, `Missing`, `ErrorElement`, lex/parse diagnostic, or `resource_failure` as `ProjectionFailure`. | Positive projection tests over parsed modules + negative recovery-rejection tests. |
| Header → Body parse & expand | `@stage1.module.header` (`discover_header`, `ModuleGraph`) | `@stage1.parse.parser` (body parse with `MatcherEnv`) and `@stage1.expand` | Canonical module paths, `no prelude` flag, ordered imports, acyclic graph, and immutable `MatcherEnv` from checked dependency syntax exports. | Rejects reserved roots (`invocation.reserved-root`, `module.unknown-foreign`), cycles, conflicting infix selections, and recovery-bearing captures. Live procedural transformer execution awaits Stage-1 evaluator. | Header-only discovery tests + imported matcher recognition/expansion tests before resolution. |
| Surface / Expand → Resolve | `@stage1.surface.project` / `@stage1.expand` (`SurfaceModule`) + dependency `ModuleSummary` views | `@stage1.resolve.resolve` (`resolve_module`) | Spanned, recovery-free, expanded `SurfaceModule` + immutable body-free `ModuleSummary` exports (and `@builtin.*` summaries). | Emits structured `ResolveDiagnostic` (reason, primary span, related spans); never panics or falls back to spelling equality. Live summary production from source modules awaits Stage-1 typechecking. | End-to-end `lex -> parse -> project -> resolve` pure tests covering single-module and summary-backed multi-module graphs. |
| Resolve → Typecheck / Elaborate | `@stage1.resolve.resolve` (`ResolvedModule`) | Next Stage-1 milestone (bidirectional typechecker and Core elaborator) | Spanned `ResolvedModule` with stable IDs for every declaration, binder, and occurrence. | Type checking, kind checking, constraint solving, and Core lowering remain out of scope for `TASK-0099`. | Verified by `ResolvedModule` structural invariants and binder-use lookup tests. |

## Progress

- Implemented Checkpoint A (`stage1/src/surface/{ast,cst_util,project_type,project_expr,project}.ash`):
  spanned, recovery-free surface AST with presentation provenance and syntax-context
  hooks, plus recovery-rejecting CST projection (`project`).
- Implemented Checkpoint B (`stage1/src/module/header.ash`,
  `stage1/src/expand/{syntax_env,expand}.ash`): fixed header discovery (`no prelude`,
  canonical paths, reserved roots, acyclic topological graph), immutable `MatcherEnv`
  with conflict and syntax-reservation checks, pre-resolution template expansion with
  hygiene contexts, and explicit gating of procedural transformers.
- Implemented Checkpoint C (`stage1/src/resolve/{ids,resolved,env,resolve_type,resolve}.ash`):
  stable front-end identity allocation, `@builtin.*` and `@ash.prelude` summaries,
  interleaved declaration and `TypeVariableId` encounter ordering, explicit vs. implicit
  parameter lists, block/local `newtype`/`let rec`/`scope<S>` scoping, complete and
  targeted imports with shortest-route `impl` ranking, opacity/privacy checks, and
  structured `ResolveDiagnostic` values.
- Added seven registered pure test entries (`surface_projection.ash`,
  `surface_recovery.ash`, `module_expand.ash`, `resolve_scopes.ash`,
  `resolve_blocks.ash`, `resolve_imports.ash`, `resolve_diagnostics.ash`) and updated
  `stage1/README.md`.
- Verified all `TASK-0099` gates: `ash doctor` (`0.1.2`, ready), `ash check --deny-assumed`,
  `ash test --deny-assumed` (`24/24`), `stage1/scripts/test.py` (`24/24`),
  `tools/ash_indent.py --check` (`0` changes needed), `./stage1/scripts/build.sh`, and
  `ash-diff compare` for `lex`, `parse`, and `parse --tree` (`767/767`, `0` divergences).

## Verification

All checks below must pass before marking `TASK-0099` completed:

1. **Toolchain and strict admission**:
   - `ash doctor` reports `status: ready`.
   - `ash check --manifest stage1/Ash.toml --deny-assumed` exits `0`.
   - `ash test --manifest stage1/Ash.toml --deny-assumed` passes all registered
     pure in-memory tests (lexer + parser + projection + header/expansion
     boundary + resolution).
   - `stage1/scripts/test.py` confirms every registered pure test entry returns
     `true : Bool` under strict fixture admission.
   - `./stage1/scripts/build.sh` builds `stage1/build/ash1` on the `standalone`
     backend under `--deny-assumed`.
   - Zero `foreign library`, `@cabi`, or `unsafe assume` occurrences in
     `stage1/src/surface/`, `stage1/src/module/`, `stage1/src/expand/`,
     `stage1/src/resolve/`, and `stage1/tests/`.
2. **Focused front-end evidence** ([AD-0005](../decisions/AD-0005-parser-architecture.md#verification),
   [AD-0006](../decisions/AD-0006-front-end-semantic-boundaries.md#verification)):
   - **Projection rejection tests**: malformed inputs producing `Error` nodes,
     `Missing` placeholders, `ErrorElement`, lexical diagnostics, parse
     diagnostics, or `resource_failure` fail at CST projection and never reach
     expansion or resolution.
   - **Module and macro boundary tests**: header discovery without transformer
     execution, `no prelude` handling, reserved-root rejection, acyclic graph
     ordering, imported syntax-name reservation, and expansion preceding
     ordinary resolution.
   - **Binder and scope tests**: interleaved declaration ordering, stable
     identity allocation across all declaration families, `TypeVariableId`
     encounter order, explicit vs. implicit global/impl parameter lists,
     method-local parameters, block shadowing vs. file-wide conflicts,
     module/block `newtype` identity separation, `scope<S>` and `support(A)`,
     complete and targeted imports (`as` renames, `impl` route ranking, public
     re-exports preserving defining identity, opaque/private constructor
     rejection), and `@builtin.*` summaries.
   - **Structured diagnostic tests**: verify semantic reason codes
     (`resolve.duplicate-module-alias`, `resolve.import-conflict`,
     `resolve.unavailable-export`, `resolve.opaque-constructor`,
     `resolve.duplicate-type`, `resolve.duplicate-global`,
     `resolve.duplicate-type-parameter`, `resolve.unused-type-parameter`,
     `resolve.unknown-type`, `resolve.type-kind`, `resolve.interface-kind`,
     `resolve.newtype-constructor-name`), primary spans, and related spans
     independently from rendering.
3. **Formatting and lexer/parser regression parity**:
   - `python3 tools/ash_indent.py --check` exits `0` across all `stage1/src/`
     and `stage1/tests/` `.ash` files.
   - `ash-diff compare lex --manifest tests/stage1-diff/manifest.json --candidate stage1/scripts/ash1`
     reports `767/767` matched with `0` divergences.
   - `ash-diff compare parse --manifest tests/stage1-diff/manifest.json --candidate stage1/scripts/ash1`
     reports `767/767` matched with `0` divergences.
   - `ash-diff compare parse --tree --manifest tests/stage1-diff/manifest.json --candidate stage1/scripts/ash1`
     reports `767/767` matched with `0` divergences.

## Discoveries

- Splitting CST projection (`cst_util`, `project_type`, `project_expr`, `project`) and
  name resolution (`ids`, `resolved`, `env`, `resolve_type`, `resolve`) into focused
  acyclic modules, dispatching on `node_kind_name`/`kind_tag_and_payload`, and
  destructuring one ADT layer per `let` binding keeps every pass well within Stage-0's
  `internal.resource.structural-depth` and `internal.resource.coverage` budgets.

## Deviations

- None yet. If Stage-0's projection, expansion, or resolution diverges from
  [Name resolution](../../spec/name-resolution.md) or
  [Syntax expansion](../../spec/syntax-expansion.md), record the divergence and
  fix Stage-0 (`0.1.x`) per
  [AD-0023](../decisions/AD-0023-stage-0-baseline-and-cli-services.md) instead
  of reproducing a non-spec quirk in Stage-1.
