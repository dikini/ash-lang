# Stage-1 Ash Compiler (`stage1/`)

`stage1/` holds the Stage-1 compiler, written in Ash and built with the pinned
Stage-0 Rust toolchain (`0.1.x`, [AD-0023](../docs/decisions/AD-0023-stage-0-baseline-and-cli-services.md)).
[AD-0024](../docs/decisions/AD-0024-stage-1-workspace-layout-and-scaffolding.md)
governs this workspace layout and scaffolding.

## Layout

```text
stage1/
├── Ash.toml                 # Package manifest ([package], [roots], [build], [native], [test])
├── README.md                # Workspace overview and commands
├── native/
│   └── stage1_host.c        # Process-exit shim (`ash_stage1_exit`)
├── scripts/
│   ├── build.sh             # Builds `build/libstage1_posix.a` and `build/ash1`
│   └── ash1                 # CLI launcher forwarding `$@` to `build/ash1`
├── src/
│   ├── main.ash             # POSIX CLI entrypoint (`@cabi.posix_sys` + `Stage1Host`)
│   ├── cli.ash              # Pure effect-polymorphic CLI dispatcher (`@std.sys.{env,fs,io}`)
│   ├── diff_json.ash        # `ash-diff` schema v1 JSON serializer
│   ├── source.ash           # Shared `ByteSpan` type
│   ├── lex/
│   │   ├── token.ash        # Tokens, lexical diagnostics and `Lexed`
│   │   └── lexer.ash        # Delimiter-aware lexer
│   ├── parse/
│   │   ├── cst.ash          # Concrete nodes, events, recovery facts and `Parsed`
│   │   ├── state.ash        # Pure cursor, bounded events and CST construction
│   │   ├── parser.ash       # Recursive descent and Pratt precedence parsing
│   │   ├── matcher.ash      # Restricted matcher FIRST/FOLLOW validation
│   │   └── limits.ash       # Composed quotation depth validation
│   ├── surface/
│   │   ├── ast.ash          # Recovery-free spanned surface AST and provenance
│   │   ├── cst_util.ash     # CST traversal, span helpers, and recovery scan
│   │   ├── project_type.ash # Kind, type, effect-row, and pattern projection
│   │   ├── project_expr.ash # Expression, block, equation, and contract projection
│   │   └── project.ash      # Recovery-rejecting `Parsed` -> `SurfaceModule` projection
│   ├── module/
│   │   ├── header.ash       # Fixed import-header discovery, canonical paths, acyclic graph
│   │   ├── diag.ash         # Pure `LoadDiagnostic` and `LoadOutcome` types
│   │   ├── diagnostic_render.ash # Human source and type diagnostics
│   │   ├── entry.ash        # Source entry admission
│   │   └── loader.ash       # Effect-polymorphic `@std.sys.fs` module loader and pipeline driver
│   ├── expand/
│   │   ├── syntax_env.ash   # Immutable `MatcherEnv` and header-time syntax selection checks
│   │   ├── expand.ash       # Pre-resolution template and procedural syntax expansion
│   │   ├── compiled.ash     # Checked syntax exports and transformer admission
│   │   ├── transformer_core.ash # Validated transformer helper closure
│   │   ├── template.ash     # Template substitution and protected captures
│   │   ├── host.ash         # Invocation-owned compiler syntax services
│   │   └── host_tokens.ash  # Syntax token operations and lexical validation
│   ├── resolve/
│   │   ├── ids.ash          # Stable front-end IDs, `ModuleSummary`, and `@builtin.*` views
│   │   ├── resolved.ash     # Spanned `ResolvedModule` and structured `ResolveDiagnostic`
│   │   ├── env.ash          # Scope tables, import installation, and impl route ranking
│   │   ├── resolve_type.ash # Type, kind, support, interface-app, and type-param resolution
│   │   └── resolve.ash      # Interleaved declaration identity allocation and body resolution
│   ├── types/
│   │   ├── ty.ash           # Semantic types, schemes, constraints, and `TypeDiagnostic`
│   │   ├── unify.ash        # Structural equality, unification, row normalization, and exposure
│   │   ├── env.ash          # Typing env, `CheckedModuleExport`, and `@builtin.*` signatures
│   │   ├── machine_u32.ash  # Shared U32 source and Core signatures
│   │   ├── pattern.ash      # Shared pattern typing and exhaustiveness/redundancy coverage
│   │   ├── elaborate.ash    # Bidirectional typed Core elaborator and presentation convergence
│   │   ├── effect_handlers.ash # Exact effect requirements and local handler slot selection
│   │   ├── determine.ash   # Interface determination before handler slot selection
│   │   ├── solve.ash        # Deterministic interface constraint solving, `implies` expansion, and evidence terms
│   │   └── module_check.ash # Dependency-ordered checking, `$ev` evidence lowering, zonking, and live `ModuleSummary`
│   ├── core/
│   │   ├── core.ash         # Closed typed Core dialect with value/computation boundary
│   │   ├── validate.ash     # Independent Core validator (`ValidatedCore`)
│   │   ├── transform.ash    # Identity traversal and validated local Core simplification
│   │   └── link.ash         # Fragment relocation, linking, and single-boundary validation
│   └── eval/
│       ├── value.ash        # First-order runtime values, environments, and `RuntimeFailure`
│       ├── frame.ash        # Explicit typed continuation frames and machine state
│       ├── builtins.ash     # `@builtin.{integer,bytes,string,machine}` and infix primitive evaluation
│       ├── machine.ash      # Explicit bounded small-step evaluator over `ValidatedCore`
│       └── format.ash       # Canonical `<value> : <Type>` result formatting
├── tests/                   # Pure lexer, parser, front-end, typechecker, Core, loader, and eval entries
└── build/                   # Ignored build outputs (`libstage1_posix.a`, `ash1`)
```

Future pipeline directories (`src/emit/`) are added only when their
corresponding milestone tasks begin.

## Commands

Verify the pinned Stage-0 host environment first:

```bash
ash doctor
```

Typecheck Stage-1 under strict assumption admission:

```bash
ash check --manifest stage1/Ash.toml --deny-assumed
```

Run a focused pure in-memory Stage-1 entry while iterating (no native link
required):

```bash
ash test --manifest stage1/Ash.toml --deny-assumed stage1/tests/lexer_smoke.ash
```

Run the complete strict expected-result suite once:

```bash
python3 stage1/scripts/test.py
```

The fixture runner resolves the installed toolchain and manifest roots and uses
`tests/expected_true.json` under strict assumption admission. It also checks that
every registered entry returns `true`; do not repeat the complete suite with a
separate `ash test --manifest` command.

Build the standalone native Stage-1 binary (`stage1/build/ash1`):

```bash
./stage1/scripts/build.sh
```

Run differential lex testing against the Stage-0 oracle on a smoke slice or the
full repository corpus:

```bash
ash-diff compare lex \
  --manifest tests/stage1-diff/manifest.json \
  --candidate stage1/scripts/ash1 \
  --limit 20

ash-diff compare lex \
  --manifest tests/stage1-diff/manifest.json \
  --candidate stage1/scripts/ash1
```

Parse a file, optionally retaining the concrete tree in the output:

```bash
stage1/scripts/ash1 parse tests/fixtures/machine-numerics/scalars.ash
stage1/scripts/ash1 parse --tree tests/fixtures/machine-numerics/scalars.ash
```

Compare both parse output forms against Stage-0 on the full corpus:

```bash
ash-diff compare parse --manifest tests/stage1-diff/manifest.json --candidate stage1/scripts/ash1
ash-diff compare parse --tree --manifest tests/stage1-diff/manifest.json --candidate stage1/scripts/ash1
```

Run an Ash entry module through the Stage-1 loader, validator, and explicit evaluator machine:

```bash
stage1/scripts/ash1 run tests/fixtures/module-newtypes/nominal-observation.ash
ash-diff compare run --manifest tests/stage1-diff/manifest.json --candidate stage1/scripts/ash1
```

For human-readable results and diagnostics, run
`stage1/scripts/ash1 run --message-format human FILE`. The default `run`
command emits the differential JSON format. See the
[current corpus results and gaps](../docs/trajectory.md#stage-1-run-coverage).

Stage-1 lowers interface-backed `perform`, local `handle` expressions, and
equational signatures with `using (...) answering ...` to ordinary Core
functions, tuples, applications, and interface evidence. The run corpus
exercises this path through the imported fixed callable in `std-search/entry`
and the memory-backed system handlers in `std-tier4/entry`.
See [TASK-0104](../docs/tasks/TASK-0104-stage-1-interface-backed-effects-and-handlers.md).

Stage-1 reports `type.value-usage` for explicit `affine` and `linear` qualifiers
in fixed handler slot and answer types. Run the focused native
admission and selection checks after building.

```bash
python3 stage1/scripts/test_run_parity.py --oracle ash-diff
python3 stage1/scripts/test_effects.py
```

Use `python3 stage1/scripts/test_run_parity.py --oracle ash-diff --group u32`
for conversion bounds, unsigned arithmetic, and value formatting. The
[Tier-3 fixture](../tests/fixtures/std-tier3/entry.ash) also exercises these
operations through `@std.crypto.sha256`. See
[TASK-0108](../docs/tasks/TASK-0108-stage-1-u32-for-sha256.md).

Stage-1 executes checked imported procedural transformers before ordinary name
resolution. The selected matcher environment is shared by body parsing,
expansion and source-name reservation. The generated result passes through
ordinary resolution and checking. Run the focused syntax parity checks with:

```bash
python3 stage1/scripts/test_run_parity.py --oracle ash-diff --group syntax
```

See [TASK-0109](../docs/tasks/TASK-0109-stage-1-procedural-syntax.md) for the
verified syntax coverage and remaining compiler gaps.

Parsing preserves every lexer token, including end of input. Missing forms and
errors remain in the concrete tree. `Parsed` retains lexical and structured
parse diagnostics separately from implementation resource failures. Dependency
loading, imported matcher selection, expansion and surface projection belong to
later compiler stages.

Check four-space Ash source indentation before committing:

```bash
python3 tools/ash_indent.py --check stage1/src/*.ash stage1/src/*/*.ash stage1/tests/*.ash
```

## Further reading

- [Stage-1 workspace decision (AD-0024)](../docs/decisions/AD-0024-stage-1-workspace-layout-and-scaffolding.md)
- [Stage-1 layout, scaffolding, and agent maintenance guide](../docs/project/stage-1-guide.md)
- [Stage-0 vs Stage-1 differential testing](../docs/tools/differential-testing.md)
- [Normative syntax](../spec/syntax.md)
- [Parser architecture (AD-0005)](../docs/decisions/AD-0005-parser-architecture.md)
- [Normative lexical structure](../spec/lexical-structure.md)
