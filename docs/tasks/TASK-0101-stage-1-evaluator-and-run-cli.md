# TASK-0101: Stage-1 explicit evaluator machine, module loader, and `run` CLI

- ID: `TASK-0101`
- Status: completed
- Related: [AD-0004](../decisions/AD-0004-small-step-semantic-method.md),
  [AD-0007](../decisions/AD-0007-typed-core-dialects.md),
  [AD-0008](../decisions/AD-0008-explicit-evaluator-machine.md),
  [AD-0023](../decisions/AD-0023-stage-0-baseline-and-cli-services.md),
  [AD-0024](../decisions/AD-0024-stage-1-workspace-layout-and-scaffolding.md),
  [TASK-0100](TASK-0100-stage-1-typechecking-and-typed-core.md),
  [Stage-1 guide](../project/stage-1-guide.md),
  [Differential testing](../tools/differential-testing.md),
  [Dynamic semantics](../../spec/dynamic-semantics.md)

> This task organizes work. It does not define Ash semantics.

## Dependencies

- Pinned Stage-0 `0.1.x` toolchain installed and healthy (`ash doctor` reports
  `status: ready`, per
  [AD-0023](../decisions/AD-0023-stage-0-baseline-and-cli-services.md)).
- Completed Stage-1 typechecking and typed Core (`TASK-0100`), whose
  `@stage1.core.validate` produces `ValidatedCore` (`stage1/src/core/validate.ash`)
  and `@stage1.module.header` provides fixed import-header discovery and acyclic
  topological ordering (`stage1/src/module/header.ash`).
- Normative dynamic rules in [Dynamic semantics](../../spec/dynamic-semantics.md),
  small-step method in [AD-0004](../decisions/AD-0004-small-step-semantic-method.md),
  explicit evaluator machine architecture in
  [AD-0008](../decisions/AD-0008-explicit-evaluator-machine.md), and `run` wire
  schema v1 in [Differential testing](../tools/differential-testing.md).

## Work

1. **Explicit first-order evaluator machine (`stage1/src/eval/`)**:
   - Define first-order runtime values (`VInt`, `VFloat`, `VString`, `VBytes`,
     `VBool`, `VUnit`, `VTuple`, `VConstructor`, `VCtorFn`, `VClosure`,
     `VBuiltin`), explicit lexical environments (`List<(BinderId, RuntimeValue)>`),
     explicit continuation frames, bounded work budget, and structured runtime
     failures (`runtime.work-budget-exhausted`, `runtime.unbound-binder`,
     `runtime.non-callable`, `runtime.match-failure`, `runtime.division-by-zero`,
     `runtime.hole`, `runtime.unsupported-{infix,method-call,effect}`, etc.;
     `CExprAssume` erases to `VUnit` per `spec/dynamic-semantics.md`).
   - Consume `ValidatedCore` (`@stage1.core.validate.ValidatedCore`) exclusively.
   - Implement an explicit control loop (`machine.ash`) over typed frame data so
     evaluation depth grows in explicit frames rather than host call depth, with
     first-order inspectable closures (no host closures representing Ash
     functions, per [AD-0008](../decisions/AD-0008-explicit-evaluator-machine.md)).
   - Evaluate literals, binders, tuples, constructors (nullary and payload),
     lambdas, applications, infix ops (`+`, `*`, `/`, `=`), `let` / `let rec`
     (including mutual recursion), `match`, `scope<S>`, and `@builtin.{integer,bytes,string}`
     primitives in strict small-step left-to-right order per
     [AD-0004](../decisions/AD-0004-small-step-semantic-method.md).
   - Provide value and type rendering (`format.ash`) for `<value> : <Type>`
     output.
   - Encode algebraic `law` + compile-time `pub prove` obligations (discharged
     under `--deny-assumed`) for finite evaluator state/frame/result algebra.
   - Reconcile `@builtin.{integer,bytes,string}` typed signatures and builtin
     binder/constructor validation in `stage1/src/types/env.ash` and
     `stage1/src/core/validate.ash` so builtin-calling programs validate and
     evaluate end to end.

2. **Effect-polymorphic module loader (`stage1/src/module/loader.ash`)**:
   - Operate over `@std.sys.fs` (`Fs`, `IFs`) with zero `foreign library` or
     `@cabi` imports so loading is testable in memory via `MemFs`.
   - Resolve the entry file, `--root name=path` bindings (rejecting reserved
     roots `ash`, `builtin`, `foreign`), `@ash.prelude`, and transitive imports
     in deterministic topological order:
     `header.ash` → `lex` → `parse` → `project` → `expand` → `resolve` →
     `check_resolved_module` → `link_and_validate`.
   - Retain workspace-relative paths and nominal/constructor name tables needed
     for `run` diagnostics (`path`, `byte_start`, `byte_end`) and `<value> : <Type>`
     formatting.

3. **`run` CLI subcommand and `ash-diff compare run` (`stage1/src/cli.ash`, `stage1/src/diff_json.ash`, `stage1/src/main.ash`)**:
   - Extend `Command` and `parse_argv` in `stage1/src/cli.ash` to accept
     `ash1 run <file> [--root name=path]...`.
   - Add `encode_run_json_chunks` in `stage1/src/diff_json.ash` emitting
     `schema_version: 1`, `stage: "run"`, `exit_code`, `stdout`, and normalized
     `diagnostics` (`reason`, `responsibility`, `primary`) per
     [Differential testing](../tools/differential-testing.md#run).
   - Wire `CmdRun` in `stage1/src/main.ash` with POSIX `Fs` and `Io` handlers
     only, keeping `main.ash` thin.

4. **Pure in-memory tests, property tests, and workspace documentation (`stage1/tests/`, `stage1/Ash.toml`, `stage1/README.md`, `docs/trajectory.md`)**:
   - Register pure test entries in `stage1/Ash.toml` covering:
     - evaluator core forms, closures, recursion, pattern matching, and
       `@builtin.{integer,bytes,string}` primitives;
     - explicit left-to-right evaluation order, deep-expression frame growth,
       and bounded work-budget exhaustion (`runtime.work-budget-exhausted`);
     - `MemFs` multi-module loader, `--root` resolution, cycle/missing-file
       diagnostics, and `ash1 run` CLI JSON encoding;
     - seeded pure-Ash property tests verifying evaluation determinism and
       transform evaluation preservation (`eval(simplify_core_identities(p)) == eval(p)`
       per [AD-0007](../decisions/AD-0007-typed-core-dialects.md)).
   - Keep `stage1/src/eval/`, `stage1/src/module/`, `stage1/src/cli.ash`,
     `stage1/src/diff_json.ash`, and `stage1/tests/` free of `foreign library`,
     `@cabi`, and `unsafe assume`.

## Delivery boundary and named checkpoints

This milestone follows
[connected delivery planning](../project/agent-workflow.md#connected-delivery-planning).
Each checkpoint must compile under `--deny-assumed` and pass its focused checks
before advancing to the next.

### Named checkpoints

1. **Checkpoint A — Explicit first-order evaluator machine (`stage1/src/eval/`)**:
   - Delivers `stage1/src/eval/{value,frame,builtins,machine,format}.ash` plus
     finite algebraic `law`/`prove` obligations and pure evaluator/property tests.
   - Proves `ValidatedCore`-only entry, explicit frame-stack loop without host
     stack recursion, inspectable first-order closures, strict left-to-right
     evaluation order, bounded work budget, `@builtin.{integer,bytes,string}`
     evaluation, and `simplify_core_identities` evaluation preservation.
2. **Checkpoint B — Effect-polymorphic module loader (`stage1/src/module/loader.ash`)**:
   - Delivers `stage1/src/module/loader.ash` over `@std.sys.fs` and `MemFs`
     loader tests.
   - Proves entry + `--root name=path` + `@ash.prelude` + transitive import
     discovery, deterministic topological compilation, `link_and_validate`, and
     structured file/cycle/compile diagnostics.
3. **Checkpoint C — `run` CLI subcommand and `ash-diff compare run` (`stage1/src/cli.ash`, `stage1/src/diff_json.ash`, `stage1/src/main.ash`)**:
   - Delivers `ash1 run <file> [--root name=path]...`, `schema_version: 1`
     `run` JSON encoding, thin POSIX wiring in `main.ash`, CLI tests, and
     differential comparison via `ash-diff compare run`.

### Producer and consumer interfaces

| Boundary | Producer | Consumer | Transferred data and ownership | Failure and unresolved scope | Integration check |
| --- | --- | --- | --- | --- | --- |
| Validated Core → Evaluator | `@stage1.core.validate` (`ValidatedCore`) | `@stage1.eval.machine` (`eval_entry_main`, `eval_program_default`, `eval_validated_expr`) | Independently validated `CoreProgram` with closed binders, constructor signatures, and provenance. | Returns structured `EvalOutcome` (`EvalOk` / `EvalFailed(RuntimeFailure)`); never panics. Effect handlers, native FFI execution, and machine-scalar arithmetic beyond pure Core remain out of scope for Stage-1 pure eval. | Pure unit tests, deep-frame test, work-budget test, and seeded `simplify_core_identities` preservation property test. |
| Filesystem → Module Loader | `@std.sys.fs` (`Fs`, `IFs`) + `@stage1.module.header` | `@stage1.module.loader` (`load_and_compile`) | Entry path, `List<RootConfig>`, and raw module bytes read via `Fs.read_file`. | Returns structured `LoadOutcome` with `LoadDiagnostic` (`reason`, `responsibility`, `path`, `ByteSpan`) for I/O, lex, parse, project, expand, resolve, type, and validation errors. | `MemFs` multi-module loader tests covering roots, relative imports, cycles, and missing files. |
| Loader + Evaluator → `run` CLI / `ash-diff` | `@stage1.module.loader` + `@stage1.eval.{machine,format}` | `@stage1.cli` + `@stage1.diff_json` | `RunResult` (`exit_code`, `stdout`, `List<RunDiagnostic>`) encoded as `schema_version: 1` `run` JSON chunks. | Emits exit code `0` on valid JSON output per `ash-diff` candidate contract; internal program exit code (`0`, `1`, `2`) lives inside JSON `exit_code`. | Pure CLI `run` tests + `ash-diff compare run` smoke (`--limit 20`) and full corpus comparison. |

## Progress

- Implemented Checkpoint A (`stage1/src/eval/{value,frame,builtins,machine,format}.ash`)
  and aligned `@builtin.{integer,bytes,string}` signatures and constructors in
  `stage1/src/types/env.ash` and `stage1/src/core/validate.ash`:
  - Explicit first-order runtime values (`VClosure`, `VRecClosure`, `VCtorFn`,
    `VBuiltin`, etc.) with zero host closures representing Ash functions.
  - Explicit tail-recursive control loop over typed `Frame` data tracking
    `budget_remaining`, `steps_used`, `cur_depth`, and `max_depth`, returning
    structured `RuntimeFailure` values (including `runtime.work-budget-exhausted`,
    `runtime.division-by-zero`, `runtime.hole`, `runtime.match-failure`).
  - Discharged 11 compile-time `pub prove` obligations under `--deny-assumed`
    on finite outcome/control/budget algebra in `value.ash` and `frame.ash`.
- Implemented Checkpoint B (`stage1/src/module/{diag,loader}.ash`):
  - Effect-polymorphic module loader over `@std.sys.fs` (`Fs`, `IFs`), resolving
    entry files, `--root name=path` bindings (with reserved-root validation),
    `@ash.prelude`, relative imports inside named roots, and transitive imports
    in deterministic topological order through `header.ash -> lex -> parse ->
    project -> expand -> resolve -> check_resolved_module -> link_and_validate`.
- Implemented Checkpoint C (`stage1/src/cli.ash`, `stage1/src/diff_json.ash`,
  `stage1/src/main.ash`):
  - Added `ash1 run <file> [--root name=path]...` emitting `schema_version: 1`
    `run` JSON chunks, with thin POSIX `Fs`/`Io` handler wiring in `main.ash`.
- Registered 7 new pure in-memory test entries (`eval_core.ash`,
  `eval_builtins.ash`, `eval_closures_and_format.ash`, `eval_machine_order.ash`,
  `props_eval_preservation.ash`, `module_loader_memfs.ash`, `run_cli.ash`).
- Verified all `TASK-0101` gates:
  - `ash doctor`: `0.1.2` (`status: ready`).
  - `python3 tools/ash_indent.py --check stage1/src/*.ash stage1/src/*/*.ash stage1/tests/*.ash`: `0` files needing changes.
  - `ash check --manifest stage1/Ash.toml --deny-assumed`: exit `0`.
  - `ash test --manifest stage1/Ash.toml --deny-assumed`: `43 passed, 0 failed`.
  - `python3 stage1/scripts/test.py`: `43/43` PASS.
  - `./stage1/scripts/build.sh`: built `stage1/build/ash1` under `--deny-assumed`.
  - `ash-diff compare lex`, `parse`, and `parse --tree`: `767/767` matched, `0` divergences.
  - `ash-diff compare run` (`tests/stage1-diff/manifest.json`):
    - Full corpus: `3/23` matched (`explicit-kinds/ordinary-type-nominal` → `Type : Type`, `module-newtypes/nominal-observation` → `42 : UserId`, `machine-numerics/reject-unhandled-checked` → `module.unknown-root`), `20` mismatched.
- Updated `stage1/README.md` and `docs/trajectory.md`.

## Verification

All checks below must pass before marking `TASK-0101` completed:

1. `ash doctor` reports `status: ready`.
2. `python3 tools/ash_indent.py --check stage1/src/*.ash stage1/src/*/*.ash stage1/tests/*.ash`
   reports `0` files needing changes.
3. `ash check --manifest stage1/Ash.toml --deny-assumed` exits `0`.
4. `ash test --manifest stage1/Ash.toml --deny-assumed` and
   `python3 stage1/scripts/test.py` pass all registered entries (including new
   evaluator, loader, CLI `run`, deep-frame, and property test entries).
5. `./stage1/scripts/build.sh` builds `stage1/build/ash1` under `--deny-assumed`.
6. `ash-diff compare lex`, `ash-diff compare parse`, and
   `ash-diff compare parse --tree` against `tests/stage1-diff/manifest.json`
   remain `767/767` with `0` divergences.
7. `ash-diff compare run --manifest tests/stage1-diff/manifest.json --candidate stage1/scripts/ash1`
   is executed (smoke `--limit 20`, then full corpus) with exact matched and
   divergent counts and any spec-vs-Stage-0 findings recorded below.
8. `stage1/README.md`, `docs/tasks/TASK-0101-stage-1-evaluator-and-run-cli.md`,
   and `docs/trajectory.md` are updated and all relative markdown links verified.

## Discoveries

- `stage1/src/types/env.ash` (`with_builtin_env`) previously carried placeholder
  ordinals for `@builtin.string` and `@builtin.bytes` and omitted builtin
  constructors (`AppendResult`, `ReadResult`, `DecodeResult`), and
  `stage1/src/core/validate.ash` did not seed compiler-owned builtin binders or
  constructors into `ValEnv`. Aligning both with `stage1/src/resolve/ids.ash`
  enabled validated end-to-end evaluation of `@builtin.{integer,bytes,string}`.
- Decoupling `LoadDiagnostic` and `LoadOutcome` into pure leaf
  `stage1/src/module/diag.ash` avoided a diamond import of `@std.sys.fs`
  (`impl IFs`) into `cli.ash` and `diff_json.ash` that otherwise exhausted
  Stage-0's `internal.resource.constraint-work` budget.
- `stage1/src/surface/project_type.ash` (`project_type_2`) previously projected
  `ParenthesizedType` without checking for a nested `TupleType` child, turning
  every surface tuple type `(A, B)` into `Unit`. Fixing `ParenthesizedType` to
  project `TupleType` first resolved `type.mismatch` on `libraries/std/core/eq.ash`
  and `resolve.unused-type-parameter` on `schemes.ash` / `search.ash`, allowing
  `continuation-control/modes`, `generic-capture/pure-coroutine`,
  `amb/depth-first`, and `amb/breadth-first` to pass resolution, typechecking,
  linking, and independent Core validation all the way to evaluator dispatch.
- `ash-diff compare run` breakdown (`3/23` matched, `20/23` mismatched):
  - `explicit-kinds/ordinary-type-nominal`, `module-newtypes/nominal-observation`,
    and `machine-numerics/reject-unhandled-checked` match Stage-0 byte-for-byte
    after stripping `Env.cwd ()` prefix from `primary.path`.
  - The remaining `20` corpus entries exercise Stage-1 features outside pure
    Core evaluation (interface method dispatch `CExprMethodCall`, indexed/trace
    elaboration, `@builtin.machine` scalar operations, procedural syntax/effect
    syntax in `@std.effects.effect_syntax`, and algebraic effect handlers). No
    Stage-0-vs-`spec/` semantic divergence was encountered in the pure Core
    subset evaluated by `TASK-0101`.

## Deviations

- None. All `ash-diff compare run` divergences reflect unimplemented upstream
  Stage-1 features (machine scalars, indexed/trace elaboration, effect handlers,
  procedural syntax transformers) or workspace-prefix path stripping rather than
  semantic departures from `spec/`.
