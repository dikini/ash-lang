# DN-0077: Standalone LLVM parity with Core and retirement of hosted LLVM

- ID: `DN-0077`
- Status: exploring
- Related: [AD-0018](../decisions/AD-0018-standalone-llvm-builds.md),
  [TASK-0077](../tasks/TASK-0077-standalone-llvm-builds.md),
  [DN-0072](DN-0072-stage-0-native-executable-requirements.md),
  [DN-0071](DN-0071-block-lowering-experiment.md)

> This design note is informative. It does not define current Ash or accept an architecture.

## Question

What work remains to bring standalone LLVM (`BuildBackend::Standalone` under `src/build/stage0`) to feature parity with checked Core and its evaluator (`src/core/` and `src/eval/`), assuming hosted LLVM (`BuildBackend::Llvm`, `src/build/llvm.rs`, `--backend llvm`) is deprecated and will be removed with no new work done solely for it?

## Context

Ash currently builds native executables through three variants of `BuildBackend` in [host.rs](../../src/build/host.rs):

- `Evaluator`: embeds a serialized Core image into a generated Rust host that runs the Rust evaluator ([emit.rs](../../src/build/emit.rs)).
- `Llvm` (hosted LLVM): lowers Effect Core to LLVM IR inside a generated Rust host that calls back into `eval::LlvmRuntime` via `%step` ([llvm.rs](../../src/build/llvm.rs)). It refuses `Pure` Core, quote guards, `NewtypeConversion`, `IntegerSplit256`, machine `Mul`/`Div`/`Rem` and comparisons, `CheckedSub`/`CheckedDiv`/`CheckedRem`, local `TypeAbstraction`s inside `RecursiveBind`, AST depth `>= 128`, and calls deeper than `LLVM_NATIVE_CALL_DEPTH_LIMIT = 512`. It also prints only `{value}` and exits with `1` on runtime failure.
- `Standalone` (stage-0 LLVM): lowers both `Pure` and `Effect` Core to typed SSA IR, emits LLVM IR plus C runtime helpers, and links an executable directly with `clang-21`, `llvm-objcopy-21`, and declared native inputs on `x86_64-unknown-linux-gnu` ([stage0/mod.rs](../../src/build/stage0/mod.rs)).

[TASK-0077](../tasks/TASK-0077-standalone-llvm-builds.md) records parity across the 304-entry fixture sweep, the valid corpus, machine scalars, checked `I32` arithmetic, interface-backed effects, scoped native calls, tail-call transfers, and explicit control spilling beyond 512 frames.

Five parity gaps and one cleanup obligation remain between Core and standalone LLVM:

1. **Non-closure deferred `TypeAbstraction`s.** Core validation ([validate.rs](../../src/core/validate.rs)) and the Effect Core evaluator ([machine.rs](../../src/eval/machine.rs)) allow `TypeAbstraction` over any well-typed body. In `Effect` Core lowering ([expression.rs](../../src/build/stage0/lower/expression.rs)), `direct_scheme` handles syntactic `Function`, `Variable`, payload `Constructor`, and `TypeApplication` chains over them; any other `TypeAbstraction` falls back to `deferred_scheme` ([scheme.rs](../../src/build/stage0/lower/scheme.rs)), which requires `Repr::Closure` because it encodes deferred recipes with a low-bit tag on a closure pointer and rejects non-closure types with `"deferred evidence must produce a callable"`. Under [current static semantics](../../spec/static-semantics.md), source elaboration only generalizes function-typed globals, interface methods, and anonymous-function local bindings, so this is a Core IR gap today rather than a source-Ash rejection; future polymorphic values or Core transforms producing non-closure `TypeAbstraction`s in Effect Core would expose it.
2. **Multi-layer `TypeAbstraction` in local `RecursiveBind`.** Core evaluation strips an arbitrary chain of `TypeAbstraction` nodes in `enter_recursive_binding` ([machine.rs](../../src/eval/machine.rs)). Standalone [recursive.rs](../../src/build/stage0/lower/recursive.rs) unwraps at most one `TypeAbstraction` and requires the inner node to be `PureValue::Function` or `PureValue::Intrinsic` (with cyclic data limited to `Repr::Nominal`, matching Core's `guarded_data_root`).
3. **Result observation completeness and preparation cost.** Standalone [lower.rs](../../src/build/stage0/lower.rs) rejects `Repr::Erased` entry results, and `schedule_display` in [observe.rs](../../src/build/stage0/lower/observe.rs) checks `ty.function_view().is_some()`, which returns `None` on `Type::Forall`, causing `Forall`-typed composite fields to fail lowering. In addition, [TASK-0077](../tasks/TASK-0077-standalone-llvm-builds.md) notes that recursive edges expanding a higher-kinded observer recipe can exhaust preparation work before observing a finite value.
4. **Runtime work budgets, control-stack bounds, and diagnostics.** Standalone emission ([stage0/llvm.rs](../../src/build/stage0/llvm.rs)) defaults to `runtime_work = u64::MAX`, and [control.rs](../../src/build/stage0/llvm/control.rs) initializes `@__ash_s0_control_limit_value = -1` (unbounded beyond `malloc`). Core tracks finite runtime work and bounded frame storage. On failure, standalone executables write a bare `runtime.*` or `internal.*` reason code to `stderr` ([observe.rs](../../src/build/stage0/llvm/observe.rs)), without cleanup/resource details or the formatting and localization options in [render.rs](../../src/render.rs).
5. **Foreign link-symbol collisions.** Core resolves foreign requests through Rust host callback tables, so Ash-declared C names cannot clash with runtime internals. Standalone links user declarations in the flat C namespace and rejects imports colliding with `main`, `_start`, `stdin`/`stdout`/`stderr`, variadic `printf`/`fprintf`/`snprintf`/`strtold`, or incompatible signatures for libc functions used by the runtime (`malloc`, `free`, `puts`, `fputs`, `fflush`, `open_memstream`, `fclose`, `memcpy`, `memset`, `fwrite`, `calloc`, `bcmp`/`memcmp`, `fputc`, `strchr`, `strtof`, `strtod`, `strtol`, `newlocale`, `uselocale`, `freelocale`) in [native_symbols.rs](../../src/build/stage0/native_symbols.rs).
6. **Post-Core IR validation and target/ABI scope.** [DN-0072](DN-0072-stage-0-native-executable-requirements.md) specifies an Ash-owned validator over the lowered post-Core IR (SSA dominance, block-parameter types, layout/tag refinements, and cleanup edges) before LLVM emission; today only tail lowering performs a local check ([tail.rs](../../src/build/stage0/tail.rs)). Both Core FFI and standalone are pinned to `x86_64-unknown-linux-gnu` and passive pointer/void/scalar/pointer-pair calls; any [trajectory](../../docs/trajectory.md) expansion (new targets, richer C ABIs, `Float` operations, filesystem, network, concurrency) must land in `stage0` alongside Core.

## Constraints

- **No hosted-LLVM investment:** Do not add features, fixes, or parity shims to `src/build/llvm.rs` or `LLVM_HOST_MAIN`. Hosted LLVM stays frozen until retired and removed.
- **Core remains semantic truth:** For every admitted program, standalone executables must preserve Core's result value and type rendering, terminal failure point, and observable native call/release order ([AD-0018](../decisions/AD-0018-standalone-llvm-builds.md)).
- **No Rust runtime in standalone binaries:** Standalone outputs must continue to link without Rust crates or embedded Core images ([DN-0072](DN-0072-stage-0-native-executable-requirements.md)).
- **Closed-world vs. interactive separation:** The evaluator path (`ash run` and `--backend evaluator`) remains the reference for interactive execution, compiler-syntax host callbacks, and JSON/localized compiler diagnostics unless explicitly brought into standalone.
- **`__ash_` namespace reservation:** All Ash runtime internal symbols use the `__ash_` name prefix. User foreign declarations with a resolved C symbol name starting with `__ash_` are rejected at link preparation. This prevents collisions with current and future runtime helpers without a per-symbol exclusion list. The existing `__ash_s0_*` convention across C helpers (`integer.c`, `packed.c`, `machine.c`, `render_path.c`) is already consistent with this reservation; the [native_symbols.rs](../../src/build/stage0/native_symbols.rs) validator must enforce it in place of expanding the per-symbol list.
- **Full runtime diagnostic parity:** Standalone executables must produce the same structured runtime failure output as the evaluator path: localized human-readable messages (en-US and Bulgarian), cleanup/teardown detail, and JSON format (`--format json`). They reuse `PreparedRuntimeMessages`, `Message::runtime_*()`, `Catalogue`, and the embedded FTL bundles in `locales/`. Locale selection follows the same `LC_ALL` / `LC_MESSAGES` / `LANG` environment variable precedence as the CLI. Pre-preparing all messages before execution satisfies the constraint that failure reporting must not allocate or format after the fault point.

## Candidate directions

### 1. Retire `BuildBackend::Llvm` cleanly

Remove `--backend llvm`, `BuildBackend::Llvm`, `src/build/llvm.rs`, `FixedHandler` linkage plumbing in [host.rs](../../src/build/host.rs), and `LLVM_HOST_MAIN` in [emit.rs](../../src/build/emit.rs). Port any coverage in [program_build_llvm.rs](../../tests/program_build_llvm.rs) not already covered by `stage0` probes to `--backend standalone` (or delete hosted-only internal invariants such as `LlvmRuntime` `%step` hooks in [machine.rs](../../src/eval/machine.rs) once no caller uses them).

### 2. Generalize deferred schemes and observation in `stage0`

- **Non-closure `TypeAbstraction`s:** Compare two representations in `stage0`:
  - *Boxed/tagged universal thunk:* represent a deferred `TypeAbstraction` of any `Repr` as a tagged thunk slot or 1-word handle whose `Invoke::Instantiate` evaluates the recipe once and unboxes/recovers the `Repr` result. This preserves zero-overhead `direct_scheme` for functions and constructors while lifting the `Repr::Closure` check in [scheme.rs](../../src/build/stage0/lower/scheme.rs).
  - *Value-only specialization:* if source Ash continues to restrict `TypeAbstraction` bodies to functions/adapters, document the `Repr::Closure` precondition at Core lowering instead of adding runtime thunking for non-closures.
- **Observer coverage and memoization:** Add `Type::Forall` handling in `schedule_display` (`DisplayForm::Function` when `scheme_body` is a function, or generic observer handling otherwise), unwrap arbitrary `TypeAbstraction` chains in [recursive.rs](../../src/build/stage0/lower/recursive.rs), and memoize specialized higher-kinded observer instantiations in [observe.rs](../../src/build/stage0/lower/observe.rs) to prevent preparation-budget exhaustion on recursive HKT types.

### 3. Align resource accounting and failure reporting

- **Runtime work and control bounds:** Define explicit production defaults for `runtime_work` and `@__ash_s0_control_limit_value` instead of `u64::MAX` / `-1`, or expose build/runtime configuration that matches Core's failure semantics (`runtime.work-budget-exhausted`, `runtime.capacity-exhausted`, `runtime.storage-reservation-failed`, `runtime.heap-capacity`).
- **Diagnostics implementation:** Standalone executables embed the same `locales/en-US.ftl` and `locales/bg.ftl` FTL bundles as the CLI. At startup, before execution begins, they run `PreparedRuntimeMessages::new(catalogue)` using the same `LC_ALL` / `LC_MESSAGES` / `LANG` locale-selection logic, then call `write_runtime_diagnostic()` / `write_runtime_report()` on failure. The [observe.rs](../../src/build/stage0/llvm/observe.rs) failure-emission path must be replaced with this logic; the current bare `runtime.*` reason code output on `stderr` does not meet the parity constraint.

### 4. Reserve `__ash_` as the runtime symbol namespace

Replace the per-symbol exclusion list in [native_symbols.rs](../../src/build/stage0/native_symbols.rs) with a prefix rule: reject any user foreign declaration whose resolved C symbol name starts with `__ash_`. Retain the existing rejections for `main` and `_start`. All C helpers already use `__ash_s0_*` names, so no helper renames are required. The `validate_imports` function shrinks to two checks (prefix and reserved entry-point names) and no longer needs to enumerate libc symbol signatures.

### 5. Add a standalone post-Core IR validator and gate new Core features on `stage0`

Implement a dedicated verifier over `stage0::ir::Program` checking block termination, SSA dominance, register-type agreement, layout/tag refinements on `Field` reads, and valid tail transfers before `llvm::emit` runs. Require every new Core feature, ABI extension, or target added on the [trajectory](../../docs/trajectory.md) to ship with `stage0` lowering and differential checks against Core in `standalone_matches_core_on_the_valid_corpus` ([corpus.rs](../../tests/corpus.rs)).

## Evidence and experiments

- **Retirement readiness check:** Audit [program_build_llvm.rs](../../tests/program_build_llvm.rs), [foreign_pointer_pair.rs](../../tests/foreign_pointer_pair.rs), [program_build_native.rs](../../tests/program_build_native.rs), and [machine_numerics.rs](../../tests/machine_numerics.rs) to verify every test case on `--backend llvm` has an equivalent `--backend standalone` test before removing `src/build/llvm.rs`.
- **Non-closure `TypeAbstraction` probe:** Construct a validated Effect Core test with `TypeAbstraction` over a `Tuple` and a `Nominal` value, confirm Core evaluation succeeds, and verify a candidate `stage0` representation matches Core on value, type display, and injected work/storage refusals.
- **Recursive HKT observer benchmark:** Measure preparation work and emitted IR size on deeply nested expanding higher-kinded data with and without observer-specialization memoization.
- **Post-Core IR validator check:** Mutate lowered `ir::Program` graphs (missing dominance, mismatched block-parameter `Ty`, untagged `Field` access) and verify the IR verifier rejects them before `llvm::emit`.

## Open questions

1. Which non-Core capabilities of `LlvmRuntime` (if any) still depend on `src/build/llvm.rs` tests, or can `LlvmRuntime` and its `%step` dispatcher in [machine.rs](../../src/eval/machine.rs) be deleted together with `BuildBackend::Llvm`?
2. Should standalone executables expose configurable `runtime_work` / control-stack bounds (or CLI flags), or should they remain unbounded by default in release binaries while retaining failure paths?
3. Will source Ash add polymorphic non-function bindings (requiring non-closure `deferred_scheme`), or should Effect Core restrict `TypeAbstraction` or require thunking for all `Repr`s?
