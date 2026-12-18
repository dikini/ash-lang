# TASK-0116: Stage-1 standalone native codegen backend (`stage1/src/emit/`)

- ID: `TASK-0116`
- Status: done
- Related: [AD-0007](../decisions/AD-0007-typed-core-dialects.md),
  [AD-0018](../decisions/AD-0018-standalone-llvm-builds.md),
  [AD-0024](../decisions/AD-0024-stage-1-workspace-layout-and-scaffolding.md),
  [TASK-0115](TASK-0115-stage-1-propositions-laws-contracts-and-trust-audit.md)

> This task organizes work. It does not define Ash semantics.

## Dependencies

Depends on [TASK-0114](TASK-0114-stage-1-manifests-check-and-foreign-foundations.md)
and [TASK-0115](TASK-0115-stage-1-propositions-laws-contracts-and-trust-audit.md).
Follow [AD-0018](../decisions/AD-0018-standalone-llvm-builds.md) and
[AD-0024](../decisions/AD-0024-stage-1-workspace-layout-and-scaffolding.md)
(keep `stage1/src/emit/` pure; invoke `clang`/`opt`/`ar` only through
`@std.sys.process`).

## Work

1. Create `stage1/src/emit/` with a pure Core-to-LLVM-IR (or C/LLVM) lowering
   pipeline and minimal standalone runtime support covering:
   - Ordinary managed values, constructors, tuples, recursive closures,
     `Int`, `Bool`, `Unit`, `Bytes`, `String`, and machine scalars (`I32`,
     `U32`, `USize`, `ISize`, `Address`).
   - Polymorphic and scoped lexical interface evidence, and interface-backed
     effect handlers lowered to Core.
   - `foreign library` symbol calls (C-scalar, `Address`, readonly `Bytes`,
     and `Bytes` slice results) with external static/shared native library
     linkage (`--native-lib`).
2. Add the `build` subcommand to `stage1/src/cli.ash`
   (`ash1 build [--manifest PATH] [--backend standalone] [--deny-assumed] [--native-lib ...] [-o OUT] [FILE]`)
   invoking the host LLVM/C toolchain via `@std.sys.process`.
3. Provide native `argv` and process exit-code handling in Stage-1's standalone
   runtime so executables built by Stage-1 do not require the Stage-0
   `ASH1_ARGC` wrapper or `stage1_host.c` exit shim.

## Progress

- Implemented Stage-1's pure Core-to-LLVM-IR standalone native backend, C11
  standalone runtime, and `ash1 build` CLI:
  - Pure LLVM IR builder and C-ABI mapper ([stage1/src/emit/ir.ash](../../stage1/src/emit/ir.ash)):
    implemented `CAbiTy`/`CAbiClass` (with two compile-time `law`/`prove`
    obligations), deterministic constructor tag packing (`pack_ctor_tag`),
    symbol mangling, LLVM byte-string escaping, and runtime declarations.
  - Pure Core-to-LLVM-IR lowering ([stage1/src/emit/lower.ash](../../stage1/src/emit/lower.ash)):
    implemented free-variable closure conversion (`@ash_lam_*`), `let rec`
    cell knot-tying, pattern matching (`CPatWildcard`, `CPatVar`, `CPatUnit`,
    `CPatBool`, `CPatTuple`, `CPatConstructor`), infix primitives (`+`, `*`, `/`,
    `==`, `|>`), `OpForeignRequest` C-ABI marshaling preserving exact machine
    scalar nominal kinds, entry-module `main` selection (`entry_mid`), and
    `AshCtorMeta` emission (including newtype unboxing metadata).
  - Pure effect-polymorphic build driver ([stage1/src/emit/driver.ash](../../stage1/src/emit/driver.ash)):
    implemented `ash1 build` CLI argument parsing (`--manifest`, `--root`,
    `--backend standalone`, `--deny-assumed`, `--native-lib`/`--native-static`/`--native-shared`,
    `-o`/`--output`), manifest `[build].output` / `[native]` resolution
    ([stage1/src/module/manifest.ash](../../stage1/src/module/manifest.ash)),
    `clang-21`/`clang` invocation via `@std.sys.process`, and temporary `.ll`
    cleanup on link success.
  - Standalone C11 runtime ([stage1/native/ash1_rt.c](../../stage1/native/ash1_rt.c)):
    implemented a 4 MB bump arena allocator, persistent-safe growable `Bytes`,
    RFC 3629 UTF-8 validation, all `@builtin.{integer,bytes,string,foreign,machine}`
    operations (including `setjmp`/`longjmp` `M.i32_handle`), Stage-0-matching
    `<value> : <Type>` formatting, native `argv` capture, `ash_stage1_exit`,
    and streaming IR file append (`ash_stage1_append_file`, also added to
    [stage1/native/stage1_host.c](../../stage1/native/stage1_host.c)).
  - CLI & POSIX wiring ([stage1/src/cli.ash](../../stage1/src/cli.ash),
    [stage1/src/main.ash](../../stage1/src/main.ash)): added `CmdBuild` and
    streaming LLVM IR file output (`write_ir_streaming`) to avoid Stage-0's
    quadratic `BytesBuilder.to_bytes` allocation on large IR files.
  - Independent review returned `APPROVED` after addressing all 4 blocking and
    4 non-blocking findings.

## Verification

- `clang-21 -std=c11 -O2 -Wall -Wextra -Werror -c stage1/native/ash1_rt.c`: PASS (0 warnings).
- `ash check --manifest stage1/Ash.toml --deny-assumed`: PASS.
- `ash test --manifest stage1/Ash.toml stage1/tests/emit_llvm.ash`: PASS (1/1).
- `stage1/scripts/build.sh` (`command-j9l75pfr.jsonl`): PASS (`stage1/build/ash1`).
- `python3 stage1/scripts/test_build.py` (`build-xmfhn5to.jsonl`): **25/25 PASS**
  (all 23 curated run cases in `tests/stage1-diff/manifest.json` including
  `std-tier1`..`std-tier4`, `interface-effects`, `continuation-control`,
  `generic-capture`, `amb`, `backtracking-graph`, `recursion-schemes`, `stm`,
  `std-search`, `checked-i32`, `nominal-observation`; plus native `@cabi.posix_sys`
  `argv`/stdout/`exit=42` probe without `ASH1_ARGC` or `stage1_host.c`, and
  `ash1 build --deny-assumed` rejection).
- `python3 stage1/scripts/test_check.py` (`check-tl60kbmc.jsonl`): **42/42 PASS**
  (including `ash1 check --manifest stage1/Ash.toml --deny-assumed`).
- `python3 stage1/scripts/test_run_parity.py` (`run-parity-0yzns9ey.jsonl`): **81/81 PASS**.
- `python3 stage1/scripts/test_effects.py` (`effects-1ew2jylc.jsonl`): **26/26 PASS**.
- `ash-diff` corpora: **767/767** lex, **767/767** parse, **767/767** parse `--tree`,
  **23/23** run, **157/157** syntax run.
- `python3 tools/ash_indent.py --check`, `git diff --check`, and
  `cargo xtask verify --step documentation`: PASS.

## Discoveries

- Stage-0's `BytesBuilder.to_bytes` calls `B.append_byte` per byte, which copies
  the accumulated buffer on each byte (`O(n^2)` on ~200 KB LLVM IR files,
  spiking to 19.7 GB on `std-tier2`). Streaming chunked IR via
  `ash_stage1_append_file` eliminated the spike completely (all 25 native builds
  finish in 35s).
- Keeping `stage1/src/cli.ash` decoupled from `@stage1.emit.driver` (passing raw
  `CmdBuild(List<String>)` to `main.ash`) and compacting `lower.ash` kept the
  full Stage-1 workspace comfortably under Stage-0's 1,500,000 `syntax-work`
  compilation limit.

## Deviations

- Non-ASCII Unicode control-character escaping in `ash1_rt.c`'s
  `print_escaped_string` and 2-tuple `(Address, Address)` foreign return
  marshaling remain minor follow-ups outside the Stage-1 bootstrap surface.
