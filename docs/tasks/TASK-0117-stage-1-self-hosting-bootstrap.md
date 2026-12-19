# TASK-0117: Stage-1 self-hosting bootstrap

- ID: `TASK-0117`
- Status: done
- Related: [AD-0018](../decisions/AD-0018-standalone-llvm-builds.md),
  [AD-0023](../decisions/AD-0023-stage-0-baseline-and-cli-services.md),
  [AD-0024](../decisions/AD-0024-stage-1-workspace-layout-and-scaffolding.md),
  [TASK-0114](TASK-0114-stage-1-manifests-check-and-foreign-foundations.md),
  [TASK-0115](TASK-0115-stage-1-propositions-laws-contracts-and-trust-audit.md),
  [TASK-0116](TASK-0116-stage-1-standalone-native-codegen-backend.md)

> This task organizes work. It does not define Ash semantics.

## Dependencies

Depends on [TASK-0114](TASK-0114-stage-1-manifests-check-and-foreign-foundations.md),
[TASK-0115](TASK-0115-stage-1-propositions-laws-contracts-and-trust-audit.md),
and [TASK-0116](TASK-0116-stage-1-standalone-native-codegen-backend.md) (all complete on `main` as of `39aca565`).

Current verified baseline on `main`:
- `stage1/scripts/build.sh` builds Stage-0-compiled `stage1/build/ash1` (invoked via `stage1/scripts/ash1` wrapper for `ASH1_ARGC` forwarding).
- `ash1 check --manifest stage1/Ash.toml --deny-assumed` passes on the entire Stage-1 codebase.
- `ash1 build --manifest ... --backend standalone --deny-assumed [-o OUT]` lowers validated Core to LLVM IR (`stage1/src/emit/{ir,lower,driver}.ash`), links with `stage1/native/ash1_rt.c` via `clang-21`/`clang`, and passes 25/25 standalone native differential checks (`stage1/scripts/test_build.py`), including a `@cabi.posix_sys` binary with direct native `argv`, stdout, and exit code without `ASH1_ARGC` or `stage1_host.c`.

## Plan

Execute in four ordered phases, verifying each gate before advancing:

### Phase 1: First self-host build (`ash1` -> `ash2`)

1. Ensure `stage1/build/ash1` and `stage1/build/libstage1_posix.a` are built via `./stage1/scripts/build.sh`.
2. Attempt the first Stage-1-built compiler binary:
   ```sh
   ./stage1/scripts/ash1 build --manifest stage1/Ash.toml --deny-assumed -o stage1/build/ash2
   ```
3. Verify and fix any gaps surfaced on Stage-1's full ~24k-line module graph:
   - **Manifest `[native]` path resolution**: confirm `manifest_native_paths` in `stage1/src/module/manifest.ash` resolves relative entries (`build/libstage1_posix.a`) against `stage1/Ash.toml`'s parent directory (`stage1/`).
   - **Host symbol linkage**: `stage1/native/ash1_rt.c` already provides `ash_stage1_exit` and `ash_stage1_append_file`. Static archive `libstage1_posix.a` avoids pulling in `stage1_host.o`, but if any duplicate-symbol link conflict occurs, either mark those symbols `__attribute__((weak))` in `ash1_rt.c` or link `stage1/build/posix_sys.o` directly for `ash2`/`ash3`.
   - **Stack depth / tail calls**: if `ash2` overflows the default 8 MB C stack when running `ash2 check` or `ash2 build` on `stage1/Ash.toml`, propagate `is_tail` through `lower_match` / `lower_let` in `stage1/src/emit/lower.ash` (and emit `musttail` on tail calls where compatible) so tail-recursive traversals run in O(1) stack.
   - **Memory / peak RSS**: `ash1_rt.c` uses a 4 MB bump arena (`g_arena`) plus `malloc` for growable `AshBytesBuf`. Record peak RSS and wall time with `stage1/scripts/resource_accounting.py`; if `ash1 -> ash2` or `ash2 -> ash3` approaches host RAM limits, trim temporary allocations in `lower.ash` or `ash1_rt.c`.
   - **Direct invocation without `ASH1_ARGC`**: verify `stage1/build/ash2` runs directly (no `stage1/scripts/ash1` wrapper):
     ```sh
     ASH_STD_ROOT="$(dirname "$(dirname "$(readlink -f "$(command -v ash)")")")/lib/ash/std" \
       ./stage1/build/ash2 check --manifest stage1/Ash.toml --deny-assumed
     ```
     Ensure `@toolchain` std discovery works cleanly when `ash2` is invoked directly (via `ASH_STD_ROOT` or fallback probe in `manifest.ash`).

### Phase 2: Second self-host build and convergence (`ash2` -> `ash3`)

1. Build `stage1/build/ash3` using `stage1/build/ash2` directly (no `ASH1_ARGC` wrapper):
   ```sh
   ./stage1/build/ash2 build --manifest stage1/Ash.toml --deny-assumed -o stage1/build/ash3
   ```
2. Verify bootstrap convergence between `ash2` and `ash3`:
   - Compare the emitted LLVM IR (`ash2` building `stage1` vs `ash3` building `stage1`) and/or the compiled native binaries (`sha256sum stage1/build/ash2 stage1/build/ash3` or `ash3` vs `ash4` if `ash1` vs `ash2` differs due to Stage-0 vs Stage-1 host differences).
   - Specifically: `ash2` (built by `ash1`) and `ash3` (built by `ash2`) should produce **byte-identical** LLVM IR for `stage1/Ash.toml` and **byte-identical** ELF binaries (`sha256(ash2) == sha256(ash3)`, or `sha256(ash3) == sha256(ash4)` if any build-path string differs—eliminate any output-path string leakage into emitted IR so `ash2.ll == ash3.ll` and `ash2 == ash3` directly).
   - If helpful for convergence auditing, add an opt-in `--emit-ir` or `--keep-ir` flag (or an `ASH1_KEEP_IR=1` env toggle in `driver.ash` / `main.ash`) while keeping default `ash1 build` clean (removing `<out>.ll` on success).

### Phase 3: Full differential parity on self-hosted `ash2`

Run the entire Stage-1 test and differential corpus directly against `stage1/build/ash2` (without the `ASH1_ARGC` wrapper):
1. `ash-diff compare lex --manifest tests/stage1-diff/manifest.json --candidate stage1/build/ash2` (`767/767`)
2. `ash-diff compare parse --manifest tests/stage1-diff/manifest.json --candidate stage1/build/ash2` (`767/767`)
3. `ash-diff compare parse --tree --manifest tests/stage1-diff/manifest.json --candidate stage1/build/ash2` (`767/767`)
4. `ash-diff compare run --manifest tests/stage1-diff/manifest.json --candidate stage1/build/ash2` (`23/23`)
5. `ash-diff compare run --manifest tests/stage1-diff/syntax.json --candidate stage1/build/ash2` (`157/157`)
6. `stage1/scripts/test_check.py` (42/42), `stage1/scripts/test_build.py` (25/25), `stage1/scripts/test_run_parity.py` (81/81), and `stage1/scripts/test_effects.py` (26/26) — parametrize `ASH1` via environment variable (e.g. `ASH1_BIN=stage1/build/ash2`) so existing scripts can test both `stage1/scripts/ash1` and direct `stage1/build/ash2` without duplicating test code.

### Phase 4: Bootstrap script, documentation, and final gates

1. Add a repeatable `stage1/scripts/bootstrap.py` (or `stage1/scripts/test_bootstrap.py`) that:
   - Uses `stage1/scripts/resource_accounting.py` to record wall time and peak RSS for `ash1 -> ash2`, `ash2 -> ash3`, convergence check (`sha256` comparison), and smoke/parity verification on `ash2`.
   - Leaves Stage-0 `stage1/scripts/build.sh` and `stage1/scripts/ash1` intact for rebuilding `ash1` from frozen Stage-0.
2. Document the self-hosting bootstrap workflow, direct `ash2` invocation (no `ASH1_ARGC` wrapper), and measured resource receipts in [stage-1-guide.md](../project/stage-1-guide.md).
3. Keep Stage-0's hard **1,500,000 `syntax-work`** limit in mind when editing `stage1/src/*.ash`: verify `ash check --manifest stage1/Ash.toml --deny-assumed` and `./stage1/scripts/build.sh` still pass after every change.
4. Run full verification gates and independent review:
   - `python3 tools/ash_indent.py --check` on all modified `.ash` files and `git diff --check`.
   - `python3 stage1/scripts/test.py` (all pure Stage-1 fixtures).
   - `cargo xtask verify` (full workspace gate).
   - Independent code review (`APPROVED` verdict) before marking `TASK-0117` `done` and updating [docs/tasks/README.md](README.md).

## Work

1. Build Stage-1 with Stage-1 (`ash1 build --manifest stage1/Ash.toml --deny-assumed`)
   to produce a self-hosted Stage-2 compiler binary (`ash2`), fixing any
   checking, lowering, runtime, or memory/stack-depth gaps uncovered on
   Stage-1's own sources.
2. Build Stage-3 (`ash3`) from `stage1/Ash.toml` using `ash2`, and verify
   bootstrap convergence (byte-identical emitted IR and binary hash equality
   between `ash2` and `ash3`).
3. Add a repeatable bootstrap verification script under `stage1/scripts/`
   (recording build times and peak RSS via `resource_accounting.py`) and
   document the self-hosting workflow in [stage-1-guide.md](../project/stage-1-guide.md).
4. Retire the `ASH1_ARGC` launcher workaround for self-hosted `ash2`/`ash3`
   binaries while keeping Stage-0 compatibility for building `ash1`.

## Progress

- **Phase 1 (`ash1 -> ash2`) complete**: Optimized `stage1/src/emit/{ir,lower,driver}.ash`
  (reversed-fragment `e5`/`c5` emission, `O(log n)` `int_s`, `O(L)` `push_esc_rev`,
  tail-recursive `rev_app`, direct decimal `parse_int_lit`, `is_tail` propagation
  through `lower_let`/`lower_match_arms`, and compacted `BuildSpec` arg parsing in
  `driver.ash` to stay under Stage-0's 1,500,000 `syntax-work` limit). Built
  `stage1/build/ash2` (2.8 MB, `66.69s`, `19,243,460 KB` peak RSS) and verified
  direct `./stage1/build/ash2 check --manifest stage1/Ash.toml --deny-assumed`
  without `ASH1_ARGC`.
- **Phase 2 (`ash2 -> ash3` convergence) complete**: Added a temporary
  zero-dependency conservative slab mark-sweep GC (with binary-searched slab
  indices and a comment clarifying it is a temporary Stage-1 bootstrap detail,
  not Ash's memory model) plus small-int/`ctor0`/null-env-closure caches to
  `stage1/native/ash1_rt.c`. Added `source_filename = "ash.ll"` to
  `runtime_header_lines` in `stage1/src/emit/ir.ash` so `clang-21`'s `STT_FILE`
  symbol is output-path-independent. Built `stage1/build/ash3` directly with
  `ash2` and verified bit-for-bit binary equality (`bootstrap-rynnltlj.jsonl`):
  - `ash1 -> ash2`: `72.58s`, `16,879,552 KiB` peak RSS
  - `ash2 -> ash3`: `132.20s`, `1,701,004 KiB` peak RSS
  - `ash2-self-check`: `66.83s`, `936,768 KiB` peak RSS
  - `sha256(ash2) == sha256(ash3) == 8639154afe827673bb2cdecbd7302aaef1f82512c31acaafd66ee0bd36522e89`.
- **Phase 3 (full parity on direct `ash2`) complete**: Parametrized `ASH1_BIN`
  (with `.resolve()`) in `test_check.py`, `test_build.py`, `test_run_parity.py`,
  and `test_effects.py` (with `candidate_binary` tracking the overridden binary).
  Results against direct `stage1/build/ash2`:
  - `ash-diff compare lex`: `767/767`
  - `ash-diff compare parse`: `767/767`
  - `ash-diff compare parse --tree`: `767/767`
  - `ash-diff compare run` (curated): `23/23`
  - `ash-diff compare run syntax.json`: `156/157` (see Deviations)
  - `test_check.py`: `42/42`
  - `test_build.py`: `25/25`
  - `test_run_parity.py`: `81/81` (`run-parity-5pz0qg08.jsonl`)
  - `test_effects.py`: `26/26` (`effects-6kpnyb37.jsonl`)
- **Phase 4 (bootstrap script, docs, review fixes, gates) complete**: Added
  `stage1/scripts/bootstrap.py` (checking `stage1/build/ash1` and
  `stage1/build/libstage1_posix.a`), documented the self-hosting bootstrap workflow
  in [stage-1-guide.md](../project/stage-1-guide.md), resolved review findings
  (GC free-list root clearing + `__builtin_unwind_init()` + `-fno-omit-frame-pointer`,
  empty-fragment omission in `IR.lines_to_chunks_acc`, overflow-safe `div10_up`
  plus `IR.int_s` boundary assertions in `emit_llvm.ash`, `cap_in` cleanup in
  `lower.ash`, and `emit_llvm.ash` 40M work-limit fix), and verified **65/65**
  `python3 stage1/scripts/test.py` (`fixtures-dwi9428n.jsonl`).

## Verification

- `ash1` builds `ash2` from `stage1/Ash.toml` under `--deny-assumed`
  (`bootstrap-rynnltlj.jsonl`).
- `ash2` builds `ash3` from `stage1/Ash.toml` under `--deny-assumed` with
  verified Stage-2/Stage-3 bit-for-bit binary convergence
  (`sha256(ash2) == sha256(ash3)`); `source_filename = "ash.ll"` eliminates
  output-path leakage into the ELF `STT_FILE` symbol (`.ll` files are removed on
  success by `invoke_clang_link`).
- `ash2` (invoked directly without `ASH1_ARGC` wrapper) passes the differential
  and regression suites against Stage-0: `767/767` `lex`, `parse`, and
  `parse --tree`; `23/23` curated `run`; `156/157` `syntax.json` (documented
  `int64_t` wrap deviation below); `42/42` `test_check.py`; `25/25`
  `test_build.py`; `81/81` `test_run_parity.py`; `26/26` `test_effects.py`.
- `python3 stage1/scripts/test.py` passes **65/65** under `expected_true.json`
  (`work_limit: 40000000`).
- Stage-0 compatibility preserved (`ash check --manifest stage1/Ash.toml --deny-assumed`
  and `./stage1/scripts/build.sh` pass within Stage-0's 1,500,000 `syntax-work`
  budget).
- Full workspace gate (`cargo xtask verify`) passed (`7 executed, 0 reused, 617.37s`).

## Discoveries

- `ash1` (built by frozen Stage-0) has no `free` symbol—only `malloc`/`calloc`/`realloc`—so every allocation during `ash1` execution is retained for the process lifetime.
- `./stage1/scripts/ash1 check --manifest stage1/Ash.toml --deny-assumed` alone consumes **11.77 GB RSS** (`11,766,484 KB`, `20.86s` wall) on the 23 GiB host.
- `./stage1/scripts/ash1 build --manifest stage1/Ash.toml --deny-assumed -o stage1/build/ash2` reached **20.1 GB RSS** (82.9% RAM) with `stage1/build/ash2.ll` still at 0 bytes and was aborted before OOM thrashing.
- Profiling `ash1 build` (with `clang-21` stubbed out) showed linear **~126 KB RSS per emitted `.ll` line**:
  - `no prelude`: check `7.8 MB`, build `31.9 MB`, `167` lines (`144 KB/line`)
  - `@std.core.option`: check `27.1 MB`, build `193.1 MB`, `1,566` lines (`106 KB/line`)
  - `@std.data.list`: check `75.6 MB`, build `568.0 MB`, `3,682` lines (`134 KB/line`)
  - `@std.text.string` (`t4`): check `141.7 MB`, build `1,021.6 MB`, `6,956` lines (`126 KB/line`)
- Replacing `s3`/`s5` (`@std.text.string.concat`, which copies byte-by-byte via `B.append_byte` + `compare_int`) with reversed-fragment emission (`e5`/`c5`) in `stage1/src/emit/lower.ash` passes `ash check --manifest stage1/Ash.toml --deny-assumed` and `./stage1/scripts/build.sh` (3m14s), reducing `t4` build RSS from **1,021.6 MB → 727.8 MB** (−294 MB, −33% of `build − check`).
- The remaining dominant allocation inside `ash1` lowering is `@std.text.format.int_to_string`, whose `divmod_small_loop` subtracts `10` one step at a time (up to 255 iterations per base-256 limb). In a standalone Stage-0-compiled microbenchmark (`5,000` calls on `100000..104999`):
  - `@std.text.format.int_to_string`: `2.35s`, **878,200 KB**
  - `O(log n)` `div10_up`: `0.29s`, **123,000 KB** (8.1× faster, 7.1× less RSS)
- Stage-0's hard **1,500,000 `syntax-work`** limit spans all 78 modules (34,027 lines) of `stage1/Ash.toml` (`@toolchain` std root is frozen). Adding the pure-Ash `O(log n)` `int_s` helper (~35 lines) in `stage1/src/emit/ir.ash` pushed `ash check --manifest stage1/Ash.toml --deny-assumed` over 1,500,000 `syntax-work`, even after trimming `lower.ash` to 712 lines.

## Deviations

- `tests/stage1-diff/syntax.json` matches **156/157** on `stage1/build/ash2`.
  The single divergence (`entry_acceptance_host_ops`) passes the 126-bit literal
  `18446744073709551616000000000000000000` (`2^64 * 10^18`), which wraps to `0`
  modulo `2^64` in `ash1_rt.c`'s `int64_t` `Int` representation, causing
  `Syntax.capture(input, ...)` to return capture `0` instead of `MissingCapture`.
  Full arbitrary-precision `Int` in the standalone runtime is out of scope for
  this bootstrap task and recorded in [stage-1-guide.md](../project/stage-1-guide.md).
- Added a temporary conservative slab mark-sweep GC to `stage1/native/ash1_rt.c`
  solely to bootstrap `ash2`/`ash3` within the 23 GiB host RAM; this is
  explicitly documented as temporary and not Ash's memory model (regions/arenas
  with opt-in GC/RC).
- Non-entry `alloca ptr` in `lower_let` / `CExprMatch` is left as a non-blocking
  follow-up (single-level matches already optimize cleanly under `clang-21 -O1`).
