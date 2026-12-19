# Stage-1 Compiler Layout, Scaffolding, and Agent Maintenance Guide

This guide documents the Stage-1 (`ash`-in-`ash`) workspace layout, scaffolding
contracts, and practical maintenance rules for human contributors and coding
agents. Language semantics remain governed exclusively by
[`spec/`](../../spec/README.md); non-language architecture is governed by
[AD-0023](../decisions/AD-0023-stage-0-baseline-and-cli-services.md) and
[AD-0024](../decisions/AD-0024-stage-1-workspace-layout-and-scaffolding.md).

## 1. Authority boundaries

Keep three authorities distinct when implementing or repairing Stage-1:

1. **Normative language truth (`spec/`)** — `spec/` defines what Ash accepts,
   rejects, and evaluates. Never infer a language rule from a Stage-0
   implementation quirk when `spec/` states otherwise; if Stage-0 diverges from
   `spec/`, file or fix a Stage-0 bug (`0.1.x`) instead of copying the bug into
   Stage-1.
2. **Frozen Stage-0 baseline (`src/`, `0.1.x`)** — Per
   [AD-0023](../decisions/AD-0023-stage-0-baseline-and-cli-services.md), the
   Rust Stage-0 compiler and `ash-diff` oracle are frozen at `0.1.x` for
   Stage-1 development. Only bug fixes land in Stage-0, and they increment the
   patch version and refresh the installed prefix via
   `cargo xtask install-stage0`.
3. **Stage-1 implementation (`stage1/`)** — Written in Ash against `@std` and
   checked against Stage-0 through `ash-diff compare <lex|parse|run>`.

## 2. Workspace layout and `Ash.toml` contract

Stage-1 lives under `stage1/` at the repository root:

```text
stage1/
├── Ash.toml                 # Zero-dependency manifest parsed by Stage-0 `ash`
├── README.md                # Quick-reference build and test commands
├── native/
│   └── stage1_host.c        # Minimal C host shim (`ash_stage1_exit`)
├── scripts/
│   ├── build.sh             # Compiles POSIX + host archive and runs `ash build`
│   └── ash1                 # CLI launcher forwarding `$@` to `build/ash1`
├── src/
│   ├── main.ash             # Thin POSIX entrypoint (only module touching `@cabi` or FFI)
│   ├── cli.ash              # Pure effect-polymorphic CLI (`@std.sys.{env,fs,io}`)
│   ├── diff_json.ash        # `ash-diff` schema v1 JSON serializer
│   ├── source.ash           # Shared `ByteSpan` representation
│   └── lex/                 # Stage 1: lexical analysis
│       ├── token.ash
│       └── lexer.ash
├── tests/                   # Pure in-memory Ash test entries (`ash test`)
│   └── lexer_smoke.ash
└── build/                   # Git-ignored build artifacts (`libstage1_posix.a`, `ash1`)
```

### Root bindings in `stage1/Ash.toml`

- `@stage1` → `stage1/src`: all internal compiler modules import each other via
  `@stage1.<stage>.<module>` (for example, `@stage1.lex.lexer`).
- `@std` → `"@toolchain"`: resolves to `<prefix>/lib/ash/std` next to the
  installed `ash` binary (`ash doctor` verifies this root). Pass
  `--root std=libraries/std` on the CLI only when testing an uninstalled debug
  binary.
- `@cabi` → `../libraries/cabi/linux-x64`: imported **only** by
  `stage1/src/main.ash` to wire `@std.sys.{env,fs,io,process}` to POSIX.

### Pure-core vs POSIX-shell separation

Keep every compiler stage (`lex`, `parse`, `resolve`, `types`, `core`, `eval`,
`emit`) and CLI logic (`cli.ash`, `diff_json.ash`) free of `foreign library`
declarations and `@cabi` imports:

- Pure compiler stages take `Bytes`, `String`, or AST/Core values and return
  ordinary Ash data.
- I/O-performing CLI steps use `@std.sys.{fs,io,env,process}` effect
  interfaces so `stage1/tests/*.ash` can run them in memory via `ash test`
  with deterministic `MemFs`/`MemIo`/`MemEnv` handlers and zero native linking.
- Only `stage1/src/main.ash` binds POSIX handlers (`@cabi.posix_sys`) and
  `Stage1Host.HostExit`.

### Why `stage1/native/stage1_host.c` and `stage1/scripts/ash1` exist

Two frozen Stage-0 standalone runtime behaviors sit at the CLI boundary:

1. **Trailing result print and exit code (`stage1_host.c`)**: Compiled Stage-0
   executables print `<value> : <Type>` (such as `() : Unit`) to stdout when
   `main` returns normally. `ash-diff compare` parses the entire stdout of the
   candidate as one JSON value, and CLI callers expect real POSIX exit codes.
   `stage1_host.c` provides `ash_stage1_exit(int32_t code)`, called at the end
   of `main.ash` after flushing output via `Io.write_stdout` /
   `Io.write_stderr`.
2. **Positional `argv` rejection (`stage1/scripts/ash1`)**: Stage-0's generated
   standalone runtime (`src/build/stage0/runtime.c`) parses `argv` itself and
   rejects positional arguments with `invocation.usage`. `stage1/scripts/ash1`
   forwards `$@` via `ASH1_ARGC` and `ASH1_ARG_1`..`ASH1_ARG_N` (supporting
   arbitrary multi-argument invocations such as `parse <file> --tree` and
   `run <file> --root name=path ...`), while `cli.ash` (`resolve_argv`) falls
   back to `Env.args ()` when `ASH1_ARGC` is unset. This keeps Stage-0 frozen
   until Stage-1 compiles itself with its own runtime.

## 3. Authoring and verification workflow for agents

### Pre-flight check

Before starting a Stage-1 task, confirm the pinned Stage-0 toolchain is healthy:

```bash
ash doctor
```

If `ash doctor` reports a version mismatch or missing `@std`, rebuild and
reinstall Stage-0 with `cargo xtask install-stage0`.

### Fast inner loop (no native build)

1. Author modules skeleton-first using `ash mcp` (`check_skeleton`,
   `inspect_hole`, `check_candidates`, `run_spec_test`) when available, or
   iterate directly with `ash check`.
2. Typecheck under strict assumption admission:
   ```bash
   ash check --manifest stage1/Ash.toml --deny-assumed
   ```
3. Encode invariants as `law` + compile-time `prove` declarations (preferring
   `match` bodies on finite total helpers so Stage-0's static prover discharges
   them under `--deny-assumed`), `run_spec_test` property manifests for
   nonrecursive domains, and seeded pure-Ash property tests in `stage1/tests/`
   for recursive AST/type/Core invariants and transforms.
4. Run focused pure in-memory entries while iterating:
   ```bash
   ash test --manifest stage1/Ash.toml --deny-assumed stage1/tests/lexer_smoke.ash
   ```
   For final verification, run the complete registered expected-result suite once:
   ```bash
   python3 stage1/scripts/test.py
   ```
   The script supplies strict assumption admission and checks that every entry
   returns `true`. Do not repeat the full suite with `ash test --manifest`.
5. Check four-space Ash layout:
   ```bash
   python3 tools/ash_indent.py --check stage1/src/*.ash stage1/src/lex/*.ash stage1/tests/*.ash
   ```

### Differential verification loop

1. Build the standalone native binary:
   ```bash
   python3 stage1/scripts/resource_accounting.py ./stage1/scripts/build.sh
   ```
2. Run a fast smoke diff first (`--limit 20`), then the full corpus:
   ```bash
   python3 stage1/scripts/resource_accounting.py ash-diff compare lex --manifest tests/stage1-diff/manifest.json --candidate stage1/scripts/ash1 --limit 20
   python3 stage1/scripts/resource_accounting.py ash-diff compare lex --manifest tests/stage1-diff/manifest.json --candidate stage1/scripts/ash1
   ```
3. Inspect a single failing file directly against the oracle:
   ```bash
   diff -u \
     <(ash-diff oracle lex path/to/file.ash | jq -S .) \
     <(./stage1/scripts/ash1 lex path/to/file.ash | jq -S .)
   ```

The [Stage-1 run coverage record](../trajectory.md#stage-1-run-coverage)
tracks the retained corpus results and feature gaps. After building, run the
focused native checks for changes to source admission, effects, or evaluation.

```bash
python3 stage1/scripts/test_run_parity.py --oracle ash-diff
python3 stage1/scripts/test_effects.py
```

For source-facing diagnostics, use
`stage1/scripts/ash1 run --message-format human FILE`. The default `run`
format is the [differential JSON schema](../tools/differential-testing.md#run).
Verify human messages separately from JSON reason codes and primary spans.

The Stage-1 `run` launcher allows 20,000,000 evaluator steps. The
[Tier-3 SHA-256 workload](../tasks/TASK-0108-stage-1-u32-for-sha256.md#progress)
used 19,198,543 steps in the measured native replay. Explicit evaluator
budgets used by in-memory tests still apply.

### Resource accounting

The fixture suite and focused native run and effect suites write one JSONL
resource log per invocation under `stage1/build/verification-resources/`.
The header records host, accounting helper and tool identity, including
executable hashes and the reported Stage-0 version when available. Each process
record contains its command, fixture path and hash, wall time, CPU time, peak
RSS in KiB, process exit status, available compiler or fixture status and
diagnostic reasons. A start record identifies the active fixture if a
termination prevents collecting a process result.
Explicit fixture work limits and compiler-reported revision identifiers are
recorded when available.
Linux `wait4` supplies CPU and peak RSS for the measured process and reaped
children. The RSS value is a per-process maximum and does not measure concurrent
process-tree memory. A fixture's time includes compiler admission and execution.

The pinned Stage-0 fixture report and the Stage-1 `run` wire response do not
expose consumed evaluator work. The logs therefore contain the available
configured fixture limit and reported exhaustion status. Consumed work is `null`
until the tool interfaces expose it.

Run `python3 stage1/scripts/test_resource_accounting.py` to check the accounting
helper itself. Use `python3 stage1/scripts/resource_accounting.py COMMAND [ARG ...]`
to record whole-command measurements for the native build or differential corpus
runs.
The generic wrapper forwards the command's output and status and records the
launched executable and ambient default compiler identities. The command
arguments identify any overridden tools or input paths. Missing host counters are
`null`. Failure to write an accounting record leaves verification running with
its existing checks. Follow the [resource accounting policy](verification.md#resource-accounting)
when using these measurements to decide where optimization is warranted.

## 4. Stage-0 compiler limits and authoring gotchas

Agents maintaining Stage-1 will save significant time by respecting these
verified Stage-0 constraints:

1. **Nested `match` depth limit (`internal.resource.structural-depth`)**
   - Stage-0 enforces `STRUCTURAL_DEPTH_LIMIT = 128` with
     `MATCH_STRUCTURAL_WEIGHT = 32` and `PATTERN_STRUCTURAL_WEIGHT = 8`
     (`src/parser/mod.rs`).
   - Nesting **4 or more `match` expressions** inside one function hits the
     limit immediately (`4 × 32 = 128`).
   - **Rule:** Keep `match` nesting to **at most 3 levels** per function. Split
     multi-way dispatch ladders into shallow helper functions.

2. **Pattern coverage work limit (`internal.resource.coverage`)**
   - Combining a large sum type (such as 59-constructor `TokenKind`) inside a
     tuple pattern (`match (flag, kind) { ... }`) or destructuring nested ADTs
     inside a tuple parameter (`fn (bb, Token(kind, ByteSpan(s, e)))`) can
     exhaust Stage-0's pattern usefulness budget.
   - **Rule:** Destructure one ADT layer per `let` binding, and extract small
     predicate helpers (`is_colon : TokenKind -> Bool`) instead of matching
     tuples that contain large sum types.

3. **Single-line effect rows**
   - Braces `{ ... }` establish a block-like lexical context that emits
     `LineEnd` tokens. Writing a multi-line effect row (`! {\n  A,\n  B\n}`)
     fails to parse.
   - **Rule:** Keep `! { ... }` effect rows on one logical line.

4. **JSON string escaping for UTF-8 and control bytes**
   - `@std.text.builder.push_ascii_byte` drops bytes `>= 128`, and
     `@std.codec.json.stringify` currently relies on `push_ascii_byte` and does
     not escape `\0` (`0x00`).
   - **Rule:** In `stage1/src/diff_json.ash`, build JSON directly with
     `@std.bytes.builder.BytesBuilder` so multi-byte UTF-8 sequences pass
     through unchanged and all ASCII control bytes `0x00..=0x1F` serialize as
     RFC 8259 escapes (`\b`, `\f`, `\n`, `\r`, `\t`, `\u00XX`).

5. **Chunked byte output instead of giant `BytesBuilder.to_bytes`**
   - `@std.bytes.builder.to_bytes` currently materializes via byte-by-byte
     `B.append_byte`, which is $O(N^2)$ in total output size.
   - **Rule:** For large outputs (JSON token/CST streams, IR, emitted code),
     materialize small per-item chunks into `List<Bytes>` and stream them via
     `Io.write_stdout` / `Fs.write_file` to keep runtime $O(N)$.

6. **Strict assumption admission (`--deny-assumed`)**
   - Always pass `--deny-assumed` to `ash check`, `ash test`, and `ash build`
     for Stage-1. Do not introduce `unsafe assume` in compiler code.

7. **Keep `stage1/build/` out of Git**
   - `stage1/build/` is listed in `.gitignore`. Never commit `.o`, `.a`, or
     compiled `ash1` binaries.

## 5. Extending Stage-1 to the next pipeline stage

When adding `parse`, `resolve`, `types`, `core`, `eval`, or `emit`:

1. Create one subdirectory under `stage1/src/<stage>/` with a focused data-type
   module (e.g., `cst.ash`) and pass module (e.g., `parser.ash`).
2. Add pure unit tests, algebraic `law`/`prove` obligations for finite total
   helpers, and seeded property tests for recursive data or transforms under
   `stage1/tests/`, registering them in `stage1/Ash.toml` under `[test].entries`.
3. Extend `stage1/src/diff_json.ash` and `stage1/src/cli.ash` with the new
   `ash-diff` subcommand (`parse`, then `run`) matching the schema in
   [differential-testing.md](../tools/differential-testing.md).
4. Keep `stage1/src/main.ash` thin — add only effect wiring, never compiler
   logic.
5. Verify with `ash check`, `ash test`, `./stage1/scripts/build.sh`, and
   `ash-diff compare <stage>` across the full corpus before opening a PR.

## 6. Self-hosting bootstrap (`ash1` → `ash2` → `ash3`)

Stage-1 compiles itself with its standalone LLVM IR backend (`ash1 build`) and
achieves bit-for-bit convergence between `ash2` and `ash3`:

1. Build Stage-0-hosted `ash1` and `libstage1_posix.a`:
   ```bash
   ./stage1/scripts/build.sh
   ```
2. Run the repeatable bootstrap and convergence check:
   ```bash
   python3 stage1/scripts/bootstrap.py
   ```
   This builds `stage1/build/ash2` with `stage1/scripts/ash1`, builds
   `stage1/build/ash3` directly with `stage1/build/ash2` (no `ASH1_ARGC`
   wrapper), verifies `sha256(ash2) == sha256(ash3)`, and runs
   `./stage1/build/ash2 check --manifest stage1/Ash.toml --deny-assumed`.
   All timings and peak RSS are recorded via `resource_accounting.py` under
   `stage1/build/verification-resources/`.
3. Invoke `stage1/build/ash2` (or `ash3`) directly without the `ASH1_ARGC`
   launcher:
   ```bash
   ./stage1/build/ash2 check --manifest stage1/Ash.toml --deny-assumed
   ./stage1/build/ash2 build --manifest stage1/Ash.toml --deny-assumed -o stage1/build/ash3
   ```
   `@toolchain` std discovery probes `ASH_STD_ROOT` first and falls back to
   `$HOME/.local/share/ash/stage0/lib/ash/std`.
4. Differential parity suites accept `ASH1_BIN` to target `stage1/build/ash2`
   directly:
   ```bash
   ASH1_BIN=stage1/build/ash2 python3 stage1/scripts/test_check.py
   ASH1_BIN=stage1/build/ash2 python3 stage1/scripts/test_build.py
   ASH1_BIN=stage1/build/ash2 python3 stage1/scripts/test_run_parity.py
   ASH1_BIN=stage1/build/ash2 python3 stage1/scripts/test_effects.py
   ```

Measured bootstrap receipts (Linux x86-64, 23 GiB RAM, `bootstrap-rynnltlj.jsonl`):
- `ash1 -> ash2`: `72.58s` wall, `16,879,552 KiB` peak RSS (vs `13.5 MB` binary for Stage-0-built `ash1`).
- `ash2 -> ash3`: `132.20s` wall, `1,701,004 KiB` peak RSS.
- `ash2-self-check`: `66.83s` wall, `936,768 KiB` peak RSS.
- Convergence: `sha256(ash2) == sha256(ash3) == 8639154afe827673bb2cdecbd7302aaef1f82512c31acaafd66ee0bd36522e89`.

> **Temporary bootstrap GC note:** `stage1/native/ash1_rt.c` currently
> includes a small zero-dependency conservative mark-and-sweep collector with
> binary-searched slab indices solely so Stage-1's bootstrap binaries can
> self-host within host RAM (without it, `ash2` allocated 16.96 GB on
> `lexer_smoke.ash` alone due to unboxed-tuple call arguments). This is **not**
> Ash's memory model: long-term Ash uses lexically scoped regions/arenas, with
> GC and reference counting strictly opt-in.

> **Known `int64_t` runtime limitation:** `ash1_rt.c` currently stores `Int` as
> 64-bit signed `int64_t` rather than arbitrary-precision integers. On
> `tests/stage1-diff/syntax.json`, 156/157 cases match; the single divergence
> (`entry_acceptance_host_ops`) passes `18446744073709551616000000000000000000`
> (`2^64 * 10^18`), which wraps to `0` modulo `2^64` in `ash2`.
