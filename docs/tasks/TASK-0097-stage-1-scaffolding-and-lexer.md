# TASK-0097: Stage-1 workspace scaffolding, documentation, and lexer milestone

- ID: `TASK-0097`
- Status: completed
- Related: [AD-0024](../decisions/AD-0024-stage-1-workspace-layout-and-scaffolding.md),
  [AD-0023](../decisions/AD-0023-stage-0-baseline-and-cli-services.md),
  [Stage-1 guide](../project/stage-1-guide.md),
  [Differential testing](../tools/differential-testing.md),
  [Lexical structure](../../spec/lexical-structure.md)

> This task organizes work. It does not define Ash semantics.

## Dependencies

- Pinned Stage-0 `0.1.x` toolchain installed and healthy (`ash doctor` reports
  `status: ready`, per [AD-0023](../decisions/AD-0023-stage-0-baseline-and-cli-services.md)).
- `@std` Tiers 1–4 and Linux x86-64 POSIX adapter in `libraries/cabi/linux-x64/`.

## Work

1. Establish the Stage-1 workspace layout and `stage1/Ash.toml` manifest
   ([AD-0024](../decisions/AD-0024-stage-1-workspace-layout-and-scaffolding.md)).
2. Implement the pure Stage-1 lexer (`stage1/src/source.ash`,
   `stage1/src/lex/token.ash`, `stage1/src/lex/lexer.ash`), `ash-diff` schema
   v1 JSON encoder (`stage1/src/diff_json.ash`), effect-polymorphic CLI
   (`stage1/src/cli.ash`), and thin POSIX host entrypoint (`stage1/src/main.ash`,
   `stage1/native/stage1_host.c`, `stage1/scripts/{build.sh,ash1}`).
3. Add pure in-memory smoke tests (`stage1/tests/lexer_smoke.ash`) runnable via
   `ash test --manifest stage1/Ash.toml --deny-assumed`.
4. Document the Stage-1 layout, scaffolding contracts, and agent maintenance
   guidance in `stage1/README.md`, `docs/project/stage-1-guide.md`, and
   `AD-0024`.
5. Verify the Stage-1 lexer against `ash-diff compare lex` across the full
   repository corpus (`tests/stage1-diff/manifest.json`).

## Progress

- Recorded [AD-0024](../decisions/AD-0024-stage-1-workspace-layout-and-scaffolding.md)
  and updated `docs/decisions/README.md`.
- Created `stage1/` workspace, `stage1/Ash.toml`, `stage1/README.md`,
  `stage1/native/stage1_host.c`, `stage1/scripts/build.sh`,
  `stage1/scripts/ash1`, and added `/stage1/build/` to `.gitignore`.
- Implemented `source.ash`, `lex/token.ash`, `lex/lexer.ash`, `diff_json.ash`,
  `cli.ash`, `main.ash`, and `tests/lexer_smoke.ash`.
- Documented Stage-1 layout, Stage-0 constraints, and agent maintenance
  workflows in [docs/project/stage-1-guide.md](../project/stage-1-guide.md).

## Verification

- `ash doctor`: `status: ready` (`ash 0.1.1`, commit `be4d05ee0b4d`,
  fingerprint `fe8e79671f24f77d`).
- `ash check --manifest stage1/Ash.toml --deny-assumed`: passed (exit `0`).
- `ash test --manifest stage1/Ash.toml --deny-assumed`: `1 passed, 0 failed`
  (`PASS stage1/tests/lexer_smoke.ash`).
- `./stage1/scripts/build.sh`: built `stage1/build/ash1` on the `standalone`
  backend under `--deny-assumed`.
- `ash-diff compare lex --manifest tests/stage1-diff/manifest.json --candidate stage1/scripts/ash1`:
  `stage=lex total=767 matched=767 mismatched=0 oracle_version=0.1.1 oracle_commit=be4d05ee0b4d oracle_fingerprint=fe8e79671f24f77d`
  (35.9s wall time).
- `python3 tools/ash_indent.py --check stage1/src/*.ash stage1/src/lex/*.ash stage1/tests/*.ash`:
  passed.

## Discoveries

1. **Stage-0 parser structural depth (`MATCH_STRUCTURAL_WEIGHT = 32`)**:
   Stage-0 enforces `STRUCTURAL_DEPTH_LIMIT = 128` (`src/parser/mod.rs`), so
   nesting 4 or more `match` expressions in one function triggers
   `internal.resource.structural-depth`. Keeping `match` nesting to at most 3
   levels per function avoids it cleanly.
2. **Pattern coverage work limit**: Matching a tuple that contains a large sum
   type (`TokenKind`, 59 constructors) or nested ADT destructuring inside a
   tuple parameter can trigger `internal.resource.coverage`. Destructuring one
   ADT layer per `let` binding and extracting small predicate helpers keeps
   coverage analysis fast.
3. **Standalone runtime `argv` parsing**: Stage-0's generated `runtime.c`
   rejects positional arguments on `argv` with `invocation.usage`. Forwarding
   `<stage>` and `<file>` through `ASH1_STAGE` / `ASH1_FILE` in
   `stage1/scripts/ash1` (with `Env.args ()` fallback in `main.ash`) keeps
   Stage-0 frozen.
4. **Chunked JSON output**: `@std.bytes.builder.to_bytes` currently appends
   byte-by-byte ($O(N^2)$). Emitting one small `Bytes` chunk per token and
   streaming `List<Bytes>` through `Io.write_stdout` keeps serialization $O(N)$
   and runs all 767 corpus files in ~36s.
5. **JSON UTF-8 and control escaping**: `@std.codec.json.stringify` drops bytes
   `>= 128` via `push_ascii_byte` and does not escape `\0`. `diff_json.ash`
   builds UTF-8 bytes directly via `BytesBuilder` with RFC 8259 control escapes.

## Deviations

None. All work stayed within [AD-0023](../decisions/AD-0023-stage-0-baseline-and-cli-services.md)
and [AD-0024](../decisions/AD-0024-stage-1-workspace-layout-and-scaffolding.md)
without modifying Stage-0.
