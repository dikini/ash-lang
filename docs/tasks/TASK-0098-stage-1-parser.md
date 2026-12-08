# TASK-0098: Stage-1 parser milestone

- ID: `TASK-0098`
- Status: active
- Related: [AD-0005](../decisions/AD-0005-parser-architecture.md),
  [AD-0023](../decisions/AD-0023-stage-0-baseline-and-cli-services.md),
  [AD-0024](../decisions/AD-0024-stage-1-workspace-layout-and-scaffolding.md),
  [TASK-0097](TASK-0097-stage-1-scaffolding-and-lexer.md),
  [Stage-1 guide](../project/stage-1-guide.md),
  [Differential testing](../tools/differential-testing.md),
  [Syntax](../../spec/syntax.md)

> This task organizes work. It does not define Ash semantics.

## Dependencies

- Pinned Stage-0 `0.1.x` toolchain installed and healthy (`ash doctor` reports
  `status: ready`, per [AD-0023](../decisions/AD-0023-stage-0-baseline-and-cli-services.md)).
- Completed Stage-1 workspace scaffolding and lexer (`TASK-0097`), including
  multi-argument `ASH1_ARGC` / `ASH1_ARG_1..N` forwarding in
  `stage1/scripts/ash1` and `stage1/src/cli.ash` (`resolve_argv`, per
  [AD-0024](../decisions/AD-0024-stage-1-workspace-layout-and-scaffolding.md)).

## Work

1. **CST and parser modules (`stage1/src/parse/`)**:
   - Implement the error-bearing, token-complete concrete syntax tree data
     types (`cst.ash`, covering concrete node kinds, token indices, missing
     placeholders, and parse error elements matching
     [AD-0005](../decisions/AD-0005-parser-architecture.md) and
     [Syntax](../../spec/syntax.md)).
   - Implement the pure recursive-descent and Pratt/precedence-climbing parser
     (`parser.ash`, split into shallow helpers respecting Stage-0's `match`
     nesting and coverage limits in
     [Stage-1 guide](../project/stage-1-guide.md#4-stage-0-compiler-limits-and-authoring-gotchas)),
     consuming `Lexed` from `@stage1.lex.lexer` and producing `Parsed` with
     `lexical_diagnostics`, `parse_diagnostics`, optional `resource_failure`,
     and root concrete node.
2. **CLI flag parsing and `ash-diff` `parse` JSON output**:
   - Extend `stage1/src/cli.ash` (`Command`, `parse_argv`) and
     `stage1/src/main.ash` to dispatch `parse <file>` and
     `parse <file> --tree` (and `parse --tree <file>` if passed before the
     path), leveraging the existing `ASH1_ARGC` / `ASH1_ARG_1..N` forwarding
     in `stage1/scripts/ash1`.
   - Extend `stage1/src/diff_json.ash` to emit `ash-diff` schema v1 `parse`
     JSON (`schema_version`, `stage`, `ok`, `root_kind`, `node_count`,
     `token_count`, `lexical_diagnostics`, `parse_diagnostics`, optional
     `resource_failure`, and optional `tree` when `--tree` is set) via chunked
     `List<Bytes>` streaming.
3. **Pure in-memory parser tests (`stage1/tests/`)**:
   - Add pure parser unit and CLI tests under `stage1/tests/` (covering
     declarations, expressions/precedence, patterns, types, effect/handler
     syntax, recovery/diagnostics, and `parse <file> [--tree]` CLI/JSON
     wiring) and register them in `stage1/Ash.toml` under `[test].entries`.
   - Keep all `stage1/src/parse/` and test modules free of `foreign library`
     declarations, `@cabi` imports, and `unsafe assume`.
4. **Documentation**:
   - Update `stage1/README.md` with the `src/parse/` layout and
     `ash-diff compare parse` commands once implemented.

## Progress

- `stage1/scripts/ash1` and `stage1/src/cli.ash` (`resolve_argv`) already
  support arbitrary multi-argument forwarding (`ASH1_ARGC` / `ASH1_ARG_1..N`,
  verified by `stage1/tests/lexer_smoke.ash`).
- Remaining: `stage1/src/parse/`, `cli.ash`/`diff_json.ash`/`main.ash` `parse`
  dispatch, pure parser tests, and full-corpus `ash-diff compare parse`
  verification.

## Verification

All checks below must pass before marking `TASK-0098` completed:

- `ash doctor` reports `status: ready`.
- `ash check --manifest stage1/Ash.toml --deny-assumed` exits `0`.
- `ash test --manifest stage1/Ash.toml --deny-assumed` passes all registered
  pure in-memory tests (lexer + parser).
- `python3 tools/ash_indent.py --check stage1/src/*.ash stage1/src/lex/*.ash stage1/src/parse/*.ash stage1/tests/*.ash`
  exits `0`.
- `./stage1/scripts/build.sh` builds `stage1/build/ash1` on the `standalone`
  backend under `--deny-assumed`.
- `ash-diff compare parse --manifest tests/stage1-diff/manifest.json --candidate stage1/scripts/ash1`
  reports `767/767` matched with `0` divergences.
- `ash-diff compare parse --tree --manifest tests/stage1-diff/manifest.json --candidate stage1/scripts/ash1`
  reports `767/767` matched with `0` divergences.
- `ash-diff compare lex --manifest tests/stage1-diff/manifest.json --candidate stage1/scripts/ash1`
  continues to report `767/767` matched with `0` divergences (no regression).

## Discoveries

None yet.

## Deviations

None yet. If Stage-0's parser diverges from [Syntax](../../spec/syntax.md) on
any corpus case, record the divergence and fix Stage-0 (`0.1.x`) instead of
reproducing a non-spec quirk in Stage-1.
