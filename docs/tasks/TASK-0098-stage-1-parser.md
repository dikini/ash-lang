# TASK-0098: Stage-1 parser milestone

- ID: `TASK-0098`
- Status: completed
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

## Delivery boundary

The pure parser consumes `Lexed` and produces `Parsed`; the existing POSIX shell
reads the source and streams parse JSON. Tokens remain owned by `Parsed`, and
concrete leaves reference their original indices. Recovery remains in the CST.
Dependency loading, selected imported matchers, expansion and surface projection
remain outside this milestone.

Restricted matcher summaries are local to definition parsing. The grammar
consumes their FIRST/FOLLOW and repetition-cycle results before completing the
concrete matcher. Event positions and temporary-work accounting remain separate.
One Pratt mechanism owns application and operators; nested forms have separate
grammar helpers. Native acceptance exercises the actual launcher, parser,
serializer and output writer together.

## Progress

- `stage1/scripts/ash1` and `stage1/src/cli.ash` (`resolve_argv`) already
  support arbitrary multi-argument forwarding (`ASH1_ARGC` / `ASH1_ARG_1..N`,
  verified by `stage1/tests/lexer_smoke.ash`).
- Implemented: error-bearing token-complete CST, pure recursive descent and
  precedence parsing, structured recovery diagnostics, resource outcomes,
  parse CLI flags, and chunked parse/tree JSON.
- Added thirteen registered pure entries, including grammar, recovery, CLI and
  independent review regressions. `stage1/scripts/test.py` checks their closed
  Boolean results with strict fixture admission.
- Retained and verified on `t3/implement-task-0098`, source commit
  `0784fbb4cbd6acc5bab8c9e1eb2832a23ea12d4c`. All task criteria are complete.
  Independent review found no substantive blocker in the final source inputs.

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

## Verification results

The [frozen receipt](evidence/stage1-parser/verification.json) records commands,
source/configuration hashes, toolchain identity, timings and logs. All nine
required/supplementary checks passed with unchanged inputs. The retained source
commit matches every recorded source hash.

| Check | Result |
| --- | --- |
| Doctor | Stage-0 `0.1.2`, ready |
| Strict check and standalone build | Passed |
| Pure entries and explicit Boolean fixtures | 13/13 passed in each runner |
| Ash indentation | No changes needed |
| Parse comparison | 767/767 matched, zero divergences |
| Parse/tree comparison | 767/767 matched, zero divergences |
| Lexer regression comparison | 767/767 matched, zero divergences |
| Targeted native cases | 42 comparisons across 33 distinct sources, all matched |

The [native boundary receipt](evidence/stage1-parser/boundaries.json) retains
exact source bytes and full-tree comparison outcomes for malformed syntax,
quotation composition, long operator/application chains and deep generic types.
The latter preserve Stage-0's existing resource behavior.

Focused Rust validation for the oracle fix passed: three `ash-diff` unit tests,
`cargo clippy --locked --bin ash-diff -- -D warnings`, and workspace Rust
formatting. The [before-fix regression](evidence/stage1-parser/oracle-regression-before.log)
and [passing tests](evidence/stage1-parser/oracle-tests.log) record the decoder
repair; [installation](evidence/stage1-parser/stage0-install.log) refreshed the
pinned release toolchain. This is focused Rust evidence, not a full Rust
workspace gate.

Independent review checked the producer/consumer boundaries, recovery facts,
matcher nullability/FIRST/FOLLOW and cycle validation, separate work accounting,
resource failure progress, pure-core admission and final source pins. Its
confirmed findings have repairs and regression cases.

Cleanup result: build outputs remain ignored in `stage1/build/`; compatible
Cargo/verified-module caches remain available. Retained evidence contains current
gate logs and reproducible boundary inputs. Next owner: the repository maintainer
for any separately authorized integration.

## Discoveries

- `ash test` treats any normal returned value as successful execution. The
  supplementary fixture runner requires `true : Bool` from each registered test
  and keeps each run within the fixture work limit.
- Stage-0 `ash-diff compare parse --tree` rejected
  `tests/fixtures/surface-macros/entry_unwrap_deep.ash` while decoding the valid
  candidate JSON at Serde's default recursion limit. The decoded candidate tree
  matched the oracle. The Stage-0 regression reproduces this failure; the repair
  permits bounded deeper JSON decoding without changing Ash parsing.
- Independent review added valid proposition `match`/`<=` cases and negative
  cases for imports, declaration heads, newtypes, matcher captures, templates,
  ordinary escapes and interface recovery. Parse diagnostics now retain expected
  forms, found tokens, related spans and synchronization context internally.
- Definition parsing validates capture categories and metanames, repetition
  nullability and FIRST/FOLLOW ambiguity, and nested repetition generators.
  These checks do not select imported matchers or execute transformers.

## Deviations

The required tree comparison needs the Stage-0 oracle reader bug fix described
above. Per [AD-0023](../decisions/AD-0023-stage-0-baseline-and-cli-services.md),
this increments the toolchain to `0.1.2` and refreshes the installed prefix.
No language semantic change is included.

If Stage-0's parser diverges from [Syntax](../../spec/syntax.md) on
any corpus case, record the divergence and fix Stage-0 (`0.1.x`) instead of
reproducing a non-spec quirk in Stage-1.
