# TASK-0113: Stage-1 transformer failure and quotation parity

- ID: `TASK-0113`
- Status: done
- Related: [AD-0006](../decisions/AD-0006-front-end-semantic-boundaries.md),
  [AD-0007](../decisions/AD-0007-typed-core-dialects.md),
  [AD-0023](../decisions/AD-0023-stage-0-baseline-and-cli-services.md),
  [TASK-0109](TASK-0109-stage-1-procedural-syntax.md),
  [TASK-0112](TASK-0112-stage-1-syntax-diagnostic-provenance.md)

> This task organizes work. It does not define Ash semantics.

## Dependencies

Start from the retained TASK-0112 delivery. Follow the
[quotation rules](../../spec/syntax-expansion.md#quotation-and-template-escapes),
[names and hygiene](../../spec/syntax-expansion.md#names-and-hygiene) and
[transformer execution rules](../../spec/syntax-expansion.md#transformer-execution).
Stage-0 corrections follow the accepted patch-release policy in AD-0023.

## Work

1. Diagnose generated recursive binder and transfer-budget failure ownership
   in `entry_recursive_bad_binder`, `entry_transfer_failure` and
   `s3-transfer/entry_overflow`. Preserve the distinction between rejected
   generated syntax and compiler execution/resource failure.
2. Repair helper-owned quotation metadata and checked dependency closure
   admission for the transitive public-helper/private-definition probe recorded
   in TASK-0109. Preserve definition-context access without exposing private
   declarations in the caller's namespace.
3. Correct either compiler where its behavior diverges from the specification.
   If Stage-0 changes, bump its patch version, reinstall and pin the corrected
   oracle. Update expected exit classes only with demonstrated specification
   evidence.
4. Close remaining differences in the same fixed 157 entries, and record
   completed verification on the retained candidate.

## Verification

- Match all 157 entries in the [syntax replay](../../tests/stage1-diff/syntax.json)
  exactly under the strict normalized comparator. Keep the helper-owned
  quotation probe and invalid access counterpart as focused regressions.
- Run all 767 lexer, parser and tree comparisons and all 23 curated run cases.
  Require strict Ash checking, the native build, the complete capped fixture
  suite, the focused run and effect checks, and Ash indentation and documentation
  checks. Collect resource logs through the existing Stage-1 tooling.
- Require a fresh complete `cargo xtask verify` gate and independent review of
  the frozen candidate before final retention. Preserve preceding checkpoint
  evidence and update the task index and trajectory.

## Progress

- Completed TASK-0113 and closed all remaining differences in the fixed
  157-case syntax corpus:
  - Stage-0 `0.1.5` (`Cargo.toml`, `Cargo.lock`, installed via
    `cargo xtask install-stage0`, fingerprint `544e8a5a0eb8c1fb`):
    - Added `Parser::at_macro_fragment` (`src/parser/mod.rs`) and checked it in
      `recursive_binding_member` (`src/parser/grammar.rs`) so macro fragment
      placeholders in `let rec` binder position are rejected as source parse
      diagnostics (`parse.expected-recursive-member`, exit 1) rather than
      falling through to `resolve.internal-state` (exit 2). Updated
      `entry_recursive_bad_binder` `expected_exit` to `1` in
      `tests/stage1-diff/syntax.json` and
      `recursive_binder_splice_requires_an_identifier_capture` in
      `tests/surface_macros.rs` per
      `spec/syntax-expansion.md#output-and-diagnostics`.
    - Filtered cross-source `related` spans in `src/elaborate.rs`
      (`Origin::Related` builders for binary operators, applications,
      bindings, recursive groups, operational definitions, and anonymous
      functions; `equational_origin` and `implementation_method_origin` already
      handle cross-source provenance separately) to preserve Core provenance
      validation for helper-owned quotations.
  - Stage-1:
    - Enforced structural depth `<= 128` during syntax output flattening in
      `stage1/src/expand/host.ash`, classifying over-depth transfer output as
      `syntax.transformer-failed` (compiler, exit 2), closing
      `entry_transfer_failure` and `s3-transfer/entry_overflow`.
    - Recorded `DefinitionContext` owners from expanded transformer tokens in
      `stage1/src/expand/expand.ash` and published `DefinitionTyping` in
      `stage1/src/module/loader.ash`, admitting helper-owned quotation private
      definitions without exposing private declarations in the caller's
      namespace. Added `helper-owned-quotation-private-access` (inside a `let`
      binding) and `helper-owned-quotation-direct-private-rejected` to
      `stage1/scripts/test_run_parity.py`.
    - Preserved all parse diagnostics in `generated_expression_failures`
      (`stage1/src/expand/expand.ash`).
    - Split negative lexical-evidence pure checks into
      `stage1/tests/types_lexical_evidence.ash` so all 59 capped pure fixtures
      stay within `stage1/tests/expected_true.json`'s 40M work limit.
- Independent review approved TASK-0113 after filtering all remaining
  `Origin::Related` builders in `src/elaborate.rs` and removing dead code in
  `stage1/src/module/loader.ash`.
- Milestone-wide verification on the frozen candidate (Stage-0 `0.1.5`,
  fingerprint `544e8a5a0eb8c1fb`):
  - `cargo xtask verify`: pass (7/7 stages: `format`, `metadata`, `check`,
    `build`, `clippy`, `test`, `documentation`; `target/verification/latest.json`).
  - `ash check --manifest stage1/Ash.toml --deny-assumed`: pass (exit 0).
  - Native build (`stage1/scripts/build.sh`): pass (`command-u24p25kp.jsonl`).
  - 157-case syntax replay (`tests/stage1-diff/syntax.json`):
    **157/157 exact matches** (`command-si11q29r.jsonl`).
  - 767-case lexer, parser, and concrete parse-tree comparisons
    (`tests/stage1-diff/manifest.json`): **767/767 lex**
    (`command-v5t_ryqw.jsonl`), **767/767 parse** (`command-oypgagli.jsonl`),
    **767/767 parse --tree** (`command-lyam3rhd.jsonl`).
  - 23-case curated run comparison (`tests/stage1-diff/manifest.json`):
    **23/23 exact matches** (`command-dssiueo9.jsonl`).
  - Focused run parity (`stage1/scripts/test_run_parity.py`): **81/81 pass**
    (`run-parity-pdwv58ci.jsonl`).
  - Effects suite (`stage1/scripts/test_effects.py`): **26/26 pass**
    (`effects-yq3rjgt5.jsonl`).
  - Complete 59-fixture capped pure suite (`stage1/scripts/test.py`):
    **59/59 pass** (`fixtures-7v7ebv8q.jsonl`).
