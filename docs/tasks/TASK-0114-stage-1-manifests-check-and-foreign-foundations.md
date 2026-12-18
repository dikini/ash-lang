# TASK-0114: Stage-1 manifests, `check` subcommand, and foreign/scalar foundations

- ID: `TASK-0114`
- Status: done
- Related: [AD-0006](../decisions/AD-0006-front-end-semantic-boundaries.md),
  [AD-0023](../decisions/AD-0023-stage-0-baseline-and-cli-services.md),
  [AD-0024](../decisions/AD-0024-stage-1-workspace-layout-and-scaffolding.md),
  [TASK-0113](TASK-0113-stage-1-transformer-failure-and-quotation-parity.md)

> This task organizes work. It does not define Ash semantics.

## Dependencies

Start from `0f540f4d` (157/157 syntax parity, Stage-0 `0.1.5`). Follow the
normative [source foreign declaration rules](../../spec/static-semantics.md#source-foreign-declarations),
[machine scalar rules](../../spec/static-semantics.md#machine-scalars), and
[AD-0023](../decisions/AD-0023-stage-0-baseline-and-cli-services.md) manifest
contract.

`stage1/Ash.toml` binds `@stage1`, `@std` (`@toolchain`), and `@cabi`
(`../libraries/cabi/linux-x64`). `libraries/cabi/linux-x64/posix_sys.ash` and
`stage1/src/main.ash` require `foreign library` declarations,
`@builtin.foreign.Address`, and `@builtin.machine.USize` alongside `I32`.

## Work

1. Implement minimal `Ash.toml` manifest parsing in `stage1/src/module/`
   (`package`, `[roots]` with `@toolchain` `@std` resolution, `[build]`, and
   `[test].entries`) matching Stage-0's manifest contract.
2. Add the `check` subcommand to `stage1/src/cli.ash`
   (`ash1 check [--manifest PATH] [--root NAME=PATH] [--deny-assumed] [FILE]`)
   with JSON and human diagnostic output matching Stage-0 exit classes.
3. Add `@builtin.foreign` (`Address`) and `foreign library` declaration
   resolution, typechecking, and Core representation (passive pointer/void,
   C-scalar, and synchronous readonly `Bytes` / `Bytes` slice result slots) in
   `stage1/src/{resolve,types,core}/`.
4. Add `@builtin.machine.USize` (and `ISize` plus the remaining canonical
   integer scalar type definitions and conversions used by `@cabi`) to
   `stage1/src/{resolve,types,eval}/`.

## Progress

- Planned as the first step of the Stage-1 bootstrap chain (`TASK-0114`–`TASK-0117`).

- The Stage-1 check command parses explicit manifests and discovers the nearest
  ancestor manifest when invoked without a file. Explicit file arguments use
  CLI roots, and CLI roots override manifest roots. The check command validates
  root names and directory existence, and emits structured JSON or human
  diagnostics. The launcher derives the installed standard-library directory
  from the Stage-0 executable on PATH. An explicit `ASH_STD_ROOT` supports
  relocated installations. The current filesystem interface exposes existence,
  reads, and writes. Physical canonicalization of symlinks remains outside its
  available operations.
- Passive foreign symbols carry their checked nominal ABI types, profile,
  symbol identity, and link name into the linked Core inventory. Callable
  wrappers lower to dedicated foreign request nodes. Independent Core
  validation checks the inventory and request identity and types. Closed
  entry rows may contain admitted passive native effects. Native invocation
  is future bootstrap work. Stage-0 rejects direct `perform` on these passive
  symbol effects without an interface-backed operation contract.
- Canonical Address identity and all added integer conversion families are
  connected through resolution, typing, Core validation, and evaluator
  builtins. The scope of this task is unscoped passive symbols. The bounded
  foreign-abstract representation, phase, ownership, and lifetime contracts
  require the later checked resource work.
- Intermediate verification on a strict checked native candidate succeeded
  for 11 positive and negative foreign declaration comparisons, including a
  callable at the native entry. Direct POSIX source admission reached the
  expected `entry.missing-main`, and the imported POSIX wrapper checked
  successfully in both compilers. The focused manifest, foreign Core
  inventory, and machine conversion fixtures passed. Existing focused native
  run/effects checks and all 767 lexer corpus cases passed. These observations
  precede the final check CLI root, diagnostic routing, and loader efficiency
  changes.
- Frozen candidate verification after the final changes passed strict
  `ash check --manifest stage1/Ash.toml --deny-assumed --message-format short`
  and the resource-accounted native build. The candidate binary SHA-256 is
  `dab3615c5de94488452590c42154829c08e93f99a75526652a108d1a03929052`.
  All 62 pure fixtures, both focused native run/effects suites, and the full
  differential corpus passed. The corpus totals are lex 767/767, parse
  767/767, parse tree 767/767, run 23/23, and syntax run 157/157. The final
  `stage1/scripts/test_check.py` run passed 25 of 26 checks, including the
  imported POSIX wrapper. Stage-0 checked the actual Stage-1 manifest and main
  successfully in 22.4 seconds. The native Stage-1 process was terminated by
  signal 9 after 342.9 seconds at 18,925,088 KiB peak RSS, with no emitted
  diagnostics. This is the remaining acceptance blocker. The receipt is
  `stage1/build/verification-resources/check-4soqtaag.jsonl`; the build receipt
  is `command-pogniuwq.jsonl` in the same directory. The checked source and
  candidate are retained at this checkpoint.

- Resolved the `stage1/Ash.toml` self-check OOM and remaining effect-row check:
  - Replaced linear `List<Token>` walks in `stage1/src/surface/cst_util.ash`
    with an $O(N)$ bottom-up balanced `TokenTree` (precomputed `-1`, zero AVL
    `compare_int` calls), fixed `last_span` to scan immediate children in
    reverse instead of walking every subtree, eliminated `compare_int`/`sub_int`
    from hot paths in `stage1/src/lex/lexer.ash`, `stage1/src/parse/state.ash`,
    and `stage1/src/types/pattern.ash`, and added direct-constructor/bool
    specialization with Stage-0's `1_000_000` coverage budget. This reduced
    `ash1 check --manifest stage1/Ash.toml` from >342.9s / 18.9 GB (SIGKILL) to
    ~15.1s / ~8.0 GB.
  - Updated `lower_handler` in `stage1/src/types/elaborate.ash` to admit
    effectful handler runners (such as `Posix.run_env` / `Posix.run_fs` /
    `Posix.run_io` in `stage1/src/main.ash`) against the ambient effect row via
    `admit_call_row_or_diag`.
- Final frozen candidate verification (Stage-0 `0.1.5`, fingerprint
  `544e8a5a0eb8c1fb`):
  - `ash check --manifest stage1/Ash.toml --deny-assumed`: pass (exit 0).
  - Native build (`stage1/scripts/build.sh`): pass (`command-k2fbgzkl.jsonl`).
  - Differential `check` suite (`stage1/scripts/test_check.py`): **26/26 pass**
    (`check-zfg4ykqv.jsonl`), including `posix-library` and `stage1-manifest`
    (`ash1 check --manifest stage1/Ash.toml`).
  - Complete pure fixture suite (`stage1/scripts/test.py`): **62/62 pass**
    (`fixtures-tfcyd96j.jsonl`).
  - Focused run parity (`stage1/scripts/test_run_parity.py`): **81/81 pass**
    (`run-parity-ofmqbqp1.jsonl`).
  - Effects suite (`stage1/scripts/test_effects.py`): **26/26 pass**
    (`effects-vtjtp2qx.jsonl`).
  - Differential corpora (`ash-diff`): **767/767 lex** (`command-im_ve1sg.jsonl`),
    **767/767 parse** (`command-kecoapnt.jsonl`), **767/767 parse --tree**
    (`command-06i2j7e0.jsonl`), **23/23 curated run** (`command-u4xbhmo3.jsonl`),
    **157/157 syntax run** (`command-z7_9wfdx.jsonl`).
  - `tools/ash_indent.py --check` and `git diff --check`: pass.
  - `cargo xtask verify --step documentation`: pass (`17.23s`).
  - Independent review: APPROVED (no correctness, spec-conformance, or regression findings).

## Verification

- Pure tests in `stage1/tests/` covering `Ash.toml` parsing, `foreign library`
  positive and negative slot checks, and `USize`/`Address` checking.
- Differential checks comparing `ash1 check` against `ash check` on manifest
  and foreign-declaration fixtures, including parsing and resolving
  `libraries/cabi/linux-x64/posix_sys.ash` and `stage1/src/main.ash`.
- `ash check --manifest stage1/Ash.toml --deny-assumed`, `stage1/scripts/test.py`,
  `stage1/scripts/build.sh`, and existing `ash-diff` parity suites remain green.

## Discoveries

- None yet.

## Deviations

- None.
