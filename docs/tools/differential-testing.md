# Stage-0 vs Stage-1 Differential Testing

`ash-diff` is the Stage-0 differential oracle and corpus comparison runner for
Stage-1 (and later) compiler milestones. It exposes canonical, normalized JSON
for three stages—`lex`, `parse`, and `run`—and compares a candidate compiler
against Stage-0 across the unified corpus manifest at
[`tests/stage1-diff/manifest.json`](../../tests/stage1-diff/manifest.json).

## Usage

Run Stage-0 as an oracle for a single file:

```bash
cargo run --bin ash-diff -- oracle lex tests/fixtures/machine-numerics/scalars.ash
cargo run --bin ash-diff -- oracle parse tests/fixtures/machine-numerics/scalars.ash
cargo run --bin ash-diff -- oracle parse --tree tests/fixtures/machine-numerics/scalars.ash
cargo run --bin ash-diff -- oracle run tests/fixtures/std-tier1/entry.ash --root std=libraries/std
```

Compare a candidate compiler against Stage-0 on the shared corpus:

```bash
cargo run --bin ash-diff -- compare lex \
  --manifest tests/stage1-diff/manifest.json \
  --candidate path/to/stage1-compiler

cargo run --bin ash-diff -- compare parse \
  --manifest tests/stage1-diff/manifest.json \
  --candidate path/to/stage1-compiler

cargo run --bin ash-diff -- compare run \
  --manifest tests/stage1-diff/manifest.json \
  --candidate path/to/stage1-compiler
```

Run the fixed 157-case surface-macro corpus with the installed oracle and the
native Stage-1 launcher:

```bash
python3 stage1/scripts/resource_accounting.py ash-diff compare run \
  --manifest tests/stage1-diff/syntax.json \
  --candidate stage1/scripts/ash1
```

The [syntax parity tasks](../tasks/README.md#pending-deliveries) track its
remaining differences. The [manifest](../../tests/stage1-diff/syntax.json)
fixes the cases and expected exit classes for this replay.

Pass extra prefix arguments to the candidate with repeated `--candidate-arg`
flags (for example, `--candidate-arg oracle` for Stage-0 self-diff). Use
`--limit N` for fast smoke runs during development.

Run `ash-diff --version` or `ash-diff version --verbose` to inspect the Stage-0
oracle version, git commit, and `ASH_RUNTIME_FINGERPRINT`. `ash-diff compare`
records those oracle fields in its summary line and requires either `--ash-bin`
or a sibling `ash` binary next to `ash-diff` (it never falls back to an
unverified `ash` on `PATH`).

## Candidate Invocation Contract

For each corpus case, `ash-diff compare` runs the candidate with the workspace
root as the current working directory and the following arguments:

```text
<candidate> [candidate-args...] <lex|parse|run> <file> [--root name=path]... [--tree]
```

Candidate JSON permits up to 1,024 nested containers. This accommodates the
object and array wrappers in concrete trees beyond Serde's default JSON depth
limit while bounding the decoder stack. Delimiters inside strings do not count.

The candidate writes one JSON object to `stdout` conforming to the stage schema
below and exits `0`. Non-zero exit codes or malformed JSON are recorded as
divergences.

## Wire Schemas (`schema_version: 1`)

### `lex`

```json
{
  "schema_version": 1,
  "stage": "lex",
  "ok": true,
  "tokens": [
    { "kind": "Fn", "start": 0, "end": 2 }
  ],
  "diagnostics": [
    { "reason": "lex.unterminated-comment", "start": 10, "end": 20 }
  ]
}
```

- `tokens[].value` is present only for payload-carrying tokens (`Identifier`,
  `UpperIdentifier`, `Integer`, `FloatLiteral`, `StringLiteral`,
  `ContextualInfix`, `QuoteInfix`).
- `resource_failure` is omitted when `null`.

### `parse`

```json
{
  "schema_version": 1,
  "stage": "parse",
  "ok": true,
  "root_kind": "Module",
  "node_count": 42,
  "token_count": 100,
  "lexical_diagnostics": [],
  "parse_diagnostics": []
}
```

- When `--tree` is passed, `"tree"` contains the full concrete syntax tree.

### `run`

```json
{
  "schema_version": 1,
  "stage": "run",
  "exit_code": 0,
  "stdout": "42 : Int",
  "diagnostics": [
    {
      "reason": "type.mismatch",
      "responsibility": "source",
      "primary": {
        "path": "tests/fixtures/example.ash",
        "byte_start": 12,
        "byte_end": 18
      }
    }
  ]
}
```

## Normalization Rules

Differential comparison checks normative language behavior and strips
implementation-specific noise:

- **Compared strictly**: `exit_code`, trimmed `stdout` (`<value> : <Type>`),
  diagnostic `reason`, `responsibility`, and primary label
  `(workspace-relative path, byte_start, byte_end)`; token kinds, payloads, and
  byte spans for `lex`; concrete root kind, node/token counts, and lexical/parse
  diagnostic reasons and spans for `parse`.
- **Normalized or ignored**: absolute workspace path prefixes (stripped to
  forward-slash workspace-relative paths), locale differences (`--locale en` and
  `--message-format json`), incremental cache state (`--no-cache`), compiler
  work counts, cache hashes, and non-normative secondary/related label ordering.

### Same-spelled trace events

The [focused regression](../../stage1/scripts/test_run_parity.py) passes a
local `P<[R]>` to a function whose domain is `P<[Codes.R]>`. The events
have different defining modules and both stages reject the call. Stage-0
reports `type.argument` and displays both types as `P<[R]>` in the human
message. Stage-1's normalized JSON reports `type.mismatch` on the exact
`source` reference. The focused test accepts this reason and span difference
for this case. The shared comparator still compares both fields strictly.

To see Stage-1's human diagnostic, run
`stage1/scripts/ash1 run --message-format human FILE`. It prints the
diagnostic to stdout and returns the program exit status. In this example the
message points to `source`, gives its type as `P<[R]>`, gives the domain as
`P<[Codes.R]>`, and names both defining modules. The default `run` mode
continues to use the candidate JSON schema. The Stage-0 human diagnostic
still renders both types as `P<[R]>`.

### Implementation selection

The focused visibility tests require both stages to reject a call that imports
only the method. An explicit `impl Convert` selection makes the implementation
available. For the name-only case Stage-0 reports `constraint.unsatisfied`
and Stage-1 reports `type.unsatisfied-constraint`. The focused test checks
both source rejections and the shared comparator continues to compare the
reason codes strictly. See [TASK-0107](../tasks/TASK-0107-stage-1-import-visibility-and-trace-diagnostics.md).

## Self-Diff Verification

[`tests/stage1_diff.rs`](../../tests/stage1_diff.rs) verifies Stage-0 against
itself on the full `lex` and `parse` corpus (`tests/fixtures` and
`libraries/std`), on every curated `end_to_end` entry in
[`tests/stage1-diff/manifest.json`](../../tests/stage1-diff/manifest.json), and
asserts that a deliberately broken candidate fails with a non-zero exit code.
