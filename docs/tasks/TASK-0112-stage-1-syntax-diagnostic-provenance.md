# TASK-0112: Stage-1 syntax diagnostic provenance

- ID: `TASK-0112`
- Status: done
- Related: [AD-0005](../decisions/AD-0005-parser-architecture.md),
  [AD-0006](../decisions/AD-0006-front-end-semantic-boundaries.md),
  [TASK-0109](TASK-0109-stage-1-procedural-syntax.md),
  [TASK-0111](TASK-0111-stage-1-generated-type-parameter-contexts.md)

> This task organizes work. It does not define Ash semantics.

## Dependencies

Start from the retained TASK-0111 delivery. Follow the specification's
[names and hygiene](../../spec/syntax-expansion.md#names-and-hygiene)
and [output and diagnostics](../../spec/syntax-expansion.md#output-and-diagnostics)
rules, and the [differential comparison contract](../tools/differential-testing.md#normalization-rules).

## Work

1. Carry diagnostic source identity independently of lexical lookup context
   through expansion, projected names, resolution and checking. Preserve
   invocation and definition frames, combined origins and authored rejection
   messages where applicable.
2. Align the remaining structured reason, responsibility, primary span and
   diagnostic count differences in the syntax corpus with the responsible
   compiler boundary. Include capture, declaration parse, pattern binder,
   trailing-output and template annotation failures.
3. Verify the cross-module constructed-caller probe recorded in TASK-0109,
   where a caller name has a definition origin. Retain the origin and lookup
   contexts independently in ordinary error reporting.

## Verification

- Match the diagnostic-only cases still outstanding after TASK-0110 and
  TASK-0111. Cover source-written, captured, generated and cross-module
  diagnostic origins, and inspect human diagnostic frames.
- Run strict checking, native build, affected tests and the
  [157-case replay](../../tests/stage1-diff/syntax.json). Preserve previous
  matches and obtain independent review. The final checkpoint is TASK-0113.

## Progress

- Completed TASK-0112:
  - Added independent diagnostic source identity (`Option<(Int, ByteSpan)>`)
    to `TokenContext` (`token.ash`) and `SyntaxContext` (`ast.ash`),
    preserving template definition spans in `template.ash` and
    `DefinitionOrigin`/`CallerOrigin` provenance in `host.ash` independently of
    lexical lookup context.
  - Added `ResolveDiagnosticAt` (`resolved.ash`), `E.add_named_diag` across
    `resolve.ash` and `resolve_type.ash`, and defining-module file lookup via
    `SC.module_files` in `loader.ash`.
  - Aligned `pattern.duplicate-binder` (`resolve.ash`),
    `type.binding-initializer` (`elaborate.ash`), `parse.unexpected-token` for
    empty/trailing fragments (`parser.ash`), and single-diagnostic missing
    capture recovery (`parser.ash`, `imported_matcher.ash`).
  - Tightened `declaration-parse-empty` and `declaration-parse-two` in
    `test_run_parity.py` to exact equality and added the cross-module
    `constructed-caller-definition-origin` regression probe.
- Independent review approved after completing `E.add_named_diag` migration
  across all remaining resolver lookup branches.
- Final verification on the retained candidate:
  - `ash check --manifest stage1/Ash.toml --deny-assumed`: pass (exit 0).
  - Native build via `python3 stage1/scripts/resource_accounting.py
    stage1/scripts/build.sh`: pass (`command-fbt6czps.jsonl`).
  - Focused syntax parity (`stage1/scripts/test_run_parity.py --group syntax`):
    all pass (`run-parity-f9nim5g1.jsonl`), including
    `constructed-caller-definition-origin`, `declaration-parse-empty`, and
    `declaration-parse-two`.
  - Affected pure fixtures (`resolve_diagnostics.ash`, `types_constraints.ash`):
    `true : Bool`.
  - Full 157-case syntax replay (`ash-diff compare run`): **154/157 exact
    matches** (`command-grmjeibq.jsonl`), closing all 9 diagnostic-only
    mismatches; only the 3 TASK-0113 failure-classification cases remain.
  - Final milestone-wide verification remains pending until TASK-0113.
