# TASK-0109: Execute procedural syntax in Stage-1

- ID: `TASK-0109`
- Status: active
- Related: [AD-0005](../decisions/AD-0005-parser-architecture.md),
  [AD-0006](../decisions/AD-0006-front-end-semantic-boundaries.md),
  [AD-0007](../decisions/AD-0007-typed-core-dialects.md),
  [TASK-0099](TASK-0099-stage-1-surface-projection-and-name-resolution.md),
  [Stage-1 trajectory](../trajectory.md#stage-1-run-coverage)

> This task organizes work. It does not define Ash semantics.

## Dependencies

Start from `67eae31a` with the Stage-0 `0.1.3` differential oracle.
[Syntax expansion](../../spec/syntax-expansion.md) governs matcher admission,
capture categories, name hygiene, the compiler-host interface, and output
admission. Stage-0 and the macro sources remain the comparison inputs.

## Work

1. Publish the defining module's checked syntax exports and transformer
   identities. Select imports during header discovery and feed the same
   matcher selections into body parsing and expansion. Preserve capture
   shape, repetition, fragment categories, and caller context.
2. Admit the monomorphic unconstrained transformer and its checked helper
   closure through independent Core validation. Run it in the Stage-1
   evaluator with bounded, invocation-owned syntax services. Publish the
   canonical interface through resolution, typing, and Core validation.
3. Parse a complete result in its declared category, preserve context and
   diagnostic provenance, and run generated source through ordinary
   resolution and checking. Reject invalid output, authored rejection, stale
   handles, and budget exhaustion without publishing a partial expansion.
4. First verify a successful imported expression transformer and an imported
   transformer parse failure. Then exercise the matcher and host operations
   required by the three standard-library effect syntax fixtures and the
   invalid-condition fixture.

## Verification

- Match Stage-0 on the five remaining curated run cases. Retain all 767
  lex, parse, and concrete-tree comparisons and the existing 18 run matches.
- Replay the existing surface-macro fixtures that cover each new producer
  and consumer boundary. Verify that transformer output can still fail
  ordinary source checking, that ignored captures stay dormant, and that
  generated names and captured names resolve in their proper contexts.
- Run strict Ash checking, the Stage-1 manifest and fixture suites, the
  native build, and the focused run and effect checks. Check indentation and
  changed documentation links. Require independent review of the final
  changes and address its findings before committing.

## Progress

- The initial native build matched the three effect syntax fixtures and the
  imported transformer parse failure. The invalid-condition fixture exposed
  missing typing metadata for a defining module's private constructor.
- Independent review reproduced two further gaps. The parser accepted a
  protected type fragment in expression position, and independent validation
  followed unrelated module globals outside the transformer's helper closure.
  The category rejection and closure probes now pass against Stage-1 source.
- The native check for the invalid-condition fixture now matches Stage-0's
  reason and primary source span. The second native frontend comparison
  matched all 767 cases in each of lexing, parsing, and concrete trees.
- Independent replay passed the protected-type and transformer-closure probes,
  provider-origin rejection, captured CRLF, and generated declaration output
  with and without a terminating line end. It also passed the full
  `quote-i17-dependency` fixture and an empty declaration expansion.
- The latest native build matched 22 of 22 curated run cases in the replay
  with `std-tier3/entry` excluded. This includes all five TASK-0109 acceptance
  cases. A full replay was stopped during Tier-3 because of memory pressure.
  The focused run and effect suites passed 41 and 26 checks respectively.
- The final broader replay of 116 surface-macro entry fixtures matched 94 exactly.
  Remaining differences include lexical implementation evidence, generated
  type-parameter contexts, and diagnostic reason or span selection.
- The forwarding regression in that replay is repaired. A forwarded capture
  evaluates to `21 : Int`, and the explicitly grouped and protected variants
  retain their `30 : Int` results.
- The strict manifest suite passed 58 entries. The separate capped fixture
  runner still exhausts its 10,000,000-work limit on previously passing
  inputs, including `parser_expressions.ash` and `resolve_scopes.ash`.
  Independent review holds acceptance on this regression.
