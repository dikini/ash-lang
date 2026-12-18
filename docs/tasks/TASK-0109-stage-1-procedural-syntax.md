# TASK-0109: Execute procedural syntax in Stage-1

- ID: `TASK-0109`
- Status: completed
- Related: [AD-0005](../decisions/AD-0005-parser-architecture.md),
  [AD-0006](../decisions/AD-0006-front-end-semantic-boundaries.md),
  [AD-0007](../decisions/AD-0007-typed-core-dialects.md),
  [TASK-0099](TASK-0099-stage-1-surface-projection-and-name-resolution.md),
  [Stage-1 trajectory](../trajectory.md#stage-1-run-coverage)

> This task organizes work. It does not define Ash semantics.

## Dependencies

Start from `67eae31a` with the Stage-0 `0.1.3` differential oracle. Final
verification uses the Stage-0 `0.1.4` patch release.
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
- An intermediate native build matched 22 of 22 curated run cases in the replay
  with `std-tier3/entry` excluded. This includes all five TASK-0109 acceptance
  cases. A full replay was stopped during Tier-3 because of memory pressure.
  The focused run and effect suites passed 41 and 26 checks respectively.
- An initial broader replay of 116 surface-macro entry fixtures matched 94 exactly.
  Remaining differences include lexical implementation evidence, generated
  type-parameter contexts, and diagnostic reason or span selection.
- The forwarding regression in that replay is repaired. A forwarded capture
  evaluates to `21 : Int`, and the explicitly grouped and protected variants
  retain their `30 : Int` results.
- The strict manifest suite passed 58 entries. The separate capped fixture
  runner exhausted its 10,000,000-work limit on previously passing
  inputs, including `parser_expressions.ash` and `resolve_scopes.ash`.
  Independent review held acceptance on this regression.
- The capped-suite investigation isolated the ordinary expression parser's
  static `expression` to `expression_with_suffix` recursion edge. The imported
  entry now supplies that parser through a `State -> State` callback, so the
  ordinary path no longer includes the suffix parser in its recursive group.
  The callback preserves prefix, suffix, operand-first, and nested-capture
  behavior and has independent review clearance.
- The pre-procedural baseline needed 9,871,640 evaluator work units for
  `types_patterns_exhaustive`. The repaired fixture measured 10,924,330, while
  `module_loader_memfs` measured 34,859,459 after executing the complete
  procedural-transformer path. Stage-0 0.1.4 therefore admits up to 40,000,000
  units and `expected_true.json` requests the same limit. This is a measured
  test-infrastructure deviation, not a language or evaluator-semantics change.
- The token representation now carries `PlainContext` directly in the single
  `Token` constructor. Projection combines token kind, span, and context into
  one lookup and checks span ordering by sign without changing observations.
- 2026-12-18. The first complete capped fixture replay passed all 58 entries
  with Stage-0 0.1.4, including the previously exhausted parser, resolver and
  pattern checks. Independent review reproduced three additional failures.
  Named syntax selections now reserve source-written term names during
  resolution. Caller-created identifiers retain caller binding identity and
  the distinction from source-written names through capture and reparsing.
  Infix selectors leave the selector spelling available as an ordinary term
  name.
- Captured string tokens now reconstruct the source escape grammar and retain
  UTF-8 bytes. The lexical round-trip probe covers a combining mark, non-ASCII
  characters, quotes, backslashes, and all four supported control escapes.
- The broader replay also exposed the missing braces in declaration capture.
  The parser now consumes the enclosing braces and one ordinary declaration,
  while the host and template splices receive only the protected declaration
  contents and their inner span. All thirteen positive declaration-capture
  probes passed, including repeated, quoted, dormant and forwarded captures.
  The empty and two-declaration host parse probes reject at the same primary
  span. Stage-0 reports `parse.unexpected-token` and Stage-1 reports
  `parse.expected-form` for those two inputs.
- Independent review cleared the reservation, string-token and
  declaration-capture repairs. The focused run suite retains regressions for
  these boundaries and the authored rejection message.

- The final native candidate matched all 23 curated run cases using Stage-0
  0.1.4, including Tier-3. The full run took 202 seconds, with a peak resident
  set of approximately 18 GB. Lexing, parsing and concrete trees each matched
  all 767 cases. The focused run and effect runners passed all 67 and 26 checks.
- Strict manifest checking under `--deny-assumed`, the native build and all 58
  registered expected-result fixtures passed with the repaired candidate. The
  Rust regression verified both specification-test entry points at the shared
  work-limit boundary. Ash indentation and changed documentation links passed
  inspection. Independent review cleared the final implementation. The
  retaining commit records the complete fresh Rust workspace gate.
- The first Rust workspace gate exposed a stale graph-constraint exhaustion
  fixture after the Stage-0 0.1.3 constraint-limit increase. Its alias count
  now derives from `INTERFACE_CONSTRAINT_WORK_LIMIT`, using the per-import
  constructor work charge. The test retains the resolution-owned exhaustion
  assertion and requires no production compiler change.
- The final broader replay covered 157 surface-macro fixtures (entry files
  plus selected expression, type, pattern, declaration and derive host
  cases). Of those, 125 matched exactly and 12 more had matching exit codes
  and stdout with different diagnostics. Seventeen successful Stage-0
  fixtures were rejected by Stage-1, and three Stage-0 compiler failures
  were rejected by Stage-1 with ordinary diagnostics. The remaining
  differences are recorded below.

## Deviations

- Stage-0 patch release 0.1.4 raises the specification-test maximum work limit
  to 40,000,000 and is the oracle for final verification. The previous 0.1.3
  runner rejected valid Stage-1 workloads even after parser and projection
  repairs.

## Broader Stage-1 syntax work

The curated corpus and selected procedural host boundaries establish this
delivery's acceptance scope. Further Stage-1 syntax parity requires these
compiler slices:

- Definition-context lexical implementation evidence. The template-method and
  template-private-evidence fixtures exercise ordinary lexical `with` evidence
  blocks.
  Stage-1 currently discards the lexical implementation equations during
  elaboration. The procedural method fixture reaches this same downstream
  boundary. A repair must preserve selected evidence through elaboration,
  solving and independent Core validation.
- Generated type-parameter contexts. The type-parameter-context fixtures
  expose declaration-template leading line ends and capture metanames beyond
  lowercase identifiers. Their generated declarations require ordinary
  type-parameter scope and hygiene verification.
- Source identity and diagnostic frames. A transformer can construct a caller
  identifier using `caller_identifier(input, "missing", definition_origin(input))`
  and emit it as an `IdentifierNode`. When the name is unresolved, Stage-0
  reports the definition module as the primary source path and Stage-1 reports
  the importing module.
  The origin source identity must survive independently of lookup context
  through the projected names and diagnostic carrier. Combined origins and
  expansion-frame labels also remain to be transported.
- Diagnostic reasons and spans. The twelve remaining diagnostic-only
  differences cover duplicate pattern bindings, empty and multiple declaration
  parsing, missing captures, trailing output, S3 transfer parsing, template
  annotations, conflicting or decoy lexical evidence, and type-parameter
  noncapture.
- Rejected generated recursive binders and transfer failures. The
  `entry_recursive_bad_binder`, `entry_transfer_failure` and
  `s3-transfer/entry_overflow` fixtures produce a Stage-0 compiler failure
  (exit 2) and a Stage-1 source rejection (exit 1). Their failure
  classification and diagnostics still require reconciliation.
- Helper-owned quotation metadata. A dependency's public helper `emit` can
  return `syntax { private_value () }` with `private_value` defined privately
  in that dependency. An importing transformer returns the fragment in
  `ExpressionNode(emit (), invocation_origin(input))`. The probe currently
  fails with `core.validation.provenance` in Stage-0 and `type.unbound-binder`
  in Stage-1. Correct both compiler paths against the quotation rules before
  requiring differential parity for this case.
