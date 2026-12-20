# TASK-0119: Stage-1 algebraic indices and complete machine numerics

- ID: `TASK-0119`
- Status: done
- Related: [AD-0006](../decisions/AD-0006-front-end-semantic-boundaries.md),
  [AD-0007](../decisions/AD-0007-typed-core-dialects.md),
  [AD-0008](../decisions/AD-0008-explicit-evaluator-machine.md),
  [TASK-0114](TASK-0114-stage-1-manifests-check-and-foreign-foundations.md)

> This task organizes work. It does not define Ash semantics.

## Dependencies

Depends on [TASK-0114](TASK-0114-stage-1-manifests-check-and-foreign-foundations.md).
Follow the normative [algebraic indices rules](../../spec/static-semantics.md#algebraic-indices)
and [machine scalar rules](../../spec/static-semantics.md#machine-scalars).

## Work

1. Implement full algebraic index checking in `stage1/src/types/`: ordered
   traces and dimensions, canonical index normalization, and bounded inference
   and equation solving.
2. Complete the canonical machine scalar suite across `stage1/src/{resolve,types,eval,emit}/`:
   full signed and unsigned widths (`I8`, `I16`, `I32`, `I64`, `ISize`, `U8`,
   `U16`, `U32`, `U64`, `USize`), `F32` and `F64`, contextual floating-point
   literals, checked overflow/division effects, and Linux x86-64 per-operation
   floating-point status.
3. Add pure `law`/`prove` checks for canonical index normalization and
   differential parity tests against Stage-0.

## Progress

- Context reconstructed against the current static and dynamic semantics and the
  Stage-0 algebraic-index and machine-numeric fixtures.
- Connected delivery has two implementation slices. Index terms must survive
  CST projection, resolution, scheme instantiation, substitution, checking and
  Core publication. Machine scalars must share canonical identities,
  signatures and runtime representations from resolution through evaluation and
  emission. The standalone runtime must preserve full-width integer conversions
  and width-specific floating-point bits.
- The acceptance path uses `stage1/scripts/test_index_numeric_parity.py` and the
  existing Stage-1 verification suites against one integrated compiler. The
  reviewer checks both implementation slices and the integrated evidence.
- Checked-hole synthesis and warm-cache persistence belong to TASK-0120 and
  TASK-0121.
- The oracle accepts the deferred dimension and trace fixtures, exact midpoint
  and subnormal float literals, and all four linked numeric fixtures. Stage-0
  standalone and restored evaluator outputs agree on the linked cases, and the
  scalar fixture also agrees with the C reference.
- Native integer arithmetic now retains inline values up to signed 128-bit and
  uses sign/magnitude limbs for larger values. The native runtime passed a
  warning-denied C11 syntax check and 2,900 boundary and seeded arithmetic
  cases under AddressSanitizer and UndefinedBehaviorSanitizer. These include
  cancellation back into the machine-scalar range. Native float rendering
  matched Rust's observation format for 3,014 seeded and boundary bit patterns
  and preserved the seeded rounding mode, exception flags, and `errno`.
- Two integrated checks exhausted Stage-0's 64,000,000-unit graph-wide
  interface and constraint budget at the final main-module import. Between
  those checks, the implementation removed duplicate machine inventories,
  compacted the substitution state, and simplified the float algorithms.
  The host budget increases to 96,000,000 in Stage-0 0.1.7. The updated
  toolchain is installed and `ash doctor` reports ready with fingerprint
  `db42a8575ee5cce82531b1c025e71c43dcc39d3606d544806691a94538e6504d`.

- The fixed-index source-to-Core checks pass for canonical indices, dimension
  inference with both signs, indexed nominal identity, generalized local trace
  functions and deferred dimension equations. The strict pure index property
  suite passed, including a cumulative meter test. The complete Stage-1
  manifest passed `ash check --deny-assumed` on Stage-0 0.1.7; native compiler
  construction and integration parity are in progress.

- The first integrated candidate passed 89/94 index/numeric parity checks,
  including all four linked native/evaluator/C fixtures, and 49/49 qualified
  parity checks. The captured-index local scheme needs final substitution at
  publication. Three negative cases reject the same erroneous program with
  different diagnostic reasons. Existing run and standalone-build suites
  exposed five ordinary Core node-type regressions, which are being corrected
  before final integration.

- Final local scheme publication applies the closing substitution. Pure local
  binding generalization also applies within CPS lowering. Core authenticates
  generated evidence formals while checking indexed arguments and value kinds.
  The seven direct index cases and three polymorphic evidence reproductions
  passed focused validation. The corrected full manifest passed strict checking
  and native compiler construction. The final regression, bootstrap,
  differential and Rust gate sequence passed.
- The first candidate matched all 157 syntax corpus cases, including the former
  native signed-integer wrap deviation from TASK-0118. The final self-hosted
  candidate repeated the corpus successfully.

## Verification

- Differential parity against Stage-0 on algebraic-index, machine-scalar,
  contextual float literal, and float-status fixtures (evaluator and native
  builds).
- Existing Stage-1 pure suite, differential corpora, and bootstrap check remain
  green.

- The corrected `ash1` passed 94/94 index and numeric parity checks, 42/42
  check tests, 81/81 run comparisons, 26/26 effect tests, 25/25 standalone
  builds and 49/49 qualified parity checks.
- Bootstrap passed with byte-identical `ash2` and `ash3` binaries at SHA-256
  `c0ba72d276f3cba8741750aca42b3919d0baa5a1e57012716c6b22e3c6d81a71`.
  Direct `ash2` strict self-check and 94/94 index and numeric parity checks
  also passed. Direct `ash2` repeated all six suites successfully, with the
  same counts as `ash1`.
- The direct `ash2` differential corpora matched Stage-0 in all 767 lexer,
  parser and parse-tree cases per stage, all 23 curated run cases and all 157
  syntax run cases.
- Independent review confirmed the closing substitution, CPS local
  generalization, Core value-kind validation, and cumulative index
  normalization and unification work bounds. The integrated gates satisfy the
  remaining review condition.
- The pure suite first exposed an outdated nominal-category fixture and
  runtime-budget exhaustion in two seeded property entries. The nominal
  fixture now constructs an ordinary nominal. Core transformation and
  evaluator preservation trials are divided into four entries each, retaining
  every original seed and assertion under the 40,000,000-unit per-entry work
  limit. The corrected nominal fixture and all eight property entries passed.
  The loader, scalar, contract soundness and LLVM emission fixtures likewise
  retain their assertions in separate budgeted entries. All 85 current pure
  fixture entries passed under the original per-entry work limit, reconciled
  against their current source hashes.
- `cargo xtask verify --reuse` executed and passed all seven verification
  stages against the final implementation and fixtures. The earlier run's
  test command passed but its receipt was invalidated by fixture edits.

## Discoveries

- The baseline rejects a monomorphic trace split before a subsequent annotation
  can solve its equation. It also accepts canceled dimension binders and some
  indexed interface and effect keys that Stage-0 rejects.
- The baseline native integer representation cannot be assumed to preserve the
  full unsigned 64-bit range. Numeric acceptance includes conversions at that
  boundary and exact contextual float literal rounding. Oversized intermediate
  `Int` values must remain exact because later arithmetic can return them to a
  scalar conversion range.

## Deviations

- The Stage-0 implementation capacity increases from 64,000,000 to 96,000,000
  interface and constraint work units across a module graph. The named
  `internal.resource.constraint-work` boundary and cumulative accounting stay
  in place. The Rust boundary fixture derives its constructor width from the
  constraint and import-edge limits so it exhausts the intended resource owner
  with the larger budget. Its resolution-stage and reason assertions remain.
- Three negative differential cases use equivalent rejection reasons:
  `kind.index-free-argument` / `type.indexed-key`, `type.argument` /
  `type.binding-initializer`, and `effect.row-union-ambiguous` /
  `type.effect-row-mismatch`. An ordinary result mismatch also maps
  `type.definition-result` to `type.mismatch`. Diagnostic parity is tracked
  by [TASK-0121](TASK-0121-stage-1-cache-incremental-native-and-diagnostics-parity.md).
