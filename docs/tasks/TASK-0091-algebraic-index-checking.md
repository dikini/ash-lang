# TASK-0091: Algebraic index checking

- ID: `TASK-0091`
- Status: active
- Related: [CP-0044](../proposals/CP-0044-algebraic-index-checking.md),
  [AD-0019](../decisions/AD-0019-verified-core-modules-and-incremental-cache.md)

> This task organizes work. It does not define Ash semantics.

## Dependencies

The accepted proposal is on `codex/cp-0044-acceptance-review` at
`00447c21` above the source-hole integration at `42d39020`. Use this
checkout as the delivery candidate and run one Cargo job. Keep existing
untracked files outside the candidate.

## Work

The first production path starts with an opaque `Plan` declaration in one
source module. Its importer infers the suffix when calling `stripRead` and
executes the checked selection through the ordinary source driver.

| Checkpoint | Producer and consumer | Verification | CP-0044 evidence |
| --- | --- | --- | --- |
| A | Parser and resolver produce kinded index operands and defining generator identities. The source checker consumes them under the existing binder and structural work policies. | Parse, resolve, and execute the opaque import. Reject incorrect index kinds, order, and identities. | 1–3 |
| B | Source inference retains origin-bearing equations. Closure and candidate trials consume the same obligations and substitutions. | Run split fixtures with monomorphic, generalized, unused, and hole-candidate uses. | 3–4 |
| C | The checked source module supplies canonical types and generator facts to independent Core admission and the verified summary. Source-backed link and cache consumers check the same facts. | Run cold and warm source paths. Reject forged generators and inference variables. | 1, 3, 5 |
| D | Typed pre-lowering key uses and instantiations supply the restriction fixed point. Independent producer verification authenticates the uses and recomputes restrictions for checked Core and summaries. Calls, re-exports, and linking consume the verified positions. | Compare erased keys, filled candidates, recursive and local propagation, interface method arguments, and warm summary hashes. | 2, 6–7 |
| E | Effect Core's lexical type arguments supply the runtime instantiation context. The evaluator's ledger pays for substituted forms before retention. | Run symbolic trace expansion within a budget and require exhaustion under a short budget. | 8 |
| F | The delivery candidate advances through independent review, a frozen workspace gate, and authorized integration. | Run `cargo xtask verify`, check the specification against tested behavior, and record review and retention evidence. | 1–8 |

The implementation order is A with its Core and summary consumers from C,
then B, the remaining admission checks in C, D, and E. One local writer owns
the connected path. The source checker keeps unresolved equations; verified
Core and summaries accept closed index arguments. Each consumer charges its
own existing ledger. Generator identities retain the defining module across
import routes and keep their declaration visibility.

## Progress

The branch implements trace and dimension syntax, normalization and bounded
inference through the ordinary source driver. Focused fixtures cover opaque
types, hidden generator identity, local and imported restrictions, re-exports,
and source-hole review and replay.

The producer rechecks pre-erasure uses against expanded source and the actual
filled candidates. It compares each use's owner, identity, and ordered actuals
with the retained records, authenticates generic imports against verified
source schemes, and recomputes the least restriction set.

Focused tests cover altered or omitted inferred actuals, an omitted deferred
key from a filled candidate, and the semantic hash change from a body-only
restriction. Separate tests exercise work exhaustion during source inference,
Core type application, and runtime instantiation. The final workspace gate
and acceptance remain open.

## Verification

Pin the candidate and inputs before final verification. Run
`cargo test --locked --test algebraic_indices` for the connected fixtures and
the focused producer-validation and runtime-budget tests for those boundaries.
Inspect the diff and documentation links, then run `cargo xtask verify` on
the complete candidate. The original eight criteria remain open until the
required evidence and review are retained.
