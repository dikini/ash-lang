# DN-0087: MCP authoring usability for Stage-1

- ID: `DN-0087`
- Status: accepted
- Related: [AD-0021](../decisions/AD-0021-revision-bound-compiler-services.md),
  [AD-0022](../decisions/AD-0022-on-demand-property-testing.md),
  [DN-0082](DN-0082-source-hole-snapshots-and-candidate-checking.md),
  [DN-0083](DN-0083-stdio-compiler-harness.md),
  [DN-0085](DN-0085-standard-library-abstractions.md),
  [TASK-0094](../tasks/TASK-0094-mcp-authoring-ergonomics.md)

> This design note records empirical findings from smoke-testing the `ash mcp`
> authoring workflows against planned Stage-1 standard library slices. It does
> not define Ash semantics.

## Question

Which compiler-service limitations in Stage-0 `ash mcp` materially slow down
agent-assisted authoring of Stage-1 (`ash`-in-`ash`) and standard library
modules, and which small fixes remove the main friction?

## Context

Two disposable standard-library slices from [DN-0085](DN-0085-standard-library-abstractions.md)
were authored, filled, tested, and audited through the live `ash mcp` stdio
adapter (protocol `2025-11-25`) using the portable skills in `.agents/skills/`:

- **Algebra**: `Semigroup`, `Monoid`, `Associative`, `LeftIdentity`,
  `RightIdentity` over `Int`, `Sum`, and `First`.
- **Control**: `Functor`, `Applicative`, `Option`, `Result<E>`, `List`,
  `traverse_list`, and monomorphic `OptInt` contracts.

### What worked

- `check_skeleton`, `run_spec_test`, and `assumption_policy: "allow" | "deny"`
  worked reliably as a structured compiler, test, and trust-audit harness.
- Transitive `unsafe assume` notices reported exact origin coordinates and
  import routes, and strict `assumption_policy: "deny"` rejected them cleanly.
- Constructor property tests (`OptInt`) produced counterexamples, shrank
  `OptSome(100)` to `OptSome(0)` in one step, and replayed `concrete` cases
  cleanly after edits.
- Single-hole `check_candidates` batches rejected bad type and postcondition
  candidates and returned exact `selection` replays.

### Friction observed

| Area | Observed behavior | Impact on Stage-1 authoring |
| --- | --- | --- |
| Hole type display | `inspect_hole` renders nominal types with internal IDs such as `<type:144:2:3>` and `<type:115:2:0><Int>` via `Display for Type` (`src/types.rs:2761`). | Agents and delegated hole-fillers cannot identify nominal types from `inspect_hole` without re-reading surrounding source files. |
| `contract.fragment` diagnostics | Crossing the static contract fragment (e.g., `newtype`, parameterized nominal sorts in `law`, higher-order calls, nonlinear `I.mul`, or two-method law elaboration) emits bare `contract.fragment` without naming the offending construct (`src/elaborate.rs:413`). | Agents spend multiple turns guessing which subexpression crossed the fragment boundary. |
| Multi-hole modules in `check_candidates` | When a module contains multiple `?hole`s, `check_candidates` on the first hole stops at the next sibling hole (`synthesis.unresolved`), marking every locally valid candidate `incomplete` and returning `selection: null`. | Forces one-hole-at-a-time edits instead of multi-hole skeleton authoring. |
| Hole placement | `src/resolve.rs:14491,15760` rejects `?hole` inside `impl` method bodies and polymorphic equations (`a synthesis hole needs a checked result position in a monomorphic equation`), and falls back to `presentation_error: "unsupported"`. | Stage-1 and stdlib code relies heavily on polymorphic functions and `impl` blocks; extracting monomorphic wrappers just to place a hole adds artificial ceremony. |
| `contract.law-open` trial status | A candidate failing a law check reports `incomplete` rather than `rejected`, suppressing `selection` for later `checked` candidates in the same batch. | Requires a second `check_candidates` call with only the winner to obtain `selection`. |

## Scoped fixes

Four targeted improvements remove most of the Stage-1 friction without
widening the logical proof fragment or changing language semantics:

1. **Source nominal names in `inspect_hole`**: format `expected_type` and
   `bindings[].value_type` using the module's resolved nominal type names
   (e.g., `Option<Int>`, `OptInt`) instead of `<type:graph:mod:decl>`.
2. **Concrete `contract.fragment` cause fact**: surface the existing `detail`
   string (already passed into `TypeError::new(TypeReason::ContractFragment, span, detail)`)
   as a structured JSON fact (e.g., `contract_cause`) and include it in human
   presentation and `run_spec_test` property elaboration errors.
3. **Sibling-tolerant `check_candidates` (and multi-hole reporting)**: allow
   `check_skeleton` to continue discovering holes across independent equations
   where possible, and let `check_candidates` distinguish "target hole checked
   locally, sibling holes remain" so agents see which candidate satisfied the
   target hole's own type/row/use/contract obligations.
4. **Admit `?hole` in `impl` methods and polymorphic equations**: lift the
   Stage-0 resolver gate (`allow_synthesis_holes`) where the enclosing
   signature already fixes the checked result type (polymorphic global
   equations and `impl` method equations), keeping the existing checked-context
   and independent-Core-validation invariants from
   [checked source-hole lowering](../../spec/elaboration.md#checked-source-hole-lowering).

## Non-goals

- Do not widen the decidable SMT/arithmetic contract fragment (nonlinear
  multiplication or higher-order polymorphism in `prove` remains out of scope).
- Do not change the MCP transport version (`2025-11-25`) or break existing
  JSON response keys.
- Do not change `AD-0021`'s exact replay invariant: a `selection` still
  requires complete entry admission when replayed into `run_spec_test`.

## Verification

1. `inspect_hole` on `Option<Int>` and `OptInt` returns human-readable nominal
   names (no `<type:...>` internal IDs).
2. `contract.fragment` diagnostics (from both `check_skeleton`/`check_candidates`
   and `run_spec_test`) expose a concrete cause fact identifying the rejected
   construct.
3. A multi-hole module reports reached holes cleanly and `check_candidates`
   distinguishes locally valid vs rejected candidates on the target hole.
4. `?hole` inside an `impl` method body and inside a polymorphic equation
   checks, inspects, and accepts candidate fills through `check_skeleton`,
   `inspect_hole`, and `check_candidates`.
5. Existing workspace tests (`cargo test`) remain green.
