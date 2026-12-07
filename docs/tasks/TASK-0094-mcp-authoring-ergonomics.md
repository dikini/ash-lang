# TASK-0094: MCP authoring ergonomics for Stage-1

- ID: `TASK-0094`
- Status: complete
- Related: [DN-0087](../design/DN-0087-mcp-authoring-usability-for-stage-1.md),
  [AD-0021](../decisions/AD-0021-revision-bound-compiler-services.md),
  [AD-0022](../decisions/AD-0022-on-demand-property-testing.md),
  [DN-0085](../design/DN-0085-standard-library-abstractions.md)

> This task tracks the four scoped compiler-service ergonomics fixes motivated
> by [DN-0087](../design/DN-0087-mcp-authoring-usability-for-stage-1.md). It
> does not alter Ash language semantics.

## Work

| Slice | Scope | Primary files | Verification |
| --- | --- | --- | --- |
| 1. Nominal type names in `inspect_hole` | Always format `expected_type` and `bindings[].value_type` via `registry.display_type_with_inference(ty, false)` instead of falling back to `Type::fmt` (`<type:...>`) for non-indexed types. | `src/elaborate.rs` | Focused test checking `Option<Int>` and `OptInt` appear by source name in `inspect_hole`. |
| 2. Concrete `contract.fragment` cause | Surface `detail` from `TypeReason::ContractFragment` as a structured `contract_cause` fact in JSON diagnostics and in `run_spec_test` property elaboration errors. | `src/elaborate.rs`, `src/presentation.rs`, `src/driver/spec_property_entry.rs` | Focused tests verifying `contract_cause` fact on `newtype` / nonlinear `I.mul` / `run_spec_test` fragment failures. |
| 3. Sibling-hole tolerance in `check_candidates` | Preserve the target hole's `selected` state when a trial checks the target hole locally and then stops at an unrelated sibling `?hole`, and treat `contract.law-open` as a candidate rejection when it follows a trial fill without blocking later winners. | `src/elaborate.rs`, `src/driver/services.rs` | Focused test with two holes in one module confirming `check_candidates` on hole 1 distinguishes rejected vs locally checked candidates and returns a `selection` replay for chaining. |
| 4. Admit `?hole` in `impl` methods and polymorphic equations | Lift the `allow_synthesis_holes` restriction on polymorphic global equations and `impl` method equations whose signatures fix the checked result type, preserving checked-context and independent-Core-validation invariants. | `src/resolve.rs`, `src/elaborate.rs` | Focused tests for `?hole` inside `impl` method bodies and polymorphic functions via `check_skeleton`, `inspect_hole`, and `check_candidates`. |
| 5. Property failure detail & bare nominal law-method args | Share `format_property_failure` across `services.rs` and `spec_property_entry.rs` so `service.property` preserves underlying `TypeError::Source` details, and admit bare monomorphic nonrecursive nominal interface arguments (e.g., `Parity`) in selected-method law properties. | `src/driver/services.rs`, `src/driver/spec_property_entry.rs`, `src/elaborate.rs`, `src/contract/check.rs`, `src/contract/test_oracle/method.rs` | Focused tests verifying `P.Associative<Parity>(P.combine)` passes and `service.property` surfaces `contract.fragment` detail text. |

## Documentation

After all four slices pass verification:
- Update [DN-0087](../design/DN-0087-mcp-authoring-usability-for-stage-1.md) with observed evidence.
- Update [docs/tools/ash.md](../tools/ash.md) for the `contract_cause` fact and admitted hole positions.
- Update `.agents/skills/ash-hole-authoring/SKILL.md` and sync `plugins/antigravity/ash-mcp/` and `plugins/codex/ash-mcp/` (plus `~/.gemini/config/plugins/ash-mcp/`).

## Verification

Run focused unit/integration tests for each slice during development, then run the full relevant `cargo test` suites and re-verify the Algebra and Control smoke tests against the rebuilt `target/debug/ash` binary.
