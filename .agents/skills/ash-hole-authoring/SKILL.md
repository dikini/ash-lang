---
name: ash-hole-authoring
description: Use when authoring Ash modules that involve effect rows or handlers, Scope/linear-use discipline, indexed types, contracts, or laws/proofs; when delegating ?hole fills; or after two failed compile attempts on a type, effect-row, Scope, linear-use, or contract diagnostic in any .ash file. Do NOT use for routine pure helpers, mechanical refactors, documentation edits, syntax-only fixes, or native-provider (foreign library) execution.
---

# Ash hole-driven authoring

Use [mcp-contract.md](references/mcp-contract.md) for exact tool schemas,
statuses, limits, and recovery rules. Governing sources:
[AD-0021](../../../docs/decisions/AD-0021-revision-bound-compiler-services.md)
and [ash.md](../../../docs/tools/ash.md#revision-bound-compiler-services).

## Choosing a route

Pick the authoring route by observable task signals rather than defaulting to
`ash-mcp` everywhere:

| Signal | Route |
| :--- | :--- |
| Routine pure ADTs/helpers, mechanical refactors, doc edits, syntax-only fixes, or native-provider (`foreign library`) execution | **Direct edit + `ash` CLI** |
| New `.ash` code using effect rows/handlers, `Scope`/linear resources, indexed types, `requires`/`ensures` contracts, or laws/proofs | **`ash-mcp` skeleton-first** (`check_skeleton` → `inspect_hole` → `check_candidates`) |
| **Two-strike escalation**: two consecutive `type.*`, `effect.*`, `scope.*`, `usage.*`, or `contract.*` rejections on the same expression | **Switch to `ash-mcp` diagnosis** (`?diag` → `inspect_hole` → `check_candidates`) |
| Property testing pure modules or auditing `unsafe assume` / `--deny-assumed` | **`ash-mcp`** (`run_spec_test` / `check_skeleton(assumption_policy="deny")`) |

## Skeleton-first loop

1. **Author the skeleton**: Write module imports, types, signatures, contracts
   (`requires`/`ensures`), laws, and `?name` holes in admitted expression
   positions (monomorphic or polymorphic global equations and `impl` method
   bodies with checked result types). Keep `newtype` declarations and fresh
   `scope<S>` expressions in surrounding source rather than candidate snippets.
2. **Pin a revision**: Call `check_skeleton(entry, assumption_policy?)`.
   - `rejected`: fix the first owning diagnostic in `diagnostics[0]` before
     inspecting holes; checking stops at that error and later holes are not
     reached.
   - `incomplete`: select a reached hole from `holes` using its exact
     `{"file", "label", "offset"}` selector (required when labels repeat).
   - `checked`: no holes remain.
3. **Inspect obligations**: Call `inspect_hole(revision, hole)` compactly first.
   Read expected type, `effect_row`, visible bindings (`copy`, `drop`,
   `retained_support`, `residual_use`), and `obligations`:
   - `scope_phases` (`Unissued`, `Live`, `Closed`) and `scope_apartness`
   - `index_equations` (for indexed types such as `Plan`)
   - `pending_call_precondition` (callee input clause where `arg` is the hole value)
   - `active_scoped_assumptions` (live lexical premises at a terminal `Unit` hole)
   Only if needed bindings are missing (`omitted_bindings > 0`), call
   `inspect_hole` with `expanded: true` and paginate via
   `binding_start = next_binding` on the same `revision`.
4. **Check candidates**: Order up to 16 ordinary expression snippets (simplest
   and most likely first, ≤4,096 bytes each) and call
   `check_candidates(revision, hole, candidates, max_trials?)`.
   - Trials run in isolated checking state and write no verified module cache.
   - A winner returns an exact `selection` when it checks (including when
     unrelated sibling holes remain unresolved in the module, or after earlier
     candidates fail with `rejected` diagnostics such as `type.*`,
     `contract.postcondition`, `contract.law-open`, or `contract.assumed`).
     Chain the returned `selection` via `check_skeleton(entry, replay=selection)`
     to advance to the next sibling hole.
   - If all candidates fail, use the ordered `trials` diagnostics to refine
     snippets, add a helper, or decompose the hole into smaller holes.
5. **Apply or persist**:
   - To keep exploring without editing disk: call
     `check_skeleton(entry, replay=selection)` to obtain the next immutable
     revision and move to the next hole.
   - To persist to source: write the winning expression into the file, then
     call `check_skeleton(entry)` to refresh byte offsets for remaining holes.
     Do not reuse an old `replay` after editing source; pass saved expressions
     as authored `selections` with updated offsets if needed.

## Compiler-guided diagnosis

When an existing expression fails with an unclear type, effect-row, Scope,
linear-use, or contract diagnostic:

1. Temporarily replace the failing subexpression with `?diag`.
2. Run `check_skeleton` → `inspect_hole` to read the compiler's exact expected
   computation, residual uses, Scope phases, and pending preconditions.
3. Test candidate fixes in one `check_candidates` batch before editing disk.

## Optional delegation

For multiple independent holes or deep contract/Scope synthesis, follow
[delegation.md](references/delegation.md) to hand `(revision, hole, request)`
to a read-only hole-filler agent.

## Handoffs

Once `check_skeleton` returns `status: "checked"`:
- Use [ash-spec-testing](../ash-spec-testing/SKILL.md) to run fixtures,
  contract properties, or law instances.
- Use [ash-trust-audit](../ash-trust-audit/SKILL.md) when `notices` is
  non-empty or strict admission (`assumption_policy: "deny"`) is required.
