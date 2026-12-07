# Architect-to-Filler Hole Delegation

Use delegation only when a module has multiple independent holes or a hole requires focused search over contracts, Scope phases, linear uses, or effect rows. Single-session authoring is the default.

## Architect Handoff Payload

Open the revision and inspect the target hole before delegating. Pass a compact brief containing:

- `entry`: entry file path relative to the workspace.
- `revision`: pinned revision token from `check_skeleton`.
- `hole`: exact `{"file", "label", "offset"}` selector.
- `assumption_policy`: `"allow"` or `"deny"` (state explicitly if `"deny"` is required).
- `request`: the compact `inspect_hole` payload (expected type, `effect_row`, bindings, and `obligations`).
- `constraints`: any style, helper, or non-assumption requirement not captured in the hole's type.

## Hole-Filler Rules

1. Do not edit workspace files; editing makes the shared `revision` stale for sibling fillers.
2. If needed bindings are omitted (`omitted_bindings > 0`), call `inspect_hole` with `expanded: true` (paginating via `binding_start = next_binding`) on the same `revision`.
3. Propose up to 16 ordered ordinary expression snippets (simplest/most direct first; no `newtype` or `scope<S>` declarations) and call `check_candidates(revision, hole, candidates)`.
4. If all candidates fail, read the ordered `trials` diagnostics (`contract.postcondition`, `contract.precondition`, `type.value-usage`, `effect.*`) and run at most one refined batch.
5. Return:
   - winning `expression` and exact `selection` object when a candidate checks, or
   - the blocking diagnostic summary and why no local expression suffices (for example, a missing helper or wrong signature).

## Architect Integration

- For one winning hole without disk edits yet: call `check_skeleton(entry, replay=selection)` to obtain the next immutable revision.
- When integrating multiple parallel hole winners: write all winning expressions into source, then call `check_skeleton(entry)` once to verify the combined module and refresh byte offsets for any remaining holes.
