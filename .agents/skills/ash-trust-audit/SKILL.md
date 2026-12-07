---
name: ash-trust-audit
description: Use when auditing unsafe assume notices, checking local or private transitive assumptions, or hardening Ash modules for strict assumption_policy deny admission.
---

# Ash assumption and trust audit

Use [mcp-contract.md](../ash-hole-authoring/references/mcp-contract.md) for
exact tool schemas and status recovery. Governing sources:
[AD-0021](../../../docs/decisions/AD-0021-revision-bound-compiler-services.md),
[AD-0022](../../../docs/decisions/AD-0022-on-demand-property-testing.md), and
[ash.md](../../../docs/tools/ash.md#revision-bound-compiler-services).

## 1. Inventory active assumptions

1. Call `check_skeleton(entry, assumption_policy="allow")`.
2. Inspect `notices` (separate from blocking `diagnostics`). Each entry with
   `code: "contract.assumed"` reports its `identity`, `offset`, defining
   source coordinate, and import route, including private transitive
   assumptions inside dependencies.
3. When checking a specific terminal `Unit` hole, call `inspect_hole` and check
   `obligations.active_scoped_assumptions`:
   - Non-empty array: checked explicit assumptions currently in lexical scope,
     matching the `identity` and `offset` reported in completed-check `notices`.
   - Empty array `[]`: checked scope with no active assumptions (for example,
     an assumption whose inner block has already expired).
   - Absent field: checking could not establish the scope within inspection
     limits.

## 2. Check strict admission

1. Call `check_skeleton(entry, assumption_policy="deny")`.
   - Any local or private transitive assumption returns `status: "rejected"`
     with diagnostic reason `contract.assumed` and the assumption inventory in
     `notices`.
   - Warm module caches do not bypass strict admission.
2. If running tests under strict policy, call `run_spec_test` on the
   `assumption_policy: "deny"` revision. An existing `allow`-policy test cache
   hit will not satisfy a strict revision.

## 3. Discharge assumptions

For each remaining assumption in `notices`:

1. Navigate to the defining source coordinate (local or provider module).
2. Replace the assumed expression or obligation with a `?hole` (or edit the
   definition) and open a revision with
   `check_skeleton(entry, assumption_policy="deny")`.
3. Follow [ash-hole-authoring](../ash-hole-authoring/SKILL.md): inspect the
   hole's obligations and run `check_candidates` against the `deny` revision.
   Any candidate that still relies on `unsafe assume` is rejected with
   `contract.assumed` and produces no `selection`.
4. Persist the verified replacement and repeat `check_skeleton(entry,
   assumption_policy="deny")` until `status == "checked"` and `notices == []`.

## 4. Final CLI confirmation

Before delivery, confirm strict admission through the CLI as well:

```sh
ash --deny-assumed ENTRY
ash build --deny-assumed --output ./program ENTRY
ash test --workspace DIR --assumption-policy deny --spec-input SPEC.json ENTRY
```

Passing property tests or fixtures never discharge an assumption; only removing
the `unsafe assume` and passing strict checking clears it.
