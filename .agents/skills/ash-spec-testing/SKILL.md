---
name: ash-spec-testing
description: Use when running Ash fixtures, contract or law property tests, shrinking counterexamples, or replaying seeded and concrete cases via ash mcp run_spec_test.
---

# Ash specification testing

Use [manifests.md](references/manifests.md) for exact manifest JSON shapes,
typed value encodings, limits, and native-provider CLI commands, and
[mcp-contract.md](../ash-hole-authoring/references/mcp-contract.md) for
revision/status recovery. Governing sources:
[AD-0022](../../../docs/decisions/AD-0022-on-demand-property-testing.md) and
[ash.md](../../../docs/tools/ash.md#property-manifests).

## Admission precondition

`run_spec_test` executes only after complete source checking, assumption
admission, and independent Core validation:

1. Start from a `checked` revision returned by `check_skeleton`, or supply an
   exact `replay` selection that completes the entry.
2. An `incomplete` entry refuses execution; finish remaining holes with
   [ash-hole-authoring](../ash-hole-authoring/SKILL.md) first.
3. If the entry requires an explicit native provider, do not call
   `run_spec_test`; follow the native-provider CLI handoff in
   [manifests.md](references/manifests.md#native-provider-cli-handoff).

## Running tests

1. **Fixtures**: Run `run_spec_test(revision, spec)` with `"kind": "fixture"` to
   verify an exact closed result/type or an expected runtime failure
   (`runtime.work-budget-exhausted`) under explicit `work_limit`.
2. **Contract and law properties**: Run `run_spec_test` with
   `"kind": "property"`:
   - Always include deliberate `boundary` inputs (zero, negative, threshold,
     empty/constructor edge cases) alongside `generator` (`integer_range` or
     `samples`).
   - Omit `seed` for fresh exploratory sampling; supply a 16-hex-digit `seed`
     for repeatable runs.
   - Use `"shrinker": "structural"` to minimize failing inputs, or `"none"` to
     keep the first failing input.
3. **Inspect the report**: Record `test.status`, `test.seed`,
   `test.fingerprint`, `test.cached`, and any `test.counterexample`.

## Counterexample debugging and replay loop

When `test.status == "counterexample"`:

1. Record `seed`, `fingerprint`, `counterexample.original`, and
   `counterexample.smallest_found`.
2. To reproduce the exact batch on unchanged inputs, pass `seed` and
   `exact_replay: fingerprint` (add `"force_rerun": true` to bypass the result
   cache while reusing prepared Core).
3. After editing the implementation, reopen the revision with `check_skeleton`,
   then run `run_spec_test` with `"concrete": counterexample.smallest_found`
   (and `original` if distinct) to verify the fix against the exact failing
   typed input before running a fresh unseeded batch.

When `test.status == "insufficient_admitted"`, preconditions discarded all
attempts; add admitted `boundary` cases or narrow the generator range.

## Cache and authority rules

- The property result cache is separate from the verified Core cache. Editing a
  private provider body changes the executable fingerprint and invalidates prior
  test hits.
- Current revision and `assumption_policy` checks run before serving a cached
  hit; an `allow`-policy hit cannot satisfy a `deny`-policy revision.
- Passing tests are runtime observations only. They carry no proof or
  assumption-discharge authority; use
  [ash-trust-audit](../ash-trust-audit/SKILL.md) to eliminate `unsafe assume`.
