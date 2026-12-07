# Ash MCP Tool Contract and Limits

Normative sources: [AD-0021](../../../../docs/decisions/AD-0021-revision-bound-compiler-services.md),
[AD-0022](../../../../docs/decisions/AD-0022-on-demand-property-testing.md),
and [ash.md](../../../../docs/tools/ash.md#revision-bound-compiler-services).

`ash mcp --workspace DIR [--root NAME=DIR]... [--cache-dir DIR|--no-cache] [--result-dir DIR]`
serves four tools over stdio MCP (`2025-11-25`). All four input objects reject unknown fields (`additionalProperties: false`).

## Shared Objects

- **`hole`** (exact selector):
  ```json
  {"file": "/abs/path/to/module.ash", "label": "body", "offset": 123}
  ```
  `offset` is the UTF-8 byte offset of `?`. Always copy `hole` from `check_skeleton` output; repeated labels in one file require exact offsets.
- **`fill`**:
  ```json
  {"hole": {"file": "/abs/path/to/module.ash", "label": "body", "offset": 123}, "expression": "x + 1"}
  ```
- **`replay`** (returned as `selection` by `check_candidates`):
  ```json
  {
    "revision": "...",
    "siblings": [],
    "candidate": {"hole": {"file": "...", "label": "body", "offset": 123}, "expression": "x + 1"},
    "index": 0,
    "binding": "..."
  }
  ```

## Tool Inputs

| Tool | Required fields | Optional fields |
| --- | --- | --- |
| `check_skeleton` | `entry` (string) | `assumption_policy` (`"allow" \| "deny"`), `selections` (`fill[]`, max 64), `replay` |
| `inspect_hole` | `revision` (string), `hole` | `expanded` (bool), `binding_start` (integer ≥ 0) |
| `check_candidates` | `revision` (string), `hole`, `candidates` (`string[]`, 1..=16) | `max_trials` (integer `0..=16`) |
| `run_spec_test` | `revision` (string), `spec` (`{"kind": "fixture" \| "property", ...}`) | `replay` |

## Response Fields

Every response carries `schema_version`, `revision`, `status`, `completed_stage`, `coverage`, `diagnostics`, `notices`, `holes`, `omitted_bindings`, `trials`, `selection`, and `test` (plus `next_binding` when paginated).

- **`status`**:
  - `checked` — requested check or inspection succeeded.
  - `incomplete` — reached holes remain; execution is refused until complete.
  - `rejected` — an owning source, contract, or assumption-policy check failed; inspect `diagnostics[0]`.
  - `stale` — workspace source or import route changed since `revision` was opened.
  - `unavailable` — `revision` was evicted or `hole` was not reached.
  - `exhausted` — compiler or request work/size limit reached.
  - `cancelled` — request interrupted; partial coverage may be present.
  - `invalid_request` — malformed arguments or unknown fields.
  - `failed` — non-source input or internal failure.
- **`completed_stage`**: `input`, `discovery`, `hole_context`, `producer_validation`, `entry_admission`, `spec_test`.
- **`coverage`**: `discovered_sources`, `discovery_complete`, `checked_modules`, `producer_artifacts` (combined Core + execution metadata digest per checked module).
- **`notices`**: separate from blocking `diagnostics`; lists checked explicit assumptions (`code: "contract.assumed"`, `identity`, `offset`, defining coordinate, import route).

## Status Recovery

| Status | Action |
| --- | --- |
| `rejected` | Fix the first owning diagnostic in `diagnostics[0]`; checking stops there and later holes are unreached. |
| `stale` | Re-run `check_skeleton(entry)`. Re-apply prior winning expressions as authored `selections` with refreshed offsets instead of `replay`. |
| `unavailable` | Re-run `check_skeleton(entry)` to obtain a fresh revision and current reached holes. |
| `incomplete` (on `run_spec_test`) | Finish remaining holes or pass an exact `replay` that completes the entry. |
| `exhausted` | Reduce candidate count/complexity, lower `max_trials`, or narrow property `cases`/`work_limit`. |
| `cancelled` | Retry with a fresh request; if a property test was cancelled, recover its persisted `seed` from the incomplete run record. |

## Service Limits

- **Revisions**: 8 most recently opened distinct revisions retained.
- **Discovery**: 4 MiB workspace source bytes; 4,096 filesystem lookup observations.
- **Transport**: 256 KiB request limit; 256 KiB report payload budget; 1 MiB framed response budget; queue depth 4 (+1 active).
- **Overlays**: 64 fills max; 65,536 expression bytes total.
- **Candidate trials**: 16 candidates max; 4,096 bytes per expression; 2 concurrent trials; trials write no verified module cache.
- **Hole inspection**: compact view shows 8 bindings (always retaining restricted-copy/drop bindings and resolved proposition dependencies); `expanded: true` pages at 32 bindings per call via `binding_start = next_binding`.

## CLI Equivalents

```sh
ash check-skeleton --workspace DIR [--assumption-policy allow|deny] [--selection-input FILLS.json | --replay-input SELECTION.json] ENTRY
ash test --workspace DIR [--assumption-policy allow|deny] [--replay-input SELECTION.json] --spec-input SPEC.json ENTRY
ash --review-synthesis [--synthesis-input FILE] ENTRY
```
