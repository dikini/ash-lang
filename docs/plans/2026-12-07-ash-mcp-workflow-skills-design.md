# Ash MCP Workflow Skills Design

Date: 2026-12-07

## Goal

Provide portable, client-agnostic agent skills in `.agents/skills/` for authoring Ash programs and libraries (such as standard library and Stage-1 modules) using the revision-bound `ash mcp` compiler service.

## Governing Sources

- [AD-0021: Revision-bound compiler services](../decisions/AD-0021-revision-bound-compiler-services.md)
- [AD-0022: On-demand property testing](../decisions/AD-0022-on-demand-property-testing.md)
- [The `ash` Executable](../tools/ash.md#revision-bound-compiler-services)
- [DN-0083: A stdio compiler harness](../design/DN-0083-stdio-compiler-harness.md)
- Exact tool schemas and status enums in [mcp.rs](../../src/driver/services/mcp.rs), [services.rs](../../src/driver/services.rs), and [spec_property.rs](../../src/driver/spec_property.rs).

Skills encode workflow and cite accepted decisions and tool documentation. They do not define or alter Ash language semantics.

## Architecture

Three focused skills under `.agents/skills/`, with shared protocol and manifest details kept in `references/` files so each `SKILL.md` stays short and procedural:

```text
.agents/skills/
├── ash-hole-authoring/
│   ├── SKILL.md
│   └── references/
│       ├── mcp-contract.md
│       └── delegation.md
├── ash-spec-testing/
│   ├── SKILL.md
│   └── references/
│       └── manifests.md
└── ash-trust-audit/
    └── SKILL.md
```

### Skill Boundaries

| Skill | Trigger | Primary tools | Exclusions |
| --- | --- | --- | --- |
| `ash-hole-authoring` | Skeleton-first module authoring, filling `?hole`s, compiler-guided repair via temporary holes, or delegating hole fills | `check_skeleton`, `inspect_hole`, `check_candidates` | Does not execute tests or discharge transitive assumptions. |
| `ash-spec-testing` | Fixture verification, contract/law property testing, counterexample shrinking, seeded or concrete replay | `run_spec_test`, `check_skeleton` (CLI `ash build` for native providers) | Does not synthesize fills; test passes carry no proof or assumption-discharge authority. |
| `ash-trust-audit` | Auditing `unsafe assume` notices, checking local and transitive assumptions, hardening modules for strict admission | `check_skeleton`, `inspect_hole`, `check_candidates`, `run_spec_test` | Focuses on assumption elimination and strict admission. |

### Cross-Cutting Constraints

- **Client-agnostic**: Reference the four MCP tool names (`check_skeleton`, `inspect_hole`, `check_candidates`, `run_spec_test`) without hardcoding client-specific prefixes or config files.
- **Single-session default, optional delegation**: One agent can drive every workflow end-to-end. `ash-hole-authoring/references/delegation.md` defines a compact handoff payload when an architect delegates independent or complex holes to a read-only hole-filler agent.
- **Single source of protocol truth**: Exact input schemas (`additionalProperties: false`), status values (`checked`, `rejected`, `incomplete`, `stale`, `unavailable`, `exhausted`, `cancelled`, `invalid_request`, `failed`), and resource limits live once in `ash-hole-authoring/references/mcp-contract.md` and are linked from the other skills.
- **Native-provider CLI boundary**: `run_spec_test` and `ash test` use interpreter-backed Core with no native providers. Fixtures requiring explicit native providers route to `ash build --native-static[-for] / --native-shared[-for]` and executable execution.

## Workflows

### 1. `ash-hole-authoring`

1. Author module signatures, types, contracts (`requires`/`ensures`), laws, and `?name` holes in admitted expression positions (keep `newtype` and `scope<S>` in source).
2. Call `check_skeleton(entry, ...)` to pin a `revision`. Fix the first owning diagnostic on `rejected`; collect reached `holes` (`{file, label, offset}`) on `incomplete`.
3. Call `inspect_hole(revision, hole)` compactly first. Read expected type, `effect_row`, bindings (`copy`, `drop`, `retained_support`, `residual_use`), and `obligations` (`scope_phases`, `scope_apartness`, `index_equations`, `pending_call_precondition`, `active_scoped_assumptions`). Paginate with `expanded: true` and `binding_start = next_binding` (32/page) only when needed.
4. Call `check_candidates(revision, hole, candidates, max_trials?)` with up to 16 ordered snippets (≤4,096 B each). Trials are read-only and do not write the verified module cache.
5. Chain winning `selection` via `check_skeleton(entry, replay=selection)` or edit source and reopen `check_skeleton` to refresh byte offsets.
6. For opaque type, row, Scope, linear-use, or contract errors, replace the failing subexpression temporarily with `?diag` to inspect compiler-owned obligations and test fixes in a single candidate batch.
7. Recover cleanly from `stale` (reopen `check_skeleton`, pass prior winners as authored `selections` with updated offsets), `unavailable` (reopen after eviction beyond 8 retained revisions or unreached hole), and repeated labels (always use exact `offset`).

### 2. `ash-spec-testing`

1. Require a `checked` revision (or pass an exact `replay` on `run_spec_test`); `incomplete` entries refuse execution.
2. Select test mode:
   - Fixture: expected closed result/type or runtime failure (`runtime.work-budget-exhausted`) under explicit `work_limit`.
   - Contract property: `{"kind":"contract","declaration":"mod.fn"}` (or `@root.mod.fn`), optional alternate well-typed `subject`, `boundary` cases, `integer_range` or `samples` generator, `structural` or `none` shrinker, and bounds (`cases` ≤256, `boundary` ≤256, `shrink_steps` ≤2,048, `work_limit` ≤10,000,000).
   - Law property: `{"kind":"law","instance":"Law(op)"}` in entry namespace (`subject` optional; leading `forall` binders in declaration order as value, tuple, or `unit`).
   - Native-provider fixture: build and run via `ash build` CLI instead of `run_spec_test`.
3. Record `seed` (16 hex digits) and `fingerprint`. Distinguish `passed`, `counterexample`, `insufficient_admitted`, `program_failure`, `generator_failure`, `oracle_failure`, `exhausted`, and `cancelled`.
4. Replay exact batches with `seed` + `exact_replay: fingerprint` (`force_rerun: true` to bypass result cache). After fixing code, replay `concrete: counterexample.smallest_found` (and `original`) first, then run a fresh unseeded batch.

### 3. `ash-trust-audit`

1. Inventory active assumptions via `check_skeleton(entry, assumption_policy="allow")` and `notices` (`contract.assumed`, with defining coordinate, `identity`, and import route). Check `obligations.active_scoped_assumptions` at holes to separate active from expired premises.
2. Run `check_skeleton(entry, assumption_policy="deny")` (and `run_spec_test` on the strict revision) to catch local and private transitive assumptions even on warm caches or after an `allow` test cache hit.
3. Discharge each assumption by replacing it with a `?hole` under `assumption_policy="deny"`, inspecting obligations, and verifying a replacement with `check_candidates` until `check_skeleton(..., assumption_policy="deny")` returns `checked` with empty `notices`.
4. Confirm final builds/runs with `ash --deny-assumed` / `ash build --deny-assumed` (or `ash test --assumption-policy deny`).

## Verification

- Verify all JSON schemas, status names, and limits against `src/driver/services/mcp.rs`, `src/driver/services.rs`, and `src/driver/spec_property.rs`.
- Verify all markdown links resolve and follow `docs/project/writing.md`.
- Verify trigger descriptions are distinct from `ash-developer`, `ash-orchestrator`, `ash-reviewer`, and `reconstructing-ash-context`.
- Validate example JSON payloads against the schema rules (`additionalProperties: false` / `deny_unknown_fields`).
