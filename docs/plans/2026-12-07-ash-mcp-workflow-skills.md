# Ash MCP Workflow Skills Implementation Plan

> **For Claude:** REQUIRED SUB-SKILL: Use superpowers:executing-plans to implement this plan task-by-task.

**Goal:** Create three portable, client-agnostic agent skills in `.agents/skills/` (`ash-hole-authoring`, `ash-spec-testing`, `ash-trust-audit`) with concise reference files grounded in `AD-0021`, `AD-0022`, `docs/tools/ash.md`, and the `ash mcp` implementation.

**Architecture:** Each workflow gets its own narrow-trigger `SKILL.md` under `.agents/skills/`. Shared MCP tool schemas, statuses, and limits live once in `.agents/skills/ash-hole-authoring/references/mcp-contract.md`; optional architect-to-filler delegation lives in `delegation.md`; fixture/property/law manifest schemas and CLI handoffs live in `.agents/skills/ash-spec-testing/references/manifests.md`.

**Tech Stack:** Markdown skills (`.agents/skills/`), Ash `ash mcp` stdio protocol (`2025-11-25`), Python 3 for link and JSON payload validation.

---

### Task 1: Create `ash-hole-authoring` shared MCP contract and delegation references

**Files:**
- Create: `.agents/skills/ash-hole-authoring/references/mcp-contract.md`
- Create: `.agents/skills/ash-hole-authoring/references/delegation.md`

**Step 1: Write `.agents/skills/ash-hole-authoring/references/mcp-contract.md`**

Include:
- Exact input schemas for `check_skeleton`, `inspect_hole`, `check_candidates`, `run_spec_test` (matching `src/driver/services/mcp.rs:315-389`, noting `additionalProperties: false` on every object).
- Shared object shapes: `hole` (`{file, label, offset}`), `fill` (`{hole, expression}`), `replay` (`{revision, siblings, candidate, index, binding}`).
- Exact `ServiceReport.status` values (`checked`, `rejected`, `incomplete`, `stale`, `unavailable`, `exhausted`, `cancelled`, `invalid_request`, `failed`) and `completed_stage` values (`input`, `discovery`, `hole_context`, `producer_validation`, `entry_admission`, `spec_test`) from `src/driver/services.rs:52-71, 257-271`.
- Service limits from `docs/tools/ash.md` and `src/driver/services.rs:41-47`:
  - 8 retained distinct revisions
  - 4 MiB discovery source bytes, 4,096 lookup observations
  - 256 KiB request limit, 256 KiB report payload budget, 1 MiB framed response budget
  - Queue bound: 4 queued requests + 1 active
  - 16 candidates max per `check_candidates`, ≤4,096 B per expression, 2 concurrent trials, no verified module cache writes during trials
  - 64 fills max and 65,536 expression bytes total in overlays
  - 8 bindings default in compact `inspect_hole` (plus restricted-permission & proposition-referenced bindings), 32 bindings per expanded page via `binding_start` / `next_binding`
- Status recovery table (`stale`, `unavailable`, `incomplete`, `rejected`, `exhausted`, `cancelled`).
- CLI equivalents (`ash check-skeleton`, `ash test`, `ash --review-synthesis`).

**Step 2: Write `.agents/skills/ash-hole-authoring/references/delegation.md`**

Include:
- When to delegate (multiple independent holes or complex contract/Scope/linear synthesis).
- Exact compact handoff payload from architect to filler: `entry`, `revision`, `hole` selector (`{file, label, offset}`), inspected `request` (or instruction to call `inspect_hole`), `assumption_policy`, and any design constraints.
- Filler rules: read-only (no workspace edits), use `inspect_hole` expansion if needed, run `check_candidates`, return winning expression + exact `selection` (or concise rejection diagnostics).
- Architect integration: replay `selection` via `check_skeleton` or write expression to source and reopen revision.

**Step 3: Verify references against compiler source**

Run:
```bash
python3 -c '
from pathlib import Path
for p in [
    ".agents/skills/ash-hole-authoring/references/mcp-contract.md",
    ".agents/skills/ash-hole-authoring/references/delegation.md",
]:
    assert Path(p).is_file() and Path(p).stat().st_size > 0, p
print("OK")
'
```
Expected: `OK`

---

### Task 2: Create `ash-hole-authoring/SKILL.md`

**Files:**
- Create: `.agents/skills/ash-hole-authoring/SKILL.md`

**Step 1: Write `.agents/skills/ash-hole-authoring/SKILL.md`**

Frontmatter:
```yaml
---
name: ash-hole-authoring
description: Use when authoring Ash modules skeleton-first, filling ?holes, diagnosing type, effect-row, Scope, linear-use, or contract errors via ash mcp, or delegating hole fills.
---
```

Body (concise, active voice, matching `.agents/skills/ash-developer/SKILL.md` style):
1. Link `references/mcp-contract.md`, `references/delegation.md`, `docs/decisions/AD-0021-revision-bound-compiler-services.md`, and `docs/tools/ash.md`.
2. Skeleton-first authoring loop:
   - Author signatures, types, contracts, laws, and `?name` holes in admitted expression positions (keep `newtype` and `scope<S>` in source).
   - `check_skeleton` → resolve first owning blocking diagnostic if `rejected`; select reached hole if `incomplete`.
   - `inspect_hole` (compact first; paginate `expanded: true` with `binding_start = next_binding` only if needed) — read expected type, `effect_row`, `copy`/`drop`/`retained_support`/`residual_use`, `scope_phases`, `scope_apartness`, `index_equations`, `pending_call_precondition`, `active_scoped_assumptions`.
   - `check_candidates` (ordered batch ≤16 snippets) → inspect ordered trial reports and `selection`.
   - Chain `selection` via `check_skeleton(entry, replay=selection)` or edit source and reopen `check_skeleton` to refresh byte offsets.
3. Hole-based diagnosis & repair: replace a failing subexpression temporarily with `?diag`, inspect compiler obligations, test fixes in one batch.
4. Optional delegation: point to `references/delegation.md`.
5. Handoffs: once `status == "checked"`, hand off to `ash-spec-testing` for behavioral/property checks and `ash-trust-audit` if `notices` is non-empty or strict admission is required.

**Step 2: Verify file exists and frontmatter is valid**

Run:
```bash
head -n 6 .agents/skills/ash-hole-authoring/SKILL.md
```
Expected: Valid YAML frontmatter with `name: ash-hole-authoring` and trigger-focused `description`.

---

### Task 3: Create `ash-spec-testing` skill and manifest reference

**Files:**
- Create: `.agents/skills/ash-spec-testing/references/manifests.md`
- Create: `.agents/skills/ash-spec-testing/SKILL.md`

**Step 1: Write `.agents/skills/ash-spec-testing/references/manifests.md`**

Include exact JSON shapes verified against `src/driver/spec_property.rs` and `docs/tools/ash.md`:
- Fixture manifest: `{"kind": "fixture", "expected": {"kind": "result", "value": "...", "value_type": "..."}, "work_limit": 100000}` and failure form `{"kind": "failure", "reason": "runtime.work-budget-exhausted"}`.
- Contract property manifest: `property: {"kind": "contract", "declaration": "mod.fn"}` (or `@root.mod.fn`), `subject`, `boundary`, `generator` (`integer_range` with string `minimum`/`maximum`, or `samples` with `values`), `shrinker` (`structural` or `none`), `cases` (≤256), `shrink_steps` (≤2,048), `work_limit` (≤10,000,000), optional `seed` (16 hex digits), `exact_replay` (prior `fingerprint`), `concrete` (typed `CaseValue`), `force_rerun`.
- Law property manifest: `property: {"kind": "law", "instance": "LawName(op)"}`, optional `subject`, leading `forall` binder ordering (single value, tuple, or `unit`), contract leading-binder tuple layout (whole callable argument first, then `requires` binders, then `ensures` binders).
- Typed `CaseValue` encodings: `unit`, `bool`, `int` (signed decimal string), `tuple` (`fields`), `constructor` (`module`, `nominal`, `name`, optional `payload`).
- `PropertyStatus` values: `incomplete`, `passed`, `counterexample`, `insufficient_admitted`, `program_failure`, `generator_failure`, `oracle_failure`, `exhausted`, `cancelled`.
- Native-provider CLI handoff: `ash build --output ./program --native-static[-for] ... --native-shared[-for] ... entry.ash` + run `./program`.

**Step 2: Write `.agents/skills/ash-spec-testing/SKILL.md`**

Frontmatter:
```yaml
---
name: ash-spec-testing
description: Use when running Ash fixtures, contract or law property tests, shrinking counterexamples, or replaying seeded and concrete cases via ash mcp run_spec_test.
---
```

Body:
1. Link `references/manifests.md`, `../ash-hole-authoring/references/mcp-contract.md`, `docs/decisions/AD-0022-on-demand-property-testing.md`, and `docs/tools/ash.md#property-manifests`.
2. Require a `checked` revision (or pass exact `replay` on `run_spec_test`). Route native-provider fixtures to `ash build` CLI.
3. Execution workflow: fixtures → contract/law properties with deliberate `boundary` cases + seeded generator.
4. Counterexample & replay loop: record `seed` and `fingerprint`, reproduce with `exact_replay` (`force_rerun: true` to bypass cache), verify fixes first with `concrete: counterexample.smallest_found` (and `original`), then run a fresh unseeded batch.
5. Authority & cache rules: body edits invalidate cached results; strict policy rejects cached `allow` results when assumptions exist; test outcomes are observations and never discharge proofs or assumptions.

**Step 3: Validate all JSON examples in `manifests.md`**

Run a Python script to extract every `json` fenced block in `manifests.md` and verify `json.loads` succeeds cleanly.

---

### Task 4: Create `ash-trust-audit/SKILL.md`

**Files:**
- Create: `.agents/skills/ash-trust-audit/SKILL.md`

**Step 1: Write `.agents/skills/ash-trust-audit/SKILL.md`**

Frontmatter:
```yaml
---
name: ash-trust-audit
description: Use when auditing unsafe assume notices, checking local or private transitive assumptions, or hardening Ash modules for strict assumption_policy deny admission.
---
```

Body:
1. Link `../ash-hole-authoring/references/mcp-contract.md`, `../ash-hole-authoring/SKILL.md`, `docs/decisions/AD-0021-revision-bound-compiler-services.md`, `docs/decisions/AD-0022-on-demand-property-testing.md`, and `docs/tools/ash.md`.
2. Inventory step: `check_skeleton(entry, assumption_policy="allow")` → inspect `notices` (`contract.assumed`, coordinate, `identity`, import route) and `obligations.active_scoped_assumptions` at relevant holes.
3. Strict admission check: `check_skeleton(entry, assumption_policy="deny")` and (when executing tests) `run_spec_test` on the strict revision. Note that warm module caches and `allow`-policy test caches do not bypass strict admission.
4. Discharge loop: replace each assumed body/obligation with a `?hole`, open revision under `assumption_policy="deny"`, inspect obligations, use `check_candidates` to verify a non-assumed implementation/proof, edit source, and recheck until `status == "checked"` and `notices == []`.
5. CLI confirmation: `ash --deny-assumed`, `ash build --deny-assumed`, and `ash test --assumption-policy deny`.

---

### Task 5: End-to-End Verification (Links, JSON Payloads, Style, Trigger Audit)

**Files:**
- Verify all files created in Tasks 1–4.

**Step 1: Run automated markdown link and JSON block validator**

Run:
```bash
python3 - <<'EOF'
import json, re
from pathlib import Path

files = [
    Path(".agents/skills/ash-hole-authoring/SKILL.md"),
    Path(".agents/skills/ash-hole-authoring/references/mcp-contract.md"),
    Path(".agents/skills/ash-hole-authoring/references/delegation.md"),
    Path(".agents/skills/ash-spec-testing/SKILL.md"),
    Path(".agents/skills/ash-spec-testing/references/manifests.md"),
    Path(".agents/skills/ash-trust-audit/SKILL.md"),
]

link_re = re.compile(r"\[[^\]]+\]\(([^)]+)\)")
json_re = re.compile(r"```json\n(.*?)```", re.DOTALL)

for path in files:
    text = path.read_text()
    assert text.strip(), f"empty file: {path}"
    for target in link_re.findall(text):
        if target.startswith(("http://", "https://", "#")):
            continue
        rel = target.split("#", 1)[0]
        resolved = (path.parent / rel).resolve()
        assert resolved.exists(), f"broken link in {path}: {target} -> {resolved}"
    for idx, block in enumerate(json_re.findall(text)):
        json.loads(block)
print(f"Verified {len(files)} files: all links resolve and all JSON blocks parse.")
EOF
```
Expected: `Verified 6 files: all links resolve and all JSON blocks parse.`

**Step 2: Review prose against `docs/project/writing.md` and trigger isolation**

Check:
- Every `SKILL.md` is concise (target ≤80 lines), active voice, no architecture-by-adjective.
- Frontmatter names/descriptions do not overlap with `ash-developer`, `ash-orchestrator`, `ash-reviewer`, `reconstructing-ash-context`.
- No semantic claims invented outside `AD-0021`, `AD-0022`, `docs/tools/ash.md`, and `src/driver/services*`.
