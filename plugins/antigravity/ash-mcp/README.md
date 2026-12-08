# Ash MCP Plugin (Antigravity)

Bundles the `ash-mcp` stdio server and three Ash authoring skills:

- `ash-hole-authoring` — skeleton-first authoring, hole inspection, batched candidate checking, and optional architect-to-filler delegation.
- `ash-spec-testing` — fixture execution, contract and law property testing, counterexample shrinking, and seeded/concrete replay.
- `ash-trust-audit` — assumption inventory, `active_scoped_assumptions`, and strict `assumption_policy: "deny"` hardening.

## Configuration

`mcp_config.json` launches `ash mcp --workspace <DIR>` using the pinned Stage-0 release binary at `/home/dikini/.local/share/ash/stage0/bin/ash` (installed via `cargo xtask install-stage0`). Update `command` and `--workspace` when using the plugin in another workspace.
