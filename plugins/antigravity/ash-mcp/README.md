# Ash MCP Plugin (Antigravity)

Bundles the `ash-mcp` stdio server and three Ash authoring skills:

- `ash-hole-authoring` — skeleton-first authoring, hole inspection, batched candidate checking, and optional architect-to-filler delegation.
- `ash-spec-testing` — fixture execution, contract and law property testing, counterexample shrinking, and seeded/concrete replay.
- `ash-trust-audit` — assumption inventory, `active_scoped_assumptions`, and strict `assumption_policy: "deny"` hardening.

## Configuration

`mcp_config.json` launches `ash mcp --workspace <DIR>` using the built compiler binary at `/home/dikini/Projects/ash-lang/target/debug/ash`. Update `command` and `--workspace` when using the plugin in another workspace or with a release binary.
