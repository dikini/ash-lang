# TASK-0120: Stage-1 `test` runner, property testing, checked holes, and MCP services

- ID: `TASK-0120`
- Status: active
- Related: [AD-0021](../decisions/AD-0021-revision-bound-compiler-services.md),
  [AD-0022](../decisions/AD-0022-on-demand-property-testing.md),
  [AD-0023](../decisions/AD-0023-stage-0-baseline-and-cli-services.md),
  [TASK-0115](TASK-0115-stage-1-propositions-laws-contracts-and-trust-audit.md)

> This task organizes work. It does not define Ash semantics.

## Dependencies

Depends on [TASK-0114](TASK-0114-stage-1-manifests-check-and-foreign-foundations.md),
[TASK-0115](TASK-0115-stage-1-propositions-laws-contracts-and-trust-audit.md),
and [TASK-0119](TASK-0119-stage-1-algebraic-indices-and-machine-numerics.md)
(for residual index equations in checked holes). Follow
[named source holes](../../spec/static-semantics.md#named-source-holes),
[AD-0021](../decisions/AD-0021-revision-bound-compiler-services.md), and
[AD-0022](../decisions/AD-0022-on-demand-property-testing.md).

## Work

1. Implement `ash1 test` supporting `[test].entries` from `Ash.toml`,
   `--deny-assumed`, and `--spec-input` property testing (seeded generation,
   shrinking, typed counterexample retention, and seeded/concrete replay per
   `AD-0022`).
2. Implement checked named source holes (`?hole`) in `stage1/src/types/`,
   capturing expected types, local environments, effect rows, and residual
   constraints/index equations, plus revision-bound candidate checking and
   replay.
3. Implement `ash1 mcp` (stdio MCP server exposing `check_skeleton`,
   `inspect_hole`, `check_candidates`, and `run_spec_test` per `AD-0021`) and
   `ash1 doctor` toolchain health reporting (`AD-0023`).

## Progress

- Planned as part of the post-bootstrap Stage-0 parity chain (`TASK-0118`–`TASK-0121`).

## Verification

- `ash1 test --manifest stage1/Ash.toml --deny-assumed` runs and passes all
  registered Stage-1 test entries.
- Property-test manifests, seeded/concrete replay, checked hole inspection,
  candidate trials, and `ash1 mcp` JSON-RPC outputs match Stage-0 contracts.
- Existing Stage-1 differential corpora and bootstrap check remain green.

## Discoveries

- None yet.

## Deviations

- None.
