# TASK-0087: Default cache rollout

- ID: `TASK-0087`
- Status: planned, evidence gate pending
- Related: [AD-0019](../decisions/AD-0019-verified-core-modules-and-incremental-cache.md),
  [TASK-0078](TASK-0078-verified-core-modules-and-incremental-cache.md#acceptance-evidence),
  [TASK-0079](TASK-0079-incremental-standalone-native-modules.md#local-evidence)

> This task organizes work. It does not define Ash semantics.

## Dependencies

Check TASK-0078's Core cache and TASK-0079's native cache evidence against
AD-0019's parity and corruption-recovery requirement. Close gaps before
promoting the default.

## Work

After the evidence gate, enable the private cache at `$XDG_CACHE_HOME/ash`
with `~/.cache/ash` as the fallback and add `--no-cache`. Define and test how
disable, explicit directory, `ASH_CACHE_DIR`, and the default path interact.
Exercise unavailable cache locations and ensure the disabled path performs
no cache access. Update the CLI help and tool guide with the resulting behavior.

## Progress

The opt-in cache is shipped. The default rollout and its evidence audit are
pending.

## Verification

- Run the existing fixtures across Core evaluation and standalone with caching
  disabled, cold, and warm. Compare values, exit status, diagnostics, and
  stdout/stderr where applicable. Exercise normal CLI entry points and path
  precedence in isolated directories.
- Exercise malformed Core, native object, binding record, and runtime archive
  entries through the applicable consumers. Verify recovery with source
  available and a diagnostic when safe recovery is unavailable.
- Run both full native parity suites using the
  [warm native verifier](../../tools/verify_warm_native.py) and require zero C
  compilation in the warm phase. Retain the cold and recovery controls.
