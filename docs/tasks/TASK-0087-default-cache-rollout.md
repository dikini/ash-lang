# TASK-0087: Default cache rollout

- ID: `TASK-0087`
- Status: complete on `main`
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

The [Core cache evidence](TASK-0078-verified-core-modules-and-incremental-cache.md#acceptance-evidence)
covers exact cold and warm CLI results and rejection of a cache entry for
different source bytes. The [native cache evidence](TASK-0079-incremental-standalone-native-modules.md#local-evidence)
covers the 90-case differential matrix and corrupt object, binding record,
and runtime archive controls. The
[later ABI verification](TASK-0080-cross-module-native-closures.md#local-verification)
passed 43 native suite cases with zero warm runtime C compilations.

A fresh check on `333f9cb4` matched exit status, stdout, and stderr for all
17 valid and 25 invalid primary corpus fixtures with private caching disabled,
cold, and warm. Replacing the 22 cached Core containers with truncated bytes
and rerunning a valid fixture reproduced its original output and diagnostics.

The CLI candidate shares cache selection between run and build. It honors
`--no-cache`, `--cache-dir`, `ASH_CACHE_DIR`, and the default directories.
Private cache publication failures leave the checked build usable. A focused
run passed 49 tests, including the 42-fixture primary Core comparison with a
fresh default cache per case. A filesystem trace reported zero accesses to the
configured private cache paths for disabled evaluation and standalone build.

Both native parity suites passed on the combined candidate with Clang 21.1.8
on x86-64 GNU. The warm verifier recorded 33 standalone tests, 12 native
tests, 116 warm links, zero warm runtime C compilations, and 75 runtime C
inputs compiled by explicit cold and recovery controls.

The 90-fixture differential matrix passed with explicit `--no-cache`, a fresh
default cache, and the same default cache warm. Core and standalone matched
the expected observations or rejections in all three modes. All 62 successful
standalone builds reused their warm runtime archive without staging runtime C.

See the [main integration record](README.md#retained-delivery-evidence) for
the retained commits and verification, including the calibration fix.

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
