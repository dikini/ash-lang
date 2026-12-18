# TASK-0121: Stage-1 verified Core cache, incremental native modules, and localized diagnostics

- ID: `TASK-0121`
- Status: active
- Related: [AD-0010](../decisions/AD-0010-human-diagnostic-presentation-and-localization.md),
  [AD-0019](../decisions/AD-0019-verified-core-modules-and-incremental-cache.md),
  [AD-0020](../decisions/AD-0020-incremental-standalone-native-modules.md),
  [TASK-0117](TASK-0117-stage-1-self-hosting-bootstrap.md)

> This task organizes work. It does not define Ash semantics.

## Dependencies

Depends on [TASK-0117](TASK-0117-stage-1-self-hosting-bootstrap.md) through
[TASK-0120](TASK-0120-stage-1-test-runner-holes-and-mcp-services.md). Follow
[AD-0010](../decisions/AD-0010-human-diagnostic-presentation-and-localization.md),
[AD-0019](../decisions/AD-0019-verified-core-modules-and-incremental-cache.md),
and [AD-0020](../decisions/AD-0020-incremental-standalone-native-modules.md).

## Work

1. Implement verified Core module serialization, per-module `ExecutionMetadata`,
   private incremental Core caching (`--no-cache` bypass), and explicit
   source-free Core artifact export and independent admission (`AD-0019`).
2. Implement incremental per-module standalone ELF `.o` compilation and warm
   runtime archive reuse (`AD-0020`).
3. Complete localized (`en` and `bg`) diagnostic message catalogues and
   multi-span human/short/JSON diagnostic presentation (`--message-format`,
   `--locale`, `AD-0010`) across all Stage-1 compiler stages.
4. Run full Stage-0 vs Stage-1 parity qualification across the complete
   differential corpora, self-hosted bootstrap (`ash2`/`ash3`), and warm
   incremental native build checks, retiring Stage-0 as the primary compiler
   milestone gate.

## Progress

- Planned as the closing task of the Stage-0 parity chain (`TASK-0118`–`TASK-0121`).

## Verification

- Warm incremental build checks confirm cached Core and runtime archive reuse
  with zero redundant rebuilds.
- Source-free Core export and independent admission pass positive and negative
  tamper/provenance checks.
- Human, short, and JSON diagnostics match Stage-0 across `en` and `bg` locales.
- Full `cargo xtask verify`, self-hosted bootstrap (`ash2`/`ash3`), and all
  differential corpora pass with independent review.

## Discoveries

- None yet.

## Deviations

- None.
