# TASK-0085: Independent source-free Core admission

- ID: `TASK-0085`
- Status: planned
- Related: [AD-0019](../decisions/AD-0019-verified-core-modules-and-incremental-cache.md),
  [DN-0078](../design/DN-0078-verified-core-modules.md),
  [TASK-0078](TASK-0078-verified-core-modules-and-incremental-cache.md),
  [TASK-0086](TASK-0086-standard-library-boundaries-and-packaging.md),
  [TASK-0089](TASK-0089-design-package-and-library-tooling.md)

> This task organizes work. It does not define Ash semantics.

## Dependencies

Reuse the verified Core container, module-local validator, and graph admission
from TASK-0078. Begin with an explicit input on a matching toolchain.
TASK-0086 explores standard-library packaging. TASK-0089 designs package
discovery and resolution independently of first admission.

## Work

Exercise a producer that verifies and exports a Core artifact and an independent
consumer that has neither producer source nor local issuance authority. Pin
admission to the Ash milestone, Core dialect, and container revision. Verify
Core against its Verified Module Summary before exposing exports or running
transformers. Check the dependency graph and selected syntax inputs and keep
uncheckable external premises explicit. Record successful validation in the
consumer's trust domain by artifact hash and compiler revision. Keep a private
incremental cache hit ineligible to issue a receipt.

## Progress

TASK-0078 delivered source-absent reuse for locally issued artifacts.
Independent admission is pending.

## Verification

- Export in one process and admit in a fresh consumer with isolated caches,
  no source, and no issuance state. Match evaluation and source-absent
  diagnostic provenance against the source-backed run. Reuse a valid receipt
  on a subsequent load and recheck graph-dependent premises.
- Reject corrupted bytes, a forged summary, incompatible revisions, changed
  dependency or syntax inputs, and a receipt for different bytes or compiler.
  Check bounded decoding and diagnostic behavior before exports become usable.
