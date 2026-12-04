# TASK-0085: Independent source-free Core admission

- ID: `TASK-0085`
- Status: complete on `main`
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
The implementation adds a matching-toolchain export and admission path through
`ash export-core` and `ash admit-core`. The producer issues a container
only after checking the source graph. The consumer resolves the recorded
routes against its own admitted graph, checks dependency and syntax
premises, and validates the module against its summary before exposing
term exports. The private cache supplies neither producer authority nor
receipts for this path.

The initial profile covers runtime modules with monomorphic callable
contracts over primitive and structural types. Imported, source-backed
syntax can contribute fingerprints. Artifact-owned syntax, quote hosts
that need producer source, and Core that requires interface adapters
remain outside this profile. A prelude operator call that uses method
evidence still requires source-backed admission. The consumer authenticates
supported dependency facts against the selected providers and checks the artifact's
Core, binder inventories, execution metadata, and diagnostic coordinate
index. Source correspondence and the original source text behind stored
coordinates remain explicit producer premises. The consumer uses
conservative unknown captures where the source-elaboration capture graph
cannot be independently verified.

A matching consumer-local receipt covers the complete artifact bytes
and compiler fingerprint. Every load rechecks the graph and selected
syntax premises, including the dependency source bounds referenced by
the artifact. See the [tool contract](../tools/ash.md#explicit-core-artifacts).

## Verification

- Export in one process and admit in a fresh consumer with isolated caches,
  no source, and no issuance state. Match evaluation and source-absent
  diagnostic provenance against the source-backed run. Reuse a valid receipt
  on a subsequent load and recheck graph-dependent premises.
- Reject corrupted bytes, a forged summary, incompatible revisions, changed
  dependency or syntax inputs, and a receipt for different bytes or compiler.
  Check bounded decoding and diagnostic behavior before exports become usable.

The combined candidate passed all 29 module-container tests.

```sh
CARGO_BUILD_JOBS=1 cargo test --locked --lib core::module_container::tests
```

The cases include changed semantic contracts and source bounds, a same-length
syntax edit behind two aliases, a rehashed false definition summary, a
self-checksummed empty provenance index, a missing binder inventory, and
different dependency discovery orders. The tests also exercise rejecting a
private cache container as input and replacing invalid receipts after
successful Core revalidation.

The process-level acceptance check passed all 18 tests in `module_cli`. The
default-prelude fixture verifies producer export, evaluation and receipt reuse
after source removal, byte-equivalent JSON and short diagnostics, and a
coordinate-only related label in human output. Independent review confirmed
the fixes to binder relocation, provenance, dependency ordering, and syntax
fingerprint checks. The term-only export projection transfers the accepted
fields to a new summary and uses the existing iterative cleanup for the
discarded dependency type data. See the
[main integration record](README.md#retained-delivery-evidence) for the
retained commit and combined verification.
