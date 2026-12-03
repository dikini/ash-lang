# TASK-0089: Design tooling for packages and third-party libraries

- ID: `TASK-0089`
- Status: planned, design
- Related: [DN-0025](../design/DN-0025-library-and-package-milestones.md#pack-ash-exact-graph-and-identity),
  [TASK-0086](TASK-0086-standard-library-boundaries-and-packaging.md),
  [TASK-0085](TASK-0085-independent-source-free-core-admission.md)

> This task organizes work. It does not define Ash semantics.

## Dependencies

Design the package tool and compiler handoff using the current source module
graph and the exact-graph direction in DN-0025. Start alongside TASK-0086.
Use the standard-library evidence to validate assumptions about module identity,
artifact discovery, packaging, and admission before proposing a delivery slice.

## Work

Describe a crate-like workflow for a local multi-module library and a consumer
with a third-party dependency. Trace manifest input through dependency
selection, a locked graph, installation or acquisition, and delivery of exact
module roots to the compiler. Specify what the package tool owns and which
identities and graph facts the compiler checks. Cover a source package and
show where prebuilt `.a` artifacts, metadata, and companion Core would enter
the same workflow if supported.

Use the standard-library handoff to identify reusable compiler interfaces.
Work through version and source identity, relocation, and graph diagnostics
using the examples. Leave registry protocol, release tooling, shared-library
delivery, and public binary compatibility open until a consumer justifies
those decisions.

## Progress

The exact-graph design direction exists. The tooling workflow and its first
delivery slice are open.

## Verification

Record example manifests and a locked graph for both workflows. Show that
relocating a local library preserves identity, aliases to the same locked
node agree, and an incompatible requirement fails at the owning boundary.
Show where the compiler would admit source, companion Core, and native
metadata. Record the first tooling increment for a design decision and its
remaining dependencies.
