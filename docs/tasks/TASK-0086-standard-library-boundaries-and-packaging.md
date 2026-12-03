# TASK-0086: Explore standard library boundaries and packaging

- ID: `TASK-0086`
- Status: planned, exploration
- Related: [DN-0025](../design/DN-0025-library-and-package-milestones.md#pack-ash-exact-graph-and-identity),
  [DN-0068](../design/DN-0068-standard-library-prelude.md#private-selections-at-header-discovery),
  [DN-0079](../design/DN-0079-compiled-native-modules.md#decide-what-the-consumer-receives),
  [AD-0020](../decisions/AD-0020-incremental-standalone-native-modules.md#follow-on-abi-boundaries-and-explicit-exclusions),
  [TASK-0085](TASK-0085-independent-source-free-core-admission.md),
  [TASK-0089](TASK-0089-design-package-and-library-tooling.md)

> This task organizes work. It does not define Ash semantics.

## Dependencies

Start from the shipped `@ash.prelude`, compiler-provided builtins, and the
[ordinary `@std` modules](../../libraries/README.md#standard-continuation-libraries)
currently made available through an explicit root. Use the existing module,
Core, and native object boundaries. TASK-0085 supplies admission evidence if
the example distributes Core without source. Package tooling design can
proceed in parallel under TASK-0089.

## Work

Define the candidate boundary of a first standard-library slice. Account for
the compiler-provided builtins, the prelude's automatic selections, and the
ordinary modules a program imports explicitly. Use a small collection of
standard-library modules to trace the path from source to a consumer that
imports the library, evaluates Core, or links a standalone executable. Start
with the current native profile and record any library capability that would
require a later profile.

Work out what the toolchain needs to ship for that slice:

- A manifest identifies the library, its module roots, dependencies, and the
  artifacts the compiler can find in a toolchain installation.
- Compiler-generated metadata gives the checker the module summaries and the
  native linker the binding records. Explore putting native metadata in an
  archive member or alongside the library and show how it binds to the binary.
- Companion Core or source supplies evaluation and compile-time transformer
  execution as needed. Private Core and object caches serve build reuse.
  Explain which files a consumer needs and how it admits them.

Explore a Linux `.a` first. Record any standard-library consumer that needs
`.so` and the runtime ownership, load-time admission, and position-independent
tail-call questions that would require a separate decision. Hand off the module
identity, artifact discovery, metadata, and admission contracts that general
library tooling can build on to TASK-0089. Keep toolchain-specific prelude
selection and shipping decisions explicit in that handoff.

## Progress

The shipped prelude and ordinary source libraries provide the starting point.
The first standard-library slice and its shipping format are open.

## Verification

Record one worked layout and trace the same imported library through the
current source path and the proposed toolchain-installed path. Account for
prelude selection, Core evaluation, native linking, and rejection of an
incorrect module identity or artifact revision. Identify the minimum slice
ready for a delivery decision and the prerequisites it provides to general
library tooling. Record any remaining design gaps.
