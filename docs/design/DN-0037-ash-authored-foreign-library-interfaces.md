# DN-0037: Ash-Authored Foreign-Library Interfaces

- ID: `DN-0037`
- Status: accepted
- Related: [AD-0013](../decisions/AD-0013-generated-native-bridges-and-program-builds.md), [DN-0036](DN-0036-foreign-library-and-memory-provider-experiments.md), [DN-0042](DN-0042-native-interaction-and-efficient-data.md), [DN-0054](DN-0054-base-lexical-region-memory-contracts.md), [DN-0057](DN-0057-checked-ffi-module-boundaries.md)

## Accepted and implemented

Ash-authored foreign declarations, pointer/void calls and generated evaluator
hosts are accepted and implemented on `main`. The
[specification](../../spec/static-semantics.md#source-foreign-declarations)
defines the language contract. AD-0013 governs evaluator hosts and
[AD-0018](../decisions/AD-0018-standalone-llvm-builds.md) governs standalone
LLVM. [DN-0066](DN-0066-c-machine-numerics.md) records the later scalar slice.

| Capability | Status |
| --- | --- |
| Passive foreign libraries with source signatures, C names and exact symbol effects | Implemented |
| Opaque Address, null tests and pointer equality | Implemented |
| Synchronous readonly Bytes arguments | Implemented |
| Unit domain, flat arguments, Address, pointer pair or void | Implemented |
| By-value machine scalars | Implemented on x86-64 GNU |
| Ash handlers, checks and explicit completion | Implemented |
| Whole-program Rust bridges, private checked Core and evaluator hosts; static/shared linkage on x86_64-unknown-linux-gnu | Implemented |
| Full SQLite and [wider ABI mappings][foreign-slots] | Not implemented |
| Protected launch, isolated foreign execution and checked-host policy | Not implemented; earlier programme superseded |
| Compiler-managed foreign owner/provider, status, window, codec and manifest/adapter execution routes | Retired |

Scalar slots require unscoped symbols and an empty phase contract. Out-pointers,
callbacks, variadics and general structs by value remain unsupported.

[foreign-slots]: ../../spec/static-semantics.md#source-foreign-declarations

## Agreed ffi-ash milestone

The signed annotated `ffi-ash` tag freezes the checkpoint described by the
[closure report](ffi-ash/closure.md). Its generic cells, lexical regions,
legacy retained-control operations and fixed two-worker network are historical.
The [feature inventory](../project/implemented-features.md) records the current
boundary and execution support. The name adds no compiler mode.

The earlier copying SQLite, native-buffer and Arena libraries used the retired
foreign policy API. Their original delivery is historical. The table above
records the current foreign boundary.

The [original milestone](https://github.com/dikini/ash-lang/milestone/1),
[CP-0022 transition](https://github.com/dikini/ash-lang/blob/adddeffe5d135bd03bf5fc30051965e5da70ed24/docs/proposals/CP-0022-ash-authored-foreign-interfaces.md)
and [original closure task](https://github.com/dikini/ash-lang/blob/7471200efb1bd90782fcad81be54b992fbd92982/docs/tasks/TASK-0041-ffi-ash-milestone-closure.md)
retain that earlier scope and acceptance history. This current scope supersedes
their description of the delivered language; it does not rewrite their records.

## Question

How can Ash modules declare native calls and supply binding policy without
per-library compiler dispatch?

## Objective

Authors declare the supported C signatures and link names in passive Ash
modules. Ordinary Ash functions, effects and handlers express null checks,
protocol and explicit release. Builds link explicit native inputs through
generated evaluator bridges or standalone lowering.

## Context

The original provider experiments supplied SQLite, scalar Arena and lifecycle
observations. Their Rust manifests and native owners were replaced by the
smaller passive foreign boundary. Earlier lexical-region providers used an
ordinary fixed allocate/release pair. That provider path is retired. A foreign
Address alone supplies no owner or allocation permission.

The [current binding fixtures](../../libraries/README.md) exercise pointer
arguments, Bytes backing, void results, checks and explicit release. The SQLite
canary calls version/source-id getters and compares returned pointers. It does not
read foreign text or implement database operations.

## Constraints

### ABI scope

The target is `x86_64-unknown-linux-gnu`. The [specified slots][foreign-slots]
cover Address-like pointers, a fixed pointer-pair reply, and actual C void for
`Unit` results. A whole `Unit` domain supplies no arguments. Flat tuples pass
admitted arguments in source order. Readonly `Bytes` arguments and canonical
machine scalar arguments or results require an unscoped symbol with an empty
phase contract. Nested tuples, Unit tuple components and mathematical `Int`
slots remain unsupported.

### Author and compiler responsibilities

The compiler checks source signatures and exact defining identities and
independently validates Core. It generates bridges and authenticates their
association with original symbols. Native signature and behavior remain binding
assumptions. Source handlers retain nearest-handler precedence.

### Memory and execution boundary

Bytes backing remains live through its synchronous call. There is no hidden
length, terminator or encoding conversion. Native code must not mutate or free
that backing. A module that permits a native pointer to outlive the call must
retain the original Bytes for every later use. Address carries no ownership or
inferred lifetime and provides no memory read/write or freeing operation.

## Evidence and experiments

[Slim FFI tests](../../tests/ffi_slim.rs),
[source admission](../../tests/foreign_source_admission.rs),
[native program builds](../../tests/program_build_native.rs) and
[native region storage](../../tests/region_native_storage.rs) cover the
implemented boundary. The [library guide](../../libraries/README.md) identifies
the ordinary binding fixtures and direct SQLite getter canary.

Historical [provider experiments](provider-experiments/README.md) and
[checked-host studies](DN-0057-checked-ffi-module-boundaries.md) retain their
original results. Their retired APIs are not current execution paths.

## Not implemented

Full SQLite bindings, foreign text readback, richer ABI mappings, general
borrowing, protected or isolated foreign execution, interactive native execution,
separate compiled Ash libraries and a stable Ash/Core ABI are not implemented.
