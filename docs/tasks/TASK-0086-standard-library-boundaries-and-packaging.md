# TASK-0086: Explore standard library boundaries and packaging

- ID: `TASK-0086`
- Status: exploration recorded, delivery decision pending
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

### First installation candidate

Ship four existing ordinary Ash modules, `@std.choice`, `@std.search`,
`@std.effects`, and the relative helper `effect_syntax`, as source in a
toolchain installation. The
[search syntax fixture](../../tests/fixtures/std-search/syntax_entry.ash)
imports `Choice`, the search runners and their `IChoice` implementation, and
selects `syntax with` explicitly. `search` imports `choice` relatively and
re-exports `IChoice`. `effects` imports `effect_syntax` relatively. The helper is
required in the installed graph, even though the fixture never imports it
directly. The library definitions remain ordinary source modules.

The compiler continues to provide canonical `@builtin.*` modules. The slice
uses `@builtin.compiler.syntax` and `@builtin.string` for expansion and
`@builtin.integer` through the prelude. The compiler embeds
[`@ash.prelude` source](../../src/prelude.ash). During header discovery, each
ordinary module independently selects its three operator syntax items and
three `Int` implementations unless its own header says `no prelude`. The
selections are private and implicit and explicit routes use the same prelude
identity. The prelude itself opts out. These rules and the compiler-owned
identities come from the [specification](../../spec/name-resolution.md#standard-library-prelude).
The installation can provide the named root `std` while the source retains its
explicit `@std.*` imports and syntax selectors.

### Worked Linux installation

The paths and manifest fields below illustrate a layout for one matching
toolchain release. The first candidate adds the manifest and source files to
that toolchain. The Core and native directories show where later admitted
artifacts would go.

```text
<toolchain>/
  bin/ash
  lib/ash/packages/std/
    manifest
    modules/{choice,search,effects,effect_syntax}.ash
    core/<core-revision>/{choice,search,effects,effect_syntax}.ashm
    native/x86_64-unknown-linux-gnu/<abi-revision>/
      libash_std.a
      libash_std.bindings
```

The installation manifest identifies the toolchain-owned `std` release node,
the supported toolchain and Core revisions, the canonical module map beneath
`modules/`, its `std` root and ownership, and source and artifact paths and
digests.
This slice has no ordinary package dependencies. The release pins the
compiler-owned dependencies, including the prelude and intrinsic modules,
and the module records retain the exact direct edges used by checking.
The compiler's installed-root input should bind `std` to this exact node before
header discovery. A conflicting binding for the same alias needs a root
configuration diagnostic.

The installed `ModuleId` should be `Package(PackageId, logical_module_path)`
under [DN-0025](../design/DN-0025-library-and-package-milestones.md#pack-ash-exact-graph-and-identity).
For this first package, the toolchain release supplies `PackageId`. For
example, `@std.choice` and `search`'s relative `choice` import must reach the
same `Package(std release, choice)` after relocation. The compiler validates
the exact map, unique physical-source correspondence, and all owning roots
before admitting either route. Source revision hashes the actual source
bytes. The compiler records it separately from module identity and derives
artifact keys from that identity, revision and complete compilation inputs.
Current [source loading](../../spec/name-resolution.md#module-paths-and-identity)
and the [private cache identities](../decisions/AD-0019-verified-core-modules-and-incremental-cache.md#shared-verified-module-summary-and-canonical-identities)
use canonical filesystem paths for ordinary modules. Copying today's sources
therefore demonstrates behavior parity while the proposed relocation identity
still needs a compiler and graph interface.

### Consumer paths and admission

1. **Check and expand.** On the source path, discover imports and prelude
   selections, check the source modules in dependency order, and derive the
   Verified Module Summaries. `with` expands through `effects` and its checked
   helper closure under
   [the compile-time syntax host](../../spec/syntax-expansion.md#transformer-execution).
   In the Core installation variant, the compiler first validates the artifact
   against its summary and exact graph, pins the milestone, dialect and
   container revision, and checks dependency summaries, selected syntax and
   provenance. Only then can it expose the exports and syntax or execute the
   transformer. A separately built, source-absent consumer needs the
   independent trust path in [TASK-0085](TASK-0085-independent-source-free-core-admission.md).
   Locally issued Core and its execution metadata serve private cache reuse.
2. **Evaluate.** The current CLI uses the checked source graph to construct and
   evaluate linked Core. In the Core variant it would build the same entry
   from admitted Core fragments. The evaluator and the syntax host need source
   or Core for the bodies they execute. For a build that has only native code
   for one of those bodies, report the missing companion input.
3. **Link standalone.** When source or Core supplies the search bodies, lower
   the complete checked program through the existing standalone backend. An
   archive variant needs an eligible compiled member for each translated
   native module in the selected native closure. The compiler selects members
   from the exact graph, checks the binding records against its admitted
   summaries, and stages the verified member bytes for the existing relocatable
   merge with consumer objects, generated glue and the matching toolchain
   runtime archive. The merge localizes hidden symbols before foreign linkage.
   The executable owns the shared invocation, work accounting and cleanup.
   An imported compiled Ash callable keeps its checked Ash contract.

The candidate places compiler-generated Native Binding Records in a sidecar
index beside the archive. The index binds the archive digest to a unique member
and exact object digest per canonical module identity. Each record also binds
the module's admitted `semantic_hash` and `artifact_hash`, target and
compiler/runtime ABI, exported entries and ABI hash, runtime slices, and
dependency and foreign binding requirements. The semantic summaries come from
source or admitted Core. The manifest locates files. The producer owns Core
and native lowering verification. An installation must establish trust in
that producer and its exact artifact manifest. Digests bind the checked inputs
to the bytes being consumed.

An embedded archive member can also carry the index. The compiler would
have to open it before symbol resolution, exclude it from the object members,
and define a digest scope that avoids hashing a record into itself. A sidecar
can bind the entire archive and keeps the linker input an ordinary archive of
ELF objects. For either layout, reject ambiguous member names or member maps,
check the exact selected object bytes, and audit ELF exports, helper visibility
and undefined symbols under
[AD-0020](../decisions/AD-0020-incremental-standalone-native-modules.md#cached-runtime-archive-link-glue-and-binary-admission).
Link verified staging copies so a file replacement between checking and
linking cannot change the inputs. Private `.o` and `.ashn` files remain
replaceable cache entries. Installation admission requires an explicit
diagnostic for an incompatible selected artifact.

### Profile limits and handoff

The baseline [separate native profile](../decisions/AD-0020-incremental-standalone-native-modules.md#first-scalar-abi-profile-and-uniform-calling-convention)
covers monomorphic callables over `Unit`, `Bool` and machine scalars.
The local implementation also exercises
[closures](TASK-0080-cross-module-native-closures.md) and
[nominal observers](TASK-0081-native-observers-for-module-nominals.md).
`search` still exports polymorphic runners and an `IChoice` implementation
with continuations. A native `search` member needs the evidence and control
profiles in [TASK-0083](TASK-0083-native-polymorphic-evidence-profile.md)
and [TASK-0084](TASK-0084-native-handler-and-continuation-profile.md).
`choice` supplies types and an effect declaration. `effects` and its helper
exercise expansion, which continues to run on source-backed or companion Core.
The first source package is ready for a delivery decision. A usable prebuilt
`libash_std.a` for this slice depends on the later profiles and an archive
admission decision.

The evaluator, syntax host and standalone executable here have no `.so`
requirement. A later concrete consumer that loads Ash code into a running
process would need a separate decision about runtime and invocation ownership,
admitting the loaded bytes and contracts before resolving entries, and whether
position-independent calls and relocations preserve shallow `musttail` and deep
spill across shared-library boundaries.

[TASK-0089](TASK-0089-design-package-and-library-tooling.md) can reuse an
exact compiler input for a locked package node with aliases, a canonical
module map, owning roots, and artifact locations and revisions. The resolver
supplies the node and edges. The compiler checks the mapping, phase-specific
admission, and dependency premises. Apply this boundary to the installed source
slice first. Treat Core and native artifacts as alternate inputs under the
same module identities, with [TASK-0085](TASK-0085-independent-source-free-core-admission.md)
and native admission supplying their respective checks. The matching
toolchain owns selection and shipment of the prelude and builtins and supplies
the installed `std` node. General tooling still needs a relocatable workspace
identity encoding. The installed manifest encoding and discovery mechanism need
a delivery decision.

## Verification

- Run the search syntax fixture with the existing Ash binary and
  `--root std=libraries/std`, then with `--root std=<installed modules path>`
  after copying the four sources into the worked layout. Compare evaluator
  output to the executable from `ash build --backend standalone --cache-dir
  <fresh dir> --output <path> --root std=<installed modules path> <fixture>`.
  The three outputs matched byte for byte. They returned solutions through
  HallExit, TollExit and GardenExit with costs `5`, `20` and `2`, followed by
  three `NoSolution` results. The fixture exercises both forms of `with`.
  [Route scoring](../../tests/fixtures/std-search/routes.ash) uses implicit
  prelude addition and equality. Removing the installed `effect_syntax.ash`
  under a fresh load failed at the relative import in `effects.ash` with
  `module.not-found`. Attempting to configure `--root ash=<path>` failed with
  `invocation.reserved-root`.
- The cached standalone build emitted one `ash-module.o` for the whole
  program. A `Bool` entry importing `@std.search` also used whole-program
  lowering. In a separate scalar canary, two eligible module objects packed
  unchanged with `llvm-ar-21 rcs` linked in place of the loose provider objects.
  The existing Clang 21 relocatable merge and hidden-symbol localization
  produced the same `false : Bool` as Core and the loose-object executable.
  This establishes archive transport for the profile. The Ash CLI currently
  discovers sources through `--root`. Its `--native-static` flag supplies
  foreign link inputs and does not admit a packaged Ash module.
- With the scalar canary's private object cache warm, changing one binding
  record's ABI byte from 2 to 1 caused one code generation and two cache hits.
  Replacing the record with another module's valid record had the same result.
  Both builds restored the original record and returned `false : Bool`.
  This is evidence for rejection and rebuild in the private cache.
- A delivery check must reject a member or summary for
  `Package(other release, choice)` when the edge selects
  `Package(std release, choice)`, even if the names and source bytes agree.
  It must also reject the correct module with a different pinned Core revision,
  dependency summary, native ABI revision or member digest before using the
  affected export, transformer or object. Package-level rejection and
  relocation are design checks until the exact graph and public admission
  paths exist.
