# TASK-0089: Design tooling for packages and third-party libraries

- ID: `TASK-0089`
- Status: design recorded, delivery decision pending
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

### Proposed identity and source workflow

Current Ash takes an entry file and configured named roots. It canonicalizes
filesystem sources and admits each once per compilation. A relative descendant
must stay within every root that owns the importing module. The private cache
identifies an ordinary module by its canonical filesystem path. A wrapper that
only passes more `--root` flags can exercise source behavior, but it cannot
carry a portable package identity or an exact dependency edge into the
compiler. See the [module path rules](../../spec/name-resolution.md#module-paths-and-identity)
and [AD-0019](../decisions/AD-0019-verified-core-modules-and-incremental-cache.md#shared-verified-module-summary-and-canonical-identities).

Assign each workspace a generated UUID stored in its committed manifest. A
workspace package's locked identity is the tagged pair `(workspace UUID,
package name)`, with unique package names inside that workspace. A checkout
move preserves the UUID and names. Editing files or bumping a workspace
version preserves identity. An independent fork that needs a distinct
identity generates a new UUID. If one graph offers the same pair from two
different canonical workspace directories, the tool reports the conflict
instead of choosing a directory. Immutable third-party instances use the
tagged tuple `(source origin, exact revision, package name, exact version)`.
Source bytes determine `SourceRevision`. The artifact key binds that revision
to the module identity and complete compilation inputs.

The package tool reads manifests, selects dependencies, and writes a graph
of exact nodes and edges. A locked build verifies manifest constraints and
materializes the recorded nodes. Selection changes require an explicit lock
update. A workspace node locates editable sources by a workspace-relative
member path. An immutable node locates a verified snapshot by origin,
revision, and digest. The tool hands the compiler those nodes with local
source locations after materialization. A manifest records requirements and
locators. The lock records each exact selection and alias, along with version,
source identity, and required Ash milestone. Installation paths belong to
materialization and can change between builds.

### Local library and consumer

The TOML is illustrative. The `modules` table maps logical paths to files
relative to `module_root`. `board` and its `tally` member share a workspace
identity. The consumer assigns two dependency root aliases to the same
package.

`board/Ash.toml`

```toml
[workspace]
id = "c404408e-d738-4519-b7cd-1b32fb69ce7f"
members = ["tally"]

[package]
name = "board"
version = "0.1.0"
milestone = "lib-ash"
module_root = "app"
entry = "main"

[modules]
main = "main.ash"

[dependencies]
tally = { workspace = "tally" }
audit = { workspace = "tally" }
```

`board/tally/Ash.toml`

```toml
[package]
name = "tally"
version = "0.1.0"
milestone = "lib-ash"
module_root = "src"

[modules]
count = "count.ash"
arithmetic = "arithmetic.ash"
```

The lock below uses `W` for the workspace UUID in the manifest and `T` for
the exact selected toolchain release. Node labels abbreviate the identities.
The toolchain supplies the `std` node from its installation manifest, which
pins the module map and file digests. Both examples use the source slice
from [TASK-0086](TASK-0086-standard-library-boundaries-and-packaging.md#profile-limits-and-handoff).

```text
root = board
toolchain = T
toolchain-root std -> std
board = workspace(W, board), 0.1.0, lib-ash, member .
tally = workspace(W, tally), 0.1.0, lib-ash, member tally
std   = toolchain(T, std), milestone and manifest digest pinned by T
board --tally--> tally
board --audit--> tally
```

`app/main.ash` can pass a nominal value across the two named routes.

```ash
import @tally.count as Tally
import @audit.count as Audit

main : Unit -> Int
main () = Audit.read (Tally.make (19, 23))
```

The library's `count.ash` exports `Count`, `make`, and `read`. It imports
`arithmetic` relatively and uses its sum in `make`. Both routes to `count`
resolve to `ModuleId(workspace(W, tally), count)` and the relative import
resolves to `ModuleId(workspace(W, tally), arithmetic)`. Moving the checkout
changes the materialized `app` and `tally/src` locations. The workspace ID,
package names, logical paths, and admitted bytes still agree.

### Third-party library and consumer

`report/Ash.toml` illustrates an immutable version-control dependency. The
consumer can import `@rates.limits as Limits` and call `Limits.enabled ()`,
a monomorphic `Unit -> Bool` entry suitable for considering the scalar native
profile.

```toml
[workspace]
id = "649d5a5a-60e7-4e16-a4fb-b3d13228bd2a"

[package]
name = "report"
version = "0.2.0"
milestone = "lib-ash"
module_root = "app"
entry = "main"

[modules]
main = "main.ash"

[dependencies.rates]
package = "rates"
git = "https://example.invalid/rates.git"
version = ">=1.2.0, <2.0.0"
```

`Ash.toml` in the fictional `rates` repository

```toml
[package]
name = "rates"
version = "1.2.3"
milestone = "lib-ash"
module_root = "src"

[modules]
limits = "limits.ash"
```

Here `R` is the UUID from `report/Ash.toml`, `O` is the exact origin in its
dependency declaration, `C` is the selected full commit ID, and `D` is the
locked source snapshot digest. The lock contains the full values for `T`,
`C`, and `D`. Selection checks the version declared by that snapshot, and
acquisition verifies the origin, commit, and bytes before use.

```text
root = report
toolchain = T
toolchain-root std -> std
report = workspace(R, report), 0.2.0, lib-ash, member .
rates  = git(O, C, rates, 1.2.3), lib-ash, snapshot digest D
std    = toolchain(T, std), milestone and manifest digest pinned by T
report --rates--> rates
```

Changing the requirement to `>=2.0.0` makes this lock unusable. A locked
build reports a manifest-versus-lock failure. If an explicit update finds
only `1.2.3`, selection reports an unsatisfied requirement. Both diagnostics
belong to the package tool and identify the requiring node, alias, requirement,
and available or locked version. If fetching `C` fails or its snapshot differs
from `D`, the package tool reports acquisition or integrity failure before
invoking the compiler. If a second edge selects a different exact release,
the graph carries a distinct node even when the two releases have the same
module names and bytes.

### Compiler handoff and artifact admission

The package tool supplies the entry module, exact nodes and direct package
dependency edges, root bindings per importing package, each node's canonical
module map and owning roots, and the locations and pins for its materialized
inputs. Each dependency alias refers to an edge and its target root. The
matching toolchain supplies the ordinary `std` binding and installed node,
with `@ash.prelude` and `@builtin.*` retaining their compiler-owned identities.
The compiler applies the current private prelude selections per module header,
including `no prelude`. See the
[prelude rules](../../spec/name-resolution.md#standard-library-prelude).

The compiler checks node and edge references, unambiguous aliases, and the
bijection between admitted physical sources and logical module identities.
Relative imports stay in the importing package and within every owning root.
Named imports follow the exact direct edge or toolchain binding. The compiler
rejects an undeclared logical path or a physical file claimed under two
identities. It checks the source import graph, including implicit prelude
edges, and derives source revisions and cache keys. The module-map and
owning-root fingerprints use logical graph locations, while the loader checks
containment against the materialized directories. Package cycles, incompatible
milestone requirements, and conflicting manifest aliases, including a clash
with the installed `std` binding, belong to the tool. A missing imported source
file, an escape discovered while canonicalizing, or a malformed graph delivered
directly to compiler admission belongs to the compiler. Diagnostics name the
causal edge or import and the expected and observed identity when available.

The module map supplies the same identities for all three input paths:

- **Source.** Admit mapped bytes, discover imports and selected syntax, and
  check the source graph in dependency order. This path produces the Verified
  Module Summary and Core for expansion and evaluation. Standalone compilation
  lowers from the checked input through the current backend.
- **Companion `.ashm`.** An installation may later supply Core for the same
  module. The compiler checks the exact identity, owning roots and map,
  milestone, dialect and container revision, and dependency and selected-syntax
  premises. It validates Core against the summary before exposing exports or
  executing transformers or evaluated bodies. Independent source-free use
  needs [TASK-0085](TASK-0085-independent-source-free-core-admission.md).
- **Static archive `.a` and bindings.** A later standalone build can obtain
  eligible objects from an admitted archive such as `librates.a`. A
  compiler-issued binding sidecar identifies the archive digest and unique
  member and object digest per module. The compiler checks semantic and
  artifact hashes, the exact dependency graph, target and ABI, and object
  symbols before staging the verified bytes for the link with consumer objects,
  glue and the matching runtime. The installation needs an admission policy
  for trusting the native producer and its manifest. Source or companion Core
  supplies checked contracts and bodies needed by evaluation or expansion.
  An incompatible selected artifact or missing required companion is a
  compiler or linker diagnostic. This path needs an archive admission decision
  building on [AD-0020](../decisions/AD-0020-incremental-standalone-native-modules.md#cached-runtime-archive-link-glue-and-binary-admission)
  and [TASK-0086](TASK-0086-standard-library-boundaries-and-packaging.md#consumer-paths-and-admission).

### First delivery candidate

Deliver one source workflow from a workspace manifest and lock, through its
local dependency and the installed `std` root, to an exact-graph build run by
the compiler. Exercise the local library through both aliases before and after
relocation. Compare the result with the equivalent current source-root build
and check exact identities at the compiler boundary. Include the installed
standard-library syntax fixture to exercise a relative helper and implicit
prelude behavior through the same input. A lock rejection and a malformed
compiler graph establish the two failure boundaries.

The delivery decision needs to settle the manifest and lock encodings, the
installed manifest and its discovery, the portable identity encoding, and
the compiler input before implementation. Package-scoped root lookup changes
the current invocation-wide root bindings. A source-visible lookup change
requires a change proposal in addition to the non-language decisions. The
third-party example can follow with pinned immutable acquisition once the
source workflow works. That increment still needs version selection and
source snapshot digest rules. Registry protocol, release tooling, shared
libraries, and public binary compatibility remain open.

## Verification

With the existing Ash CLI and explicit `--root` bindings, the local example
returned `42 : Int` before and after a directory move. Replacing
`arithmetic.ash` with a symlink outside its root produced `module.path-escape`.
The third-party example returned `true : Bool` from a prepared source root.
The standard-library syntax fixture produced identical output from the
repository root and the copied installation root. These runs exercised
current source imports. The package checks below compare the example
manifests and locks and exercise the proposed identity model.

- In the workspace lock, both aliases target `tally`. Relocation preserves
  `W`, `tally`, `count`, and `arithmetic`. An edit changes the revision of the
  edited module while preserving its identity. The compiler rejects a graph
  that maps `arithmetic.ash` both to `arithmetic` and to a second logical path.
- In the third-party lock, `1.2.3` satisfies the written range. It fails
  `>=2.0.0` at the package-tool boundary. A different snapshot digest fails
  acquisition even when the manifest version agrees. A mapped source
  escaping its owning root fails compiler admission even when the lock agrees.
- A wrong package identity, module-map or dependency fingerprint, or pinned
  revision must fail before `.ashm` exports or transformers become available.
  A wrong archive member digest or target ABI must fail before native link.
  These are delivery checks for the later admission paths.
