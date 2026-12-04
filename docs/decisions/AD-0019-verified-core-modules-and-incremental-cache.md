# AD-0019: Verified Core modules and incremental cache

- ID: `AD-0019`
- Status: accepted
- Related: [DN-0078](../design/DN-0078-verified-core-modules.md),
  [AD-0007](AD-0007-typed-core-dialects.md),
  [AD-0010](AD-0010-human-diagnostic-presentation-and-localization.md),
  [AD-0013](AD-0013-generated-native-bridges-and-program-builds.md),
  [AD-0020](AD-0020-incremental-standalone-native-modules.md),
  [TASK-0078](../tasks/TASK-0078-verified-core-modules-and-incremental-cache.md)

## Decision

Establish a module-local Core verification boundary, one shared **Verified
Module Summary**, and a same-toolchain private incremental cache for
Ash modules. This decision changes compiler architecture and caching; it adds
no source language syntax or runtime semantics.

### Shared Verified Module Summary and canonical identities

Extend the compiler's export summary into one **Verified Module Summary**
reused by both Core modules and standalone native modules
([AD-0020](AD-0020-incremental-standalone-native-modules.md)). It publishes:

- canonical module and declaration identities, including hidden identities
  required to interpret public schemes and facts;
- exported nominal and newtype identities, kinds, value-use permissions, and
  constructor access;
- exported interfaces (parameter kinds, determination edges, method schemes) and
  authorized public implementation facts with their routes and prerequisites;
- callable schemes, latent effect rows, qualified capture permissions,
  retained lexical support, and Scope `state` contracts;
- per-definition runtime-safety / `@builtin.compiler.syntax` host-reachability
  facts;
- verified direct-intrinsic forwarder aliases (such as `@ash.prelude`'s `Int`
  wrappers forwarding to `@builtin.integer` or checked `I32` intrinsics);
- imported premises, external assumptions, and the checking basis; and
- a separate non-semantic declaration provenance table.

Source-elaboration `CaptureValueSummary` remains outside the first increment's
Verified Module Summary.

Before [DN-0025](../design/DN-0025-library-and-package-milestones.md) introduces
`PackageId`, encode canonical module identity in the private cache as:

- `Builtin(logical_path)` for `@builtin.*`,
- `Prelude` for `@ash.prelude`, and
- `CanonicalPath(canonical_fs_path)` for filesystem modules.

Graph loading retains existing owning-root containment and deduplication rules
([spec/name-resolution.md](../../spec/name-resolution.md#module-paths-and-identity))
before cache admission. Packaged/distributable modules will later use
`Package(PackageId, logical_path)`.

### Verification split, fast-path linking, and whole-program optimization

Decompose Core validation into two boundaries:

1. **Producer-side module verification:** validate each module's Core fragment
   independently against its own `SourceFile` (authenticating usage modifiers,
   scope envelopes, effect coordinates, foreign declarations, and owner
   anchors) and its direct imported Verified Module Summaries, admitting
   external verified definitions whose contracts come from summaries rather
   than in-arena `RecursiveBind` bodies.
2. **Summary-only link validation:** verify `ImplId` authorization-route
   continuity across facades, combined implementation coherence,
   `MethodId`/`ImplMethodId` adapter correspondence, diamond identity
   agreement, runtime-reachable compiler-host exclusion, and entry
   `NativeInterpret` discharge without traversing unchanged dependency bodies.

Compute per-module `ExecutionMetadata` (`by_node` captures, `activations`,
`tuple_parameters`, `call_branches`, `scope_nominals`, and function-body
`lexical_slots` using module-local node offsets and published direct-intrinsic
forwarder aliases) and store it as a rebuildable cache payload **outside** the
Verified Module Summary:

- **Fast-path linking** relocates precomputed Core fragments and
  `ExecutionMetadata` without re-walking unchanged module bodies.
- **Whole-program optimization** loads the Core IR fragments, discards the
  per-module `ExecutionMetadata` cache payload, transforms Core, re-validates
  the result per [AD-0007](AD-0007-typed-core-dialects.md), and derives fresh
  `ExecutionMetadata`.

### Provenance, diagnostics, and tamper resistance

Drop dependency `SourceFile`s from cached summaries and artifacts:

- **Tamper resistance:** producer verification checks source correspondence
  once; the container binds the Verified Module Summary, Core fragment, and
  verification record by SHA-256 content hashes. Source-free re-validation
  checks internal Core consistency against the summary.
- **Compact provenance:** store one `SourceId`-independent coordinate per
  exported or referenced declaration: `(canonical ModuleId, logical path,
  line:col start/end, byte range)`.
- **Diagnostics:** `--format json` and `--format short` stay byte-identical
  with or without dependency source files. `--format human` renders `related`
  labels whose source is absent as `path:line:col` plus localized message
  without a source-line gutter excerpt; in the private cache, the reporter may
  lazily read the dependency `.ash` file on disk only on error.

### Container format, invalidation keys, budgets, and cache layout

Store each cached module in one sectioned flat-table binary file extending
`src/build/image.rs` (`unsafe_code = "forbid"`, iterative decoding,
pre-allocation `TypeWorkBudget` charges). A fixed header carries magic,
compiler and format version, `semantic_hash`, `artifact_hash`, and a section
directory `(tag, offset, len, sha256)` for independently readable sections:
`Summary`, `Syntax`, `Provenance`, `CoreIR`, and `ExecMeta`.

Separate invalidation into three fingerprints:

1. `semantic_hash` — hashes semantic facts in `Summary` (including
   runtime-safety flags and direct-intrinsic forwarder aliases), **excluding**
   `Provenance`, private bodies, `ExecMeta`, and native code;
2. `syntax_hash` — per exported syntax item, hashing matcher, template tokens
   and resolved hygiene targets, and (for procedural transformers) the Core IR
   content hash of the transformer's transitive helper closure; and
3. `artifact_hash` — hashes `CoreIR` and `ExecMeta`.

Size incremental and artifact work budgets uniformly across cold and warm
builds using one linear coefficient per phase with a small floor:

- per-module checking and producer Core validation:
  `max(FLOOR, k_phase * (S_M + B_imports))`,
- section decoding: `k_decode * B_section` (charged before allocation),
- fast-path linking: `max(FLOOR, k_link * B_summaries)`.

Calibrate concrete integer coefficients from prototype measurements across the
corpus using [AD-0013](AD-0013-generated-native-bridges-and-program-builds.md#native-preparation-and-startup-gas)'s
25% reserve rule.

The initial rollout required an explicit cache directory. Default selection
requires the parity and corruption-recovery evidence recorded in
[TASK-0087](../tasks/TASK-0087-default-cache-rollout.md). `ash` and `ash build`
use `$XDG_CACHE_HOME/ash` when `XDG_CACHE_HOME` is absolute and
`$HOME/.cache/ash` as the fallback when `HOME` is absolute. A nonempty
`ASH_CACHE_DIR` overrides the default and `--cache-dir <DIR>` overrides both.
`--no-cache` bypasses private cache reads and writes. Publish each file by
content-addressed name using a unique same-directory temp file and atomic
`rename()`.

Source-absent reuse in this milestone starts with an artifact issued by this
compiler after local producer verification against source. The compiler retains
authority for the exact encoded bytes. A file copy must match that authority
before graph discovery decodes its Summary. A private cache hit cannot issue
this authority. The private cache directory remains in the caller's
local trust domain and its inputs must match the current source graph.
Check recorded dependency contracts and selected syntax inputs before exposing
the artifact's exports or running its transformers. A change to the selected
procedural syntax artifact closure requires fresh producer verification. Local
syntax artifacts may retain the producer source in-process for quotation and
diagnostic coordinates. Human diagnostics use coordinate-only labels for
these producers.

For later source-free Core distribution, pin compatibility to `(Ash milestone,
Core dialect and container format revision)` and verify Core against the
Verified Module Summary once on first admission with a locally cached receipt
keyed by `(artifact_hash, compiler_revision)`, retaining uncheckable external
premises explicitly.

### Producer reuse for selected hole expressions

When Ash admits source holes, as described in [DN-0074][source-holes], the
selected expression is a producer build input. Retain the exact selected
expression, its source hole identity and the checking context that established
its admission. Bind that record to the verified producer result. A recorded
selection can be replayed as a lowering input without asking the generator to
make the choice again. A producer built from the replay follows ordinary
candidate checking and independent Core validation.

A source build can reuse a producer result only when its hole selections and
checking contexts match, along with the existing module inputs. Changing a
selection invalidates reuse of the former producer result for that build.
Checking context includes the applicable source and dependency premises and
the compiler's checking basis. A mismatch requires fresh checking before
publication. Keep the selection record on the producer side. Importers use
the existing `semantic_hash` contract and link the selected producer artifact.

Apply the source build's synthesis setting before reuse. An unresolved source
hole in a synthesis-disabled build reaches its lowering diagnostic even when
an enabled build retained a checked fill. Explicit source-free artifact
admission follows the existing artifact boundary.

## Context

Whole-program Core validation and `ExecutionMetadata` derivation currently
re-traverse every dependency module on every build and re-parse dependency
`SourceFile`s for declaration correspondence. [DN-0078](../design/DN-0078-verified-core-modules.md)
establishes that all current `ffi-ash` semantic checks already decompose into
module-local validation and summary-only link obligations, leaving only
`integer_calls` wrapper peeking and root-walked `lexical_slots` crossing bodies.

## Consequences

- Editing a private function body or shifting comments/whitespace in a
  dependency no longer re-checks or re-verifies dependent modules.
- Shipped `@ash.prelude` can reuse the same verified Core container path.
- [AD-0020](AD-0020-incremental-standalone-native-modules.md) reuses the exact
  same `Verified Module Summary`, external verified definition boundary,
  flat-table binary codec, and `--cache-dir` layout.
- Whole-program optimization remains available because Core IR stays in the
  container.
- Opt-in signing/attestation, package-level `PackageId`, and `DN-0059` capture
  contracts remain separate later work.

## Verification

Require:

- full corpus equivalence between fresh whole-program builds and warm
  incremental fast-path builds;
- instrumentation proving zero producer-body visits during importer checking
  and fast-path linking;
- body-only and comment-only edits reusing dependent proofs without body
  visits, and procedural-transformer helper edits invalidating only syntax
  consumers;
- rejection at the owning boundary for forged summaries, broken authorization
  routes, runtime-reachable `@builtin.compiler.syntax` calls, false
  direct-intrinsic forwarder claims, and stale/corrupt cache entries;
- source-absent consumer admission tests verifying byte-identical `json`/`short`
  diagnostics, graceful `human` related labels, and calibrated resident-input
  work budgets; and
- clean `cargo xtask verify` across the workspace.

For source holes, compare cold compilation, replay without a generator call,
and warm reuse of the same selection. With source and imports held fixed,
choose a different expression and verify that the build uses the new producer
result. Exercise a changed checking context and synthesis-disabled source
compilation against a populated cache.

[source-holes]: ../design/DN-0074-algebraic-indices-laws-and-program-calculation.md#hole-synthesis-during-core-lowering
