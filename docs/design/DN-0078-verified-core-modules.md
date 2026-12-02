# DN-0078: Verified Core Modules

- ID: `DN-0078`
- Status: accepted
- Related: [AD-0007](../decisions/AD-0007-typed-core-dialects.md),
  [AD-0013](../decisions/AD-0013-generated-native-bridges-and-program-builds.md),
  [AD-0019](../decisions/AD-0019-verified-core-modules-and-incremental-cache.md),
  [DN-0025](DN-0025-library-and-package-milestones.md),
  [DN-0059](DN-0059-compositional-contracts-and-evidence.md),
  [DN-0079](DN-0079-compiled-native-modules.md),
  [TASK-0078](../tasks/TASK-0078-verified-core-modules-and-incremental-cache.md)

> This note records an accepted design for verified Core modules and
> incremental caching, governed by
> [AD-0019](../decisions/AD-0019-verified-core-modules-and-incremental-cache.md)
> and tracked by
> [TASK-0078](../tasks/TASK-0078-verified-core-modules-and-incremental-cache.md).
> **Implementation status:** not yet implemented.
> Accepted scope covers the shared Verified Module Summary, sectioned
> flat-table binary container, module-local producer verification with
> summary-only fast-path linking, rebuildable per-module `ExecutionMetadata`,
> compact declaration provenance with content-hash integrity, resident-input
> work-budget sizing, three-fingerprint invalidation (`semantic_hash`,
> `syntax_hash`, `artifact_hash`), opt-in private caching, and the
> verify-on-first-admission model for later source-free Core distribution.
> Calibrated budget coefficients remain empirical prototype outputs; opt-in
> signing/attestation (`DN-0025`) and Core capture contracts (`DN-0059`) remain
> deferred. Current language and compiler architecture stay in
> [spec/](../../spec/README.md), [AD-0007](../decisions/AD-0007-typed-core-dialects.md),
> and [AD-0013](../decisions/AD-0013-generated-native-bridges-and-program-builds.md).

## Question

How can Ash verify a module once, keep its Core for later builds, and let
importers and linkers use its verified facts without repeating proofs about
its body? The same semantic summary contract should serve a same-toolchain
incremental cache first, compiled native modules
([DN-0079](DN-0079-compiled-native-modules.md)), and later source-free
distributable Core modules.

## Context

Today, an importer checks against the dependency's immutable
[export summary](../../spec/name-resolution.md#imports-and-namespaces). The
dependency separately retains its completed executable fragment. Linking
relocates the fragments, combines their registries, and constructs the entry.
The independent [Core validator](../../spec/elaboration.md#validation-boundary)
checks the resulting whole program, re-authenticates declaration facts (usage
modifiers, scope envelopes, effect coordinates, and foreign callables) against
the admitted `SourceFile` set, and derives physical capture layouts and
`ExecutionMetadata` from actual bodies.
[AD-0007](../decisions/AD-0007-typed-core-dialects.md) records that completed
module fragments have yet to cross this independent boundary.

Current module and source identities are assigned per compilation graph
([spec/name-resolution.md](../../spec/name-resolution.md#module-paths-and-identity)),
and compiler phase work budgets derive from the loaded source UTF-8 byte count
of the complete graph
([AD-0013](../decisions/AD-0013-generated-native-bridges-and-program-builds.md#native-preparation-and-startup-gas)).
[DN-0025](DN-0025-library-and-package-milestones.md#compiled-artifacts-and-linking)
explores canonical module identities, persisting fragments, and validating the
linked program.
[DN-0059](DN-0059-compositional-contracts-and-evidence.md) identifies the next
question for proof reuse: whether a checked contract can replace producer-body
reconstruction at a consumer boundary.

## Constraints

- An importer must retain existing visibility, opacity, identity, and
  implementation-selection rules. A hidden fact needed for verification
  grants no source-level constructor or naming access.
- Verified facts and Core fragments must use canonical module and declaration
  identities rather than graph-order ordinals. Before
  [DN-0025](DN-0025-library-and-package-milestones.md#pack-ash-exact-graph-and-identity)
  introduces `PackageId`, the private incremental cache encodes canonical
  module identity as `Builtin(logical_path)` for `@builtin.*`, `Prelude` for
  `@ash.prelude`, and `CanonicalPath(canonical_fs_path)` for filesystem modules
  (matching [spec/name-resolution.md](../../spec/name-resolution.md#module-paths-and-identity)
  deduplication across relative routes, symlinks, and overlapping `--root`s,
  with owning-root checks still enforced at load time), upgrading to
  `Package(PackageId, logical_path)` for packaged/distributable modules.
- Each verified fact names its subject, the judgment established, and the
  imported facts or assumptions on which it depends. Re-exports preserve
  the defining fact and carry their own authorization route.
- A successful verification establishes the judgments it covers under the
  recorded premises. Outstanding requirements and accepted assumptions remain
  visible through composition. Explicit user laws remain optional for the
  first increment.
- Runtime and compile-time syntax reachability must remain enforceable without
  re-traversing dependency bodies: linking must still reject runtime-reachable
  `@builtin.compiler.syntax` host operations when a module defines both
  runtime code and a macro transformer
  ([spec/elaboration.md](../../spec/elaboration.md#module-linking-and-entry-generation)).
- Relocation and any later transformation must preserve the evidence or
  re-establish the affected judgments. Linking still checks composition
  obligations such as coherence at a use site and entry admission.
- Resource accounting must remain bounded across module-local checking,
  untrusted artifact decoding, and linked admission without requiring
  dependency source text to size consumer budgets.

## Candidate directions

### Define one shared Verified Module Summary

Extend the existing export summary into one compiler-generated **Verified
Module Summary** that serves both Core modules (`DN-0078`) and compiled native
modules ([DN-0079](DN-0079-compiled-native-modules.md)). Keep semantic facts in
this single contract so Core and native artifacts do not drift apart.

Start from the concrete judgments current Ash already establishes:

- canonical module and declaration identities, including hidden identities
  needed to interpret public schemes and facts;
- exported types and newtypes with nominal identity, kind, value-use
  permissions, and constructor access;
- exported interfaces with parameter kinds, determination edges, and method
  schemes, plus authorized public implementation facts with their routes and
  prerequisites;
- callable schemes, latent effect rows, qualified capture permissions,
  retained lexical support, and Scope `state` contracts;
- per-definition runtime-safety / compiler-host reachability facts;
- verified direct-intrinsic forwarder aliases (such as `@ash.prelude`'s `Int`
  arithmetic wrappers forwarding to `@builtin.integer` or checked `I32`
  intrinsics), so direct integer lowering works without inspecting dependency
  bodies;
- imported premises, external assumptions, and the checking basis; and
- a separate non-semantic declaration provenance table (see below).

Leave source-elaboration `CaptureValueSummary` out of the first increment's
Core summary until
[DN-0059](DN-0059-compositional-contracts-and-evidence.md) defines compositional
capture contracts. Propositional clauses, explicit user laws, and richer
control/cleanup contracts from
[DN-0059](DN-0059-compositional-contracts-and-evidence.md#propositions-laws-and-their-justification)
can layer onto this summary later once Ash can express and check them.

### Split verification, fast-path linking, and whole-program optimization

Every semantic soundness check in current `ffi-ash` Core validation decomposes
into two boundaries with no multi-body semantic pass required:

1. **Module-local producer verification (with producer `SourceFile`):**
   declaration-to-source authentication (usage modifiers, scope envelopes,
   effect coordinates, foreign declarations, and per-module owner anchors),
   node types, kinds, pattern coverage, newtype conversions, local nominal
   scopes, normal-path value usage, qualified capture/support checks, and
   verification of any published direct-intrinsic forwarder aliases.
2. **Summary-only link obligations (no dependency body inspection):** `ImplId`
   authorization-route continuity across facades, combined implementation
   coherence, `MethodId`/`ImplMethodId` adapter correspondence, diamond
   identity agreement, runtime-reachable compiler-host exclusion, and entry
   `NativeInterpret` discharge.

Give the producer an independent Core check that takes declared imported
summaries as premises, authenticates declarations against its own `SourceFile`,
checks its Core fragment, and emits the Verified Module Summary before
publication. Allow Core validation to accept external verified definitions
whose contracts come from admitted summaries rather than in-arena
`RecursiveBind` bodies; this same external-definition boundary lets
[DN-0079](DN-0079-compiled-native-modules.md) feed compiled native callables
into Core checking.

Store derived per-module `ExecutionMetadata` (`by_node` captures, `activations`,
`tuple_parameters`, `call_branches`, `scope_nominals`, and function-body
`lexical_slots` using module-local node offsets) as a rebuildable cache payload
alongside the verified Core IR, **outside** the Verified Module Summary.
Keeping Core IR and precomputed per-module execution metadata together serves
two distinct downstream paths without duplicating work:

- **Fast-path linking:** checks summary-only link obligations and relocates the
  precomputed Core fragments and `ExecutionMetadata` tables without re-walking
  unchanged module bodies.
- **Whole-program optimization:** loads the Core IR fragments, discards the
  per-module `ExecutionMetadata` cache payload, runs cross-module transforms
  (inlining, dead-code elimination, specialization), re-validates the
  transformed Core under [AD-0007](../decisions/AD-0007-typed-core-dialects.md),
  and derives fresh `ExecutionMetadata` on the optimized program.

Keeping `ExecutionMetadata` outside the Verified Module Summary also ensures
that evaluator-internal changes (such as match resumption or lexical slot
limits) invalidate only the derived cache payload, not semantic summaries or
dependent proofs.

### Separate provenance from tamper resistance

Keep tamper resistance and diagnostic rendering distinct so dependency
`SourceFile`s are not carried in summaries or artifacts:

- **Tamper resistance:** producer verification authenticates declarations
  against the producer's `SourceFile` once. Bind the Verified Module Summary,
  Core fragment, and verification record together under a content hash
  (checked under the matching compiler revision in the private cache, and
  optionally attested by a trusted producer in the later distributable
  increment). A consumer re-validating an untrusted Core fragment without
  source checks internal Core consistency against the summary rather than
  re-parsing unseen `.ash` text.
- **Compact declaration provenance:** store one `SourceId`-independent
  coordinate per exported or referenced declaration in a non-semantic table on
  the summary: `(canonical ModuleId, logical path, line:col start/end, byte
  range)`.
- **Diagnostics with and without source:** `--format json` and `--format short`
  remain byte-identical whether dependency source files are present or absent.
  In `--format human`, a `related` label pointing at a dependency without a
  loaded `SourceFile` renders its `path:line:col` and localized label message
  without a source-line gutter excerpt instead of failing with a missing-source
  error. In the private incremental cache, the reporter may lazily load a
  dependency's `.ash` file on disk only when formatting an error so full
  excerpts remain available at zero happy-path cost.

### Size work budgets from resident inputs

Work budgets prevent runaway loops and report relative checking effort; they
must not require loading transitive dependency sources or let an untrusted
artifact self-report inflated credit. Use one uniform resident-input rule
with a single linear coefficient per phase across both cold and warm builds:

- **Per-module checking and producer Core validation:**
  `max(FLOOR, k_phase * (S_M + B_imports))` — combine the module's own
  resident source UTF-8 bytes `S_M` and the resident bytes of its direct
  imported Verified Module Summaries `B_imports`, with a paid census and
  checked arithmetic.
- **Section decoding:** `k_decode * B_section` over actual resident encoded
  section bytes, following
  [AD-0013's startup rule](../decisions/AD-0013-generated-native-bridges-and-program-builds.md#native-preparation-and-startup-gas)
  (charge declared table sizes before allocation, with no refills).
- **Fast-path linking:** `max(FLOOR, k_link * B_summaries)` over the admitted
  summaries in the linked graph.
- **Whole-program optimization and re-validation:** size from resident linked
  Core bytes (or Core node count plus summary bytes).

During the initial bounded prototype, measure actual per-module, decode, and
link costs under explicit finite diagnostic ceilings across the existing
corpus, then calibrate each integer coefficient using `AD-0013`'s existing
25% reserve rule.

### Use one sectioned flat-table binary container

Store each cached module in one sectioned flat-table binary file extending the
safe (`unsafe_code = "forbid"`), iterative, pre-allocation budget-charged
flat-table codec already used for private Core images (`src/build/image.rs`).
Keep a fixed header (magic, compiler and format version, `semantic_hash`,
`artifact_hash`, and a section directory of `(tag, offset, len, sha256)`)
followed by independently readable sections:

- `Summary` — the Verified Module Summary (read by importers during checking);
- `Syntax` — exported syntax matchers, templates, and transformer closure
  hashes (read only by importers that select syntax);
- `Provenance` — compact `line:col` and byte-range coordinates (skipped on the
  happy path; read only when formatting a diagnostic);
- `CoreIR` — the verified Core fragment (read by fast-path linking, whole-program
  optimization, and transformer execution); and
- `ExecMeta` — derived per-module `ExecutionMetadata` (read by fast-path
  linking; skipped by whole-program optimization).

Publishing one file via atomic temp-to-final rename avoids cross-file skew,
needs zero new crate dependencies, and lets importers inspect only the header
and `Summary` slice. Human inspection can use a dump helper over the container.

### Separate invalidation keys across three fingerprints

Give each verified module three independent fingerprints so unrelated edits do
not cascade:

1. **`semantic_hash` (governs dependent checking and Core verification):**
   hashes all semantic facts in the Verified Module Summary, including
   per-definition runtime-safety flags and verified direct-intrinsic forwarder
   aliases. **Excludes** `line:col`/byte provenance coordinates, private bodies,
   derived `ExecutionMetadata`, and native code. Comment or formatting edits
   that only shift coordinates never invalidate dependent proofs.
2. **`syntax_hash` (per exported syntax item; governs dependent expansion):**
   hashes the matcher, template tokens and resolved hygiene targets, and—for
   procedural transformers—the Core IR content hash of the transformer's
   transitive helper closure
   ([spec/syntax-expansion.md](../../spec/syntax-expansion.md#transformer-execution)).
   Only consumers that select that syntax item include its `syntax_hash` in
   their expansion and checking key.
3. **`artifact_hash` (governs linking and whole-program optimization):** hashes
   the module's Core IR fragment and derived `ExecutionMetadata` (paired with
   `abi_hash` and archive hash in [DN-0079](DN-0079-compiled-native-modules.md)).
   A private body edit that preserves `semantic_hash` (and any imported
   `syntax_hash`) changes only `artifact_hash`: dependents skip parsing,
   checking, and Core verification, and fast-path linking swaps in the new
   fragment.

Finer-grained per-declaration invalidation remains a possible later refinement
if multi-module build measurements show coarse `semantic_hash` invalidation is
a bottleneck.

### Sequence incremental caching before source-free distribution

**First increment: private incremental cache (same toolchain).** Reuse the
checked Core fragment, derived `ExecutionMetadata`, and Verified Module Summary
under a matching compiler revision, canonical module identity, source revision,
module map, and dependency `semantic_hash` / selected `syntax_hash` inputs.
Rebuild from source if an entry is missing, stale, or corrupt. Shipped
`@ash.prelude` is an immediate candidate for exercising the same artifact path.
Keep caching opt-in via `--cache-dir <DIR>` (or `ASH_CACHE_DIR`) during the
initial rollout so default builds remain side-effect-free; once promoted,
default to the user cache directory (`XDG_CACHE_HOME/ash`, fallback
`~/.cache/ash`) with `--cache-dir` override and `--no-cache` opt-out so
`@ash.prelude`, `@builtin.*`, and shared native runtimes are shared across
projects without dirtying source trees. Publish cache entries via
content-addressed names with lock-free same-directory temp file + atomic
`rename()` so concurrent builds never observe partial files or stale locks.

**Later increment: source-free distributable Core modules.** Once the
same-toolchain incremental boundary is verified, publish the sectioned
container under a compatibility window pinned to `(Ash milestone, Core dialect
and container format revision)`
([DN-0025](DN-0025-library-and-package-milestones.md#compiled-artifacts-and-linking)),
rejecting incompatible versions with a structured dependency error rather than
maintaining cross-milestone translators.

By default, a consumer admitting a distributed Core artifact from outside its
own local cache runs module-local Core consistency validation against the
artifact's Verified Module Summary **once on first admission** and caches a
local admission receipt keyed by `(artifact_hash, compiler_revision)` so later
builds never repeat the check. Premises that source-free Core validation cannot
re-establish (such as `foreign library` behavior or original `.ash`-to-summary
correspondence) remain recorded as explicit external assumptions
([DN-0059](DN-0059-compositional-contracts-and-evidence.md#signed-artifacts-and-foreign-assumptions)).
Signed producer attestations that allow skipping first-admission validation for
a trusted signer remain an optional later policy owned by package/signing
tooling, not a prerequisite for source-free Core distribution. A missing or
incompatible artifact without a source fallback is a dependency error.

A cache of completed modules that retains all current linked checks is a
smaller baseline control. It can save front-end work and show how much
repeated verification remains. Module-local verification justifies its
complexity only when it removes body reconstruction from the normal linked
path.

## Evidence and experiments

Run the first bounded comparison on the same-toolchain private incremental
cache before attempting source-free distribution. Exercise the fast-path link
over a producer exporting an ordinary callable and a direct-intrinsic forwarder
(such as `@ash.prelude`'s `Int` operations), consumed through a direct import
and a re-export.

Compare fresh source compilation, a warm cache retaining linked checks
(baseline), and a warm cache using module-local verification plus precomputed
per-module `ExecutionMetadata`. Instrument producer-body visits to confirm that
importer checking and fast-path linking never traverse unchanged producer
bodies.

- Change the producer body while preserving `semantic_hash` (and separately
  change only comments/whitespace to shift `line:col` coordinates). Confirm
  that dependent proofs and Core fragments are reused without re-visiting the
  producer body, and that fast-path linking produces the updated behavior.
- Edit a private helper called by an exported procedural syntax transformer and
  confirm that `syntax_hash` invalidates macro consumers while leaving
  non-macro consumers untouched.
- Violate a contract in the producer, change a premise, introduce a
  runtime-reachable compiler-host call, or substitute a fragment under stale
  metadata. Require rejection at the boundary that owns the check.
- Run consumer admission with dependency `SourceFile`s absent; verify bounded
  resident-input work accounting, byte-identical JSON/short diagnostics, and
  graceful source-free `human` related labels. Measure front-end, producer
  verification, artifact decode, and fast-path link costs separately on a graph
  large enough to expose repeated work.

Once the incremental cache passes these checks, run a follow-up experiment for
source-free distributed admission. Retain a prototype as design evidence only
if the Verified Module Summary and precomputed `ExecutionMetadata` remove
dependency body visits from fast-path linking and all negative cases still
fail. Otherwise, record the missing judgment or composition rule and discard
the prototype.

## Open questions

- What calibrated integer coefficients for `(S_M + B_imports)`, `B_section`,
  and `B_summaries` emerge from the first prototype measurements across the
  corpus under the 25%-reserve rule?
- When package distribution arrives under
  [DN-0025](DN-0025-library-and-package-milestones.md), what opt-in signing and
  key-trust workflow should govern optional fast-skip attestations?
