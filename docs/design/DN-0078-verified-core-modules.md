# DN-0078: Verified Core Modules

- ID: `DN-0078`
- Status: draft
- Related: [AD-0007](../decisions/AD-0007-typed-core-dialects.md),
  [DN-0025](DN-0025-library-and-package-milestones.md),
  [DN-0059](DN-0059-compositional-contracts-and-evidence.md),
  [DN-0079](DN-0079-compiled-native-modules.md)

> This design note is informative. It explores a verification boundary for
> compiled Core modules. The artifact and its checks are draft design work.

## Question

How can Ash verify a module once, keep its Core for later builds, and let
importers and linkers use its verified facts without repeating proofs about
its body? The same boundary should serve a private cache and distributable
Core modules.

## Context

Today, an importer checks against the dependency's immutable
[export summary](../../spec/name-resolution.md#imports-and-namespaces). The
dependency separately retains its completed executable fragment. Linking
relocates the fragments, combines their registries, and constructs the entry.
The independent [Core validator](../../spec/elaboration.md#validation-boundary)
checks the resulting program and derives value usage and captures from actual
bodies. [AD-0007](../decisions/AD-0007-typed-core-dialects.md) records that
completed module fragments have yet to cross this independent boundary.

[DN-0025](DN-0025-library-and-package-milestones.md#compiled-artifacts-and-linking)
explores persisting those fragments and validating the linked program.
[DN-0059](DN-0059-compositional-contracts-and-evidence.md) identifies the next
question for proof reuse: whether a checked contract can replace producer-body
reconstruction at a consumer boundary.

## Constraints

- An importer must retain existing visibility, opacity, identity, and
  implementation-selection rules. A hidden fact needed for verification
  grants no source-level constructor or naming access.
- Each verified fact names its subject, the judgment established, and the
  imported facts or assumptions on which it depends. Re-exports preserve
  the defining fact and carry their own authorization route.
- A successful verification establishes the judgments it covers under the
  recorded premises. Outstanding requirements and accepted assumptions remain
  visible through composition. Support for explicit user laws is optional
  for the first slice.
- Relocation and any later transformation must preserve the evidence or
  re-establish the affected judgments. The program still has obligations
  introduced by linking, such as coherence at a use site and entry admission.

## Candidate directions

### Verify modules against imported facts

Give the producer an independent Core check that takes declared imported facts
as premises. It checks the fragment and establishes the exports before
publication. A compiler-generated manifest associates the checked facts and
their premises with the artifact and its checking basis. Start from the
existing export summary and extend it where a consumer still needs to
reconstruct a property from a dependency body.

An exported type contributes static judgments such as nominal identity, kind,
value-use permissions, and accessible constructors. An exported interface
contributes its parameter kinds and method schemes. A separately available
implementation supplies evidence for the interface application when its
prerequisites hold. For a callable, the type and checked operational facts
can express an implicit Hoare triple. The caller establishes the precondition
for its call and can use the postcondition on normal return. Promised failure
and control behavior need their own clauses. These judgments are useful
before Ash supports user-written propositions.

An importer verifies its own code using the facts authorized by its imports.
At link time, check that selected providers establish the required facts
about the expected identities, and check composition obligations introduced
by the link. Retain the current whole-program checks for judgments that have
yet to acquire a sound module boundary.

### Persist the artifacts in two settings

**Private module cache.** Reuse the checked fragment and manifest under a
matching compiler, source revision, module map, and dependency inputs.
Rebuild from source if an entry is missing, stale, or invalid. The shipped
`@ash.prelude` is a candidate for exercising the same artifact path.

**Distributable Core modules.** Publish the fragment, manifest, and required
declaration provenance under a documented compatibility window. On first
admission, check supplied evidence or accept a verification record from a
trusted producer. Reuse an accepted record across consumers. A missing or
incompatible artifact without a source fallback is a dependency error.

Keep verification reuse and artifact identity distinct. The producer's
verification record covers the exact fragment. When a new fragment establishes
the same imported judgments for the same identities, a client proof can remain
valid if it used only those judgments. Track separately any executable
dependency used during [syntax expansion](../../spec/syntax-expansion.md#transformer-execution).
A transformer helper can change expansion without changing an exported type
or callable contract.

A cache of completed modules that retains all current linked checks is a
smaller baseline. It can save front-end work and show how much repeated
verification remains. A module-local check is useful when it also removes
reconstruction from the normal linked path for its supported judgments.

## Evidence and experiments

Use one callable capture guarantee as a bounded comparison. Publish it for
one producer and consume it through a direct import and a re-export. Compare
fresh source compilation, a warm private-cache build, and a build loading the
distributed artifact. Instrument producer-body visits to show that the
importer and linker can discharge that obligation from the accepted fact.

- Change the producer body while preserving the fact. Check the producer
  again and reuse the dependent proof.
- Violate the fact in the producer, change a premise, or substitute a fragment
  under stale metadata. Require rejection at the stage that owns the check.
- Compare accepted results and structured diagnostics with a fresh build.
  Measure front-end, linked verification, and artifact admission separately
  on a graph large enough to expose repeated work.

Retain a prototype as design evidence only if the checked fact replaces the
targeted body reconstruction and the negative cases still fail. Otherwise,
record the missing judgment or composition rule and discard the prototype.

## Open questions

- Which current linked checks decompose into module-local checks and link
  obligations, and which require evidence about more than one body?
- What declaration provenance is sufficient for source-free verification
  with the same authority and diagnostic guarantees?
- What is the smallest evidence and compatibility boundary that supports
  distribution and reuse across consuming builds?
- Which changes to imported facts should invalidate a consumer proof, and
  how should that differ from invalidation of expansion or generated code?
