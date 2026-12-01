# DN-0079: Compiled Native Modules

- ID: `DN-0079`
- Status: draft
- Related: [AD-0013](../decisions/AD-0013-generated-native-bridges-and-program-builds.md),
  [AD-0018](../decisions/AD-0018-standalone-llvm-builds.md),
  [DN-0045](DN-0045-native-compilation-and-interactive-execution.md),
  [DN-0059](DN-0059-compositional-contracts-and-evidence.md),
  [DN-0078](DN-0078-verified-core-modules.md)

> This design note is informative. It explores precompiled native modules for
> Ash callers. The ABI, metadata, and verification boundary remain draft.

## Question

What should a compiled native module supply so an Ash caller can check against
its verified contracts and link its machine code without recompiling the
producer or repeating the producer's proofs?

## Context

[AD-0018](../decisions/AD-0018-standalone-llvm-builds.md) establishes standalone
LLVM executable builds on x86-64 GNU. The backend lowers independently
validated Core through typed SSA to native code. Its invocation owner handles
failures and managed teardown. That gives the design representations and
failure paths to investigate, while a separately compiled Ash calling
convention still needs a decision.

[AD-0013](../decisions/AD-0013-generated-native-bridges-and-program-builds.md)
covers the other direction of native linkage. Ash programs can call declared
foreign symbols through typed bridges under the relevant binding assumptions.
The same native linker can resolve a symbol from an Ash-produced archive.
The proof that the selected code honors an Ash contract has to come from the
producer's verification and the compilation and linkage boundary.

## Constraints

- Preserve the verified module judgments described in
  [DN-0078](DN-0078-verified-core-modules.md). Treat the current checked
  export summary as the starting point for the semantic metadata.
- Tie established facts to their subjects, imported premises, and checking
  basis. Bind the native entries to the binary the linker will actually use.
  Keep assumptions about dependencies, runtime, and native providers visible.
- Define argument and result representation, runtime participation, and
  normal and failure transfer for every supported callable. Extend the ABI
  only when the corresponding lifetime, control, and evidence obligations
  can be stated at the boundary.

## Candidate directions

### Start with a versioned Ash calling convention

Try a statically linked archive for one target and one compiler/runtime ABI
revision. Begin with monomorphic functions taking and returning machine
scalars. Specify how the callable gets any invocation context it needs, where
failure transfers, and which parts of the runtime the caller and callee share.
Scalar signatures leave open whether the body allocates, fails, or crosses
another native boundary, so the first profile must say what it admits there.

Compare direct calls using the current backend's representation with generated
entry wrappers that keep internal layouts private. Direct calls can avoid
adaptation. Wrappers can narrow the exposed ABI and let producer internals
evolve within a compatible contract. Managed values, closure environments,
polymorphic evidence, and caller-provided handlers or continuations each add
requirements that should be investigated as separate extensions.

### Publish a checked summary and native binding record

The checked summary supplies the applicable static judgments and call
contracts. It retains defining identities, types and kinds, constructor access,
interface and implementation evidence, effects, capture, usage and scope
conditions, and the hidden identities needed to interpret those facts. The
first supported export profile determines which of those facts must cross
the boundary.

The native binding record associates those exports with symbols and their ABI,
target, runtime revision, object identity, and dependency requirements. An
initial candidate is to trust a matching Ash producer toolchain and accept a
record that attests to its verification and compilation of the exact artifact.
A stronger route would validate lowering for each artifact and retain the
checked result. The guarantee in either case depends on the admitted runtime
and linked providers. The linker must confirm the actual definition of a called
symbol where resolution can otherwise select a different provider. See
[DN-0059's evidence discussion](DN-0059-compositional-contracts-and-evidence.md#signed-artifacts-and-foreign-assumptions).

### Decide what the consumer receives

- **Producer source** is the input to checking and compilation. It is
  optional for consumers who can admit the artifact, and useful for audit,
  debugging, or rebuilding.
- **Compiler-generated metadata** supplies the checked facts and native
  bindings. A sidecar is a simple first experiment. An embedded record is an
  alternative if distribution benefits from a single file. Either encoding
  must bind the metadata to the native implementation.
- **A package manifest** can locate artifacts and dependencies. A generated
  readable header can document the checked surface. The compiler-generated
  facts carry the authority for Ash checking.

A package that exports compile-time syntax needs a payload for the compile-time
host when expansion executes a transformer. A companion Core artifact or
source can supply it. The first native boundary can keep transformer exports
outside the supported profile. See [transformer execution](../../spec/syntax-expansion.md#transformer-execution).

## Evidence and experiments

Build one provider and two Ash callers independently. Try linking both against
one static archive and check that each consumer uses the same accepted facts.
Compare results and failure transfer with a whole-program Core build using
the same source. Measure source checking, native lowering, and linking to
identify what the split actually saves.

- Replace the producer implementation with one that preserves its contract.
  Recheck and rebuild the producer, reuse the callers' proofs, and check the
  new link.
- Use mismatched metadata, an incompatible ABI revision, a different object
  with the same symbol name, and a dependency that fails a stated premise.
  Check which admission or link step rejects each case.
- Exercise normal return and a supported failure from inside the producer to
  check that both use the same invocation owner and preserve the contract.

Retain a prototype as design evidence only if the caller can check from the
published facts and the linked execution preserves the tested obligations.
Otherwise, record which calling convention, metadata, or lowering guarantee
was insufficient and discard the prototype.

## Open questions

- Which entry representation and failure convention create the smallest
  independently testable Ash ABI?
- Can the linked Core checker consume a verified native callable through the
  same contract boundary as an imported Core callable?
- Which native lowering guarantees should be established by the toolchain,
  and which should be checked when a binary is admitted?
- What would justify shared-library replacement or a cross-version ABI
  after the static, matching-toolchain boundary is understood?
