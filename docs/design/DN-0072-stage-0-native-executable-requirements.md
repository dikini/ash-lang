# DN-0072: Stage-0 native executable requirements

- ID: `DN-0072`
- Status: exploring
- Related: [DN-0071](DN-0071-block-lowering-experiment.md),
  [DN-0070](DN-0070-interface-backed-effects-and-handlers.md),
  [AD-0001](../decisions/AD-0001-implementation-environment.md),
  [AD-0013][hosted-build]

## Stage-0 deliverable

Stage-0 is the current Rust implementation of the Ash compiler. The
milestone ends when it can compile an Ash program into an executable
whose final link contains no Rust code and whose execution requires no
Rust runtime. Rust and Cargo are build-time tools for stage-0 itself.
LLVM generates the program's machine code, and the platform toolchain
links the executable and its declared native dependencies.

```text
Ash source → validated Core → Ash-owned post-Core IR → LLVM IR
           → native object → platform link → executable
```

The executable enters compiled code directly. Its inputs are the code,
the data that code actually uses, and explicit native services. The
first qualification can use the existing Linux x86-64 GNU target.
Each additional target supplies its own ABI and linker conventions.

The current [hosted build][hosted-build] links a Rust host and reconstructs
checked Core at startup. The [optimization and ThinLTO experiments][lto]
show that optimizing through the link still leaves the search workers
calling the generic runtime dispatcher for structural matches. This
motivates an Ash-owned lowering that makes the operations explicit.

## Post-Core lowering requirements

- Consume checked binding locations, pattern layouts, and evidence
  selections during lowering. Use local values or capture offsets for
  lexical reads. Lower structural matches to tag tests, field reads,
  and explicit control-flow edges. Compiled steps refer directly to
  their operands and destinations.
- Erase quantifiers, type arguments, substitutions, and verification
  metadata once their consumers have been lowered. Use a shared value
  representation and calling convention for parametric code. Interface
  evidence becomes ordinary callable operands or known callees.
  Specialization can expose a concrete call where it pays for its code
  size. Preserve any term computation introduced during elaboration.
  [Interface evidence semantics][evidence]
- Lower the current interface-backed effects through their selected
  ordinary calls. Pass each required handler, payload, and continuation
  as an explicit argument. Preserve strict evaluation order and the
  behavior of resume, decline, and forwarding. [Effect elaboration][effects]
- Emit residual checks as executable operations with explicit failure
  paths. A bounds check can be a comparison and branch. Its diagnostic
  can carry a compact source-site identifier. Use static proofs to
  eliminate checks where the language permits it.
- Preserve managed construction, reservation and refusal behavior,
  and ownership and lifetime obligations. Keep the existing allocation
  policy for the experiment. Any remaining runtime helper takes explicit
  operands and has a non-Rust implementation or a declared native
  provider. [Managed construction rules][managed]

## Native bindings and deployment

An FFI module supplies the checked declaration for each native binding.
Lowering resolves a request to that declaration and emits the target ABI
call with explicit arguments and results. A static binding can be an
object reference for the linker. The loader can resolve a declared shared
import or admit a library explicitly and resolve its required entries once.
An explicitly loaded binding then travels as a typed callable reference.

Use `NativeInterpret` during lowering to resolve the lexical native
binding. Once binding selection and lifetime obligations are expressed as
explicit operands and operations, the generated code can erase that
lookup frame. Buffer keep-alive, resource ownership, and release order
remain execution requirements. [Native boundary semantics][native]

The execution environment supplies native implementations of the declared
ABI and behavioral contract. ABI-compatible library builds can differ
across deployments, including distribution patches and backports.
Ash verifies its side of each call. An in-process native call trusts the
provider to honor the declared contract. [Existing FFI contract][ffi]

Standalone Ash programs can use the OS authority granted to their
process through native bindings. Libraries and companions can use those
bindings to create processes, connect communication channels, and apply
OS isolation. Applications choose that policy through the interfaces
they use. Ordinary in-process calls take the direct native path.

## Qualification

Start with [Boolean map/fold](../../benchmarks/pure/boolean_map_fold.ash)
through the real stage-0 build path. This exercises ordinary higher-order
calls and structural traversal. On the same backend path, use a checked
interface-backed handler and a scoped native call to qualify those
boundaries as they enter the admitted profile.

1. Compare the executable against Core for results and observable
   operation order. Exercise relevant refusal paths and compare native
   resource acquisition and release where the fixture uses them.
2. Run the executable in a clean deployment environment with only its
   declared native dependencies. Audit its entry and embedded data to
   confirm the direct compiled startup. Inspect the emitted LLVM IR and
   object code for explicit binding, match, and call operations.
3. Audit the final link map, the provenance of object and archive inputs,
   and the required shared dependencies. Reject Rust startup code,
   statically linked Rust runtime code, and Rust runtime dependencies.
   The map and provenance checks cover code that a shared-library listing
   or a symbol search of a stripped executable can miss.
4. Measure the resulting program against the hosted LLVM build and Core.
   Record runtime calls, allocations, and elapsed time so the experiment
   shows which costs this lowering removes.

Stage-0 qualifies on the admitted program profile once it can produce and
verify executables with that link boundary.

[hosted-build]: ../decisions/AD-0013-generated-native-bridges-and-program-builds.md
[lto]:
  DN-0071-block-lowering-experiment.md#clang-optimization-and-cross-language-thinlto
[evidence]: ../../spec/dynamic-semantics.md#generated-interface-evidence
[effects]:
  ../../spec/elaboration.md#interface-backed-requests-and-fixed-callables
[managed]: ../../spec/dynamic-semantics.md#managed-construction
[native]: ../../spec/dynamic-semantics.md#native-symbol-execution
[ffi]: ../tools/ash.md#supported-foreign-execution
