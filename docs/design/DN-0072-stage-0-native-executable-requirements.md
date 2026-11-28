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

## Post-Core IR contract

Use one Ash-owned, typed SSA IR with block parameters. A module contains
function bodies, data layout declarations, and imported bindings. A
function declares its lowered signature and contains blocks of operations
ending in a branch, tail call, return, or failure. Branches pass
values to the destination's block parameters. This follows the
[typed-block contract in DN-0071][blocks].

The types describe executable representations. Use machine scalars,
an erased representation for generic values, and typed references to
data, code, and captures. Product and variant layouts name fields and
discriminants. A variant test can refine a reference on the selected
edge so later operations can read that variant's fields directly.
The backend resolves sizes, offsets, and alignment for the target.

### Lowering obligations

- Consume checked binding locations, pattern layouts, and evidence
  selections during lowering. Use local values or capture offsets for
  lexical reads. Lower structural matches to tag tests, field reads,
  and explicit control-flow edges. Compiled steps refer directly to
  their operands and destinations.
- Call a known function by its declaration and a closure through its
  typed code reference with explicit captures and operands. Foreign
  calls use an imported binding and its declared ABI. The lowered
  signature governs argument and result transport. Passing the fields
  of a source tuple directly requires a proof that the call preserves
  the tuple's evaluation, storage, and failure obligations.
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
  behavior of resume, decline, and forwarding. Preserve the order and
  positions of fixed handler slots. Treat a continuation as an ordinary
  callable until a proof allows a local edge. [Effect elaboration][effects]
- Emit residual checks as executable operations with explicit failure
  paths. A bounds check can be a comparison and branch. Its diagnostic
  can carry a compact source-site identifier. Use static proofs to
  eliminate checks where the language permits it.
- Preserve managed construction, reservation and refusal behavior,
  and ownership and lifetime obligations. Keep the existing allocation
  policy for the experiment. Any remaining runtime helper takes explicit
  operands and has a non-Rust implementation or a declared native
  provider. [Managed construction rules][managed]

### Core equivalence and local invariants

For each admitted program, evaluating validated Core and executing its
lowered post-Core IR on identical inputs must give the same observable
behavior. This includes the result, any terminal failure, and the
required order of observable effects and cleanup. Comparisons use the
same external inputs and corresponding native replies.

Derive a local invariant for each lowering rule from this requirement.
Relate the live Core values, continuation, and resource obligations
at entry to the operands and state of the lowered region. Every exit
must produce the corresponding values and continue along the matching
normal or failure path with the required obligations. One Core operation
can lower to several blocks. The relation compares what the values and
control represent across the region.

- **Lexical read.** The selected local or capture represents the
  value of the checked Core binding in that scope. Changing the
  location of a binding preserves the value read and its required
  lifetime.
- **Constructor match.** Evaluate the scrutinee once. The chosen edge
  enters the arm Core would select, and its field operands represent
  fields of that same scrutinee. A field read relies on the constructor
  refinement established along the edge.
- **Call.** Invoke code for the selected Core callable with corresponding
  captures and operands evaluated in the same order. Deliver the result
  to the corresponding continuation. A tuple-to-operands rewrite also
  preserves the construction and refusal obligations of the call.
- **Checked access.** The success edge authorizes access to the same
  object and offset that were checked, with the backing still live.
  The failure edge produces the corresponding failure before the
  access occurs.
- **Tail transfer.** The backedge supplies the arguments that Core's
  next call would receive. It preserves the continuation's result and
  the cleanup and failure obligations still in force at the transfer.

Check these invariants through construction where possible and apply
them again when a transform changes the corresponding part of the
graph. A lowered graph can satisfy SSA and layout rules while sending
the wrong value along an otherwise valid edge. Rule-local preservation
and differential evaluation against Core cover that obligation.

### Validator and LLVM boundary

Initial lowering from validated Core can establish the post-Core IR
contract by construction. A builder can reserve block IDs before their
bodies are defined. Sealing the function establishes that each reserved
block has a body and that its edges are valid. The lowering boundary
checks any remaining obligations. When construction establishes the
full contract, a separate validation pass over the lowered graph is
optional.

Every post-Core transform validates its output before the next
transform or LLVM emission. The Ash validator checks SSA definitions
and dominance, block argument types, call signatures, and field access
under the required layout and variant refinements. It checks that
success-only values stay on success paths and that transfers satisfy
the applicable lifetime and cleanup rules. A recursive call can become
a backedge when the transfer preserves those obligations. The transform
still has to preserve the Core program's behavior. IR validation checks
the contract of the resulting graph.

LLVM emission consumes this IR and the target layout and ABI information.
Block parameters lower to LLVM `phi` nodes where needed. Each operation
has executable operands and a known layout. Validation provenance may
carry a source-site ID for diagnostics. Binder selection, match-arm
selection, and native binding selection are already explicit in the IR.
The compiled path qualifies only if it runs independently of an embedded
Core image and a generic operation dispatcher.

### Generic list search

This sketch shows the normal edges of `contains`. `Value` is the shared
representation of the erased element type, and `ListRef` and `ConsRef`
refer to known layouts. The `Cons` edge supplies a refined reference.
The equality callable here admits the internal two-operand convention.
Fallible operations also have failure edges under the selected failure
convention.

```text
fn contains(equal: Closure(Value, Value) -> Bool,
            needle: Value, items: ListRef) -> Bool
entry:
    jump scan(items)

scan(cursor: ListRef):
    switch_tag cursor
        Nil        -> done(false)
        Cons(cell) -> compare(cell)

compare(cell: ConsRef):
    first = load_field cell, Cons.first
    rest  = load_field cell, Cons.rest
    found = call_closure equal(needle, first)
    branch found, done(true), scan(rest)

done(result: Bool):
    return result
```

The loop keeps the callable and needle as local values and passes the
next cursor on the backedge. This example illustrates the IR shape.
[Boolean map/fold](#qualification) remains the first qualification
fixture.

### Decisions required by an implementation slice

The IR contract fixes what the backend consumes. Each slice records
the Core forms it admits and settles the following decisions for those
forms before using them in a production lowering:

- The representation of its erased values and the concrete layouts
  needed by the admitted constructors and captures.
- The internal call ABI, including closure captures, argument and
  result passing, and the proof for any conversion from a tuple
  argument to separate operands.
- The lowering of storage, failure, and cleanup for the operations it
  admits, including the ownership of data live at a call or across a
  control transfer.
- The entry and native helper signatures it uses and the link inputs
  that satisfy the Rust-free executable requirement.

An unresolved representation or semantic obligation leaves the
affected Core form outside the slice. Reject it during backend
admission. A design that needs a Core-node lookup in emitted execution,
a different observable failure or cleanup rule, or a Rust link input
returns to design review. Local data structures, instruction syntax,
and optimization strategy can vary within the contract. Each slice
ties its choices to the checks in [Qualification](#qualification).

### First slice: Boolean map/fold

Admit the Core forms used by [Boolean map/fold][bool-fixture] and a variant
with a captured Boolean. The profile covers `Unit`, `Bool`, tuples, nominal
constructors and matches, direct recursion, and ordinary higher-order calls.
The first slice uses concrete representations throughout. Settle the shared
erased-value ABI with a later fixture that calls the same polymorphic body at
two different types.

- **Data layouts.** Use an SSA Boolean and store it as a canonical `0` or
  `1` byte in records. Derive record layouts from checked constructor and
  payload types. A `Flags` reference points to a managed record with a byte
  tag. `Nil` has only the tag. `Cons` has the tag and a reference to its
  managed `(Bool, Flags)` payload. A tag test authorizes the `Cons` payload
  read. The [DN-0071 Boolean fold][bool-fold] used a null sentinel on a list
  built by its harness. This slice builds the list in the executable and
  preserves the managed construction of both variants and the payload tuple.
  [Core constructor rules][constructors]
- **Calls.** Emit direct calls to known functions. A callable value carries
  a typed code reference and a capture reference, empty for a capture-free
  callable. Pass captures to the code explicitly and read their fields by
  fixed offsets. Pass each source tuple argument as one reference to its
  managed record. Split a tuple into operands only under the call invariant
  above.
- **Storage and failure.** A single invocation owns the backing for tuples,
  constructors and captures through result observation. Each producer pays
  its required work, checks size, and reserves its actual backing before
  initialization and publication. Shared tails remain live for the entire
  invocation. Pass the invocation state to code that uses it. Infallible
  functions return their native value. A fallible call returns a status and a
  success value available only on the success edge. The originating failure
  records its structured reason in the invocation state. The entry reports
  the outcome and releases the invocation's backing on both paths.
  [Managed construction rules][managed]
- **Entry and link inputs.** Emit the C ABI `int main(void)` in LLVM IR for
  `x86_64-unknown-linux-gnu`. It initializes the invocation, calls the compiled
  Ash entry with `Unit`, and writes the result or reports failure. Generate
  the managed work, reservation, and teardown code in LLVM IR. Link the
  emitted object with the platform C startup and C library for allocation,
  deallocation, and output.

The [test-only prototype and qualification results](stage-0/README.md)
exercise this slice on the GNU x86-64 target.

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

Run [Boolean map/fold][bool-fixture] through the real stage-0 build path.
Compare Core, post-Core execution, and the executable. Run the full program,
a variant whose result depends on a callback's captured Boolean, and a case
with controlled refusal at the same `Nil` construction. Check that refusal
produces the corresponding terminal failure without publishing that record
or returning an entry result.
Include list construction and teardown in the whole-program measurement.

On the same backend path, use a checked interface-backed handler and a scoped
native call to qualify those boundaries as they enter the admitted profile.

1. Compare the executable against Core on identical inputs, including
   results and observable operation order. Exercise the admitted rules'
   local invariants in representative normal and failure cases. Compare
   native resource acquisition and release where the fixture uses them.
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
[blocks]: DN-0071-block-lowering-experiment.md#block-ir-contract
[bool-fixture]: ../../benchmarks/pure/boolean_map_fold.ash
[bool-fold]: DN-0071-block-lowering-experiment.md#boolean-fold
[constructors]: ../../spec/dynamic-semantics.md#tuples-constructors-and-matches
[evidence]: ../../spec/dynamic-semantics.md#generated-interface-evidence
[effects]:
  ../../spec/elaboration.md#interface-backed-requests-and-fixed-callables
[managed]: ../../spec/dynamic-semantics.md#managed-construction
[native]: ../../spec/dynamic-semantics.md#native-symbol-execution
[ffi]: ../tools/ash.md#supported-foreign-execution
