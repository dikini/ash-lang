# DN-0071: Block lowering for calls, failures, and continuations

- ID: `DN-0071`
- Status: exploring
- Related: [DN-0045](DN-0045-native-compilation-and-interactive-execution.md),
  [DN-0066](DN-0066-c-machine-numerics.md),
  [DN-0070](DN-0070-interface-backed-effects-and-handlers.md),
  [AD-0007](../decisions/AD-0007-typed-core-dialects.md),
  [AD-0013](../decisions/AD-0013-generated-native-bridges-and-program-builds.md)

> This exploratory note proposes a disposable comparison. The specification
> governs current Ash. A decision and task would govern any production backend.

## Question

Can a small typed block IR lower checked Ash to code with direct calls, scalar
values, and explicit failure edges? For a fixed interface-backed handler, does
turning a local success continuation into a block improve the result beyond
ordinary call lowering and LLVM inlining?

## Context

[AD-0013](../decisions/AD-0013-generated-native-bridges-and-program-builds.md)
packages checked Core and the evaluator in a native executable. The public file
pipeline validates [Effect Core](../../spec/elaboration.md#effect-core-lowering)
even for ordinary code. Current [interface-backed handler elaboration](../../spec/elaboration.md#interface-backed-requests-and-fixed-callables)
passes handlers, payloads, and success functions through ordinary calls. Fixed
callables publish the exact slot keys and their argument order. The implicit
capture model discussed in [DN-0045](DN-0045-native-compilation-and-interactive-execution.md#cps-and-explicit-control)
predates this boundary. Builtin checked `I32` failure has its own nearest
boundary and abandons the rest of that computation on the first failure.
See the [machine scalar rules](../../spec/dynamic-semantics.md#machine-scalar-operations).

The audit at `d0500ee7` found these opportunities in the current interpreter.

| Current cost | Candidate |
| --- | --- |
| Every entered node appends to the trace. The ordinary driver takes the value and heap. | Make tracing opt-in on the ordinary execution path. [Evaluator](../../src/eval/machine.rs#L925) · [Driver](../../src/driver.rs#L1114) |
| A match copies its arm table and allocates scratch storage. Ordinary alias resolution inserts into a `HashSet` on the first visit. | Reference immutable arms, fast-path non-alias cells, reuse scratch storage, and lower shared tag tests and field reads. [Match entry](../../src/eval/machine.rs#L2093) · [Location and pattern walk](../../src/eval/machine.rs#L2931) |
| Locals live in linked environments. Recursive lookup can rebuild a capture projection. | Assign fixed slots and compute capture layouts once. Call known recursive entries directly. [Capture projection and lookup](../../src/eval/environment_capture.rs#L173) |
| Tuples cross unary calls as heap objects. Inline scalars still occupy `Value` slots in generic fields. | Pass known tuple fields directly, use typed layouts, and eliminate aggregates whose fields are consumed locally. [Tuple construction](../../src/eval/machine.rs#L2061) · [Value layout](../../src/eval/value.rs#L469) |
| Inline `Int` operands enter `BigInt` arithmetic. Packed large operands are reconstructed. | Use checked inline arithmetic and an exact fallback. Measure large-number conversions separately. [Integer reads](../../src/eval/machine.rs#L2584) · [Arithmetic](../../src/eval/machine.rs#L3332) |
| Effect type application rebuilds lexical maps. Selected evidence can reach its method through ordinary curried applications. | Specialize known call targets and evidence. Erase metadata once the lowered code has no runtime consumer for it. [Instantiation](../../src/eval/instantiation.rs#L203) · [Evidence lowering](../../spec/elaboration.md#interface-evidence-lowering) |
| The evaluation heap retains appended cells. Buffer operations copy backing, and native requests scan boundaries and marshal generic values. | Measure live storage after eliminating short-lived objects. Compare shared buffer backing and typed native bridge calls as separate experiments. [Heap handoff](../../src/eval/machine.rs#L1025) · [Buffer operations](../../src/eval/machine.rs#L2750) · [Native dispatch](../../src/eval/machine.rs#L1426) |

Ash already elides operand tuples for authenticated direct `Int` arithmetic
and direct checked `I32` add and multiply. That optimization supplies reusable
callee identity and operand-order evidence. The new experiment tests how much
more a typed execution representation can expose. [Direct-call derivation](../../src/core/integer_calls.rs#L36)

## Constraints

- Preserve strict evaluation order, first matching arm, exact evidence and
  handler selection, lexical captures, and value usage. Equal instantiated
  keys can still occupy separate published handler slots.
- Eliminate shape tests only where admission establishes the shape. A failure
  that depends on runtime values still needs its branch or a proof that the
  branch is unreachable. Construction outside the lowered workers keeps the
  managed reservation, initialization, and publication rules.
- Limit the experiment to the three worker shapes below on Linux x86-64. The
  harness supplies prepared inputs and converts results for comparison. Its
  layouts and status codes are private. General recursive data construction,
  a foreign ABI for Ash values, arbitrary indirect calls, and runtime reclamation
  are outside the experiment.
- Keep independently validated Core as the input and reference evaluator.
  The probe derives each worker from that Core and refuses unsupported shapes
  before emitting code. Causal Core origins accompany the lowered instructions
  and distinguish the two arithmetic failure edges even when they share a block.

## Candidate directions

Start with typed blocks and explicit edges. Lower ordinary code in direct style.
Use block arguments for local joins and preserve the ordinary function view of
continuations until their call sites are known. For the fixed handler, compare
two paths through the same block IR and LLVM toolchain. The baseline closure-
converts the success function and emits ordinary calls with code and capture
arguments. LLVM may inline or eliminate them. The second path specializes the
known handler and changes the success function into a local block before LLVM.

A uniform CPS transform would make call continuations explicit throughout the
program and permit a broader comparison. It would also add a calling-convention
question to the fold and checked arithmetic cases. Defer that comparison until
these cases show whether the local transform adds value. A fold backedge and
an arithmetic failure edge already have direct block representations.

### Block IR contract

The examples use block parameters for values transferred by an edge. Local
branches pass typed arguments and lower to LLVM `phi` nodes where needed.
An `add_i32_checked` or `mul_i32_checked` terminator sends the result only to
its success block and records the original failing site on its failure edge.
`Cons` denotes a list refined as nonempty by the `switch` arm. `flags` borrows
an immutable list for the call. `i32` here denotes machine bits interpreted as
signed by the checked operations.

The independent block validator checks SSA definitions and dominance, target
and call signatures, block argument types, constructor refinements, and
provenance. It checks that checked results are available only on success edges.
A continuation changed to a block must remain within one function, have known
tail transfers as all its uses, and pass the live captures with the correct
types and permissions. Static callee eligibility and exact evidence selection
come from the validated Core input. The LLVM blocks below show expected shapes
before target-specific optimization. See the LLVM reference for
[`phi`](https://llvm.org/docs/LangRef.html#phi-instruction) and
[arithmetic with overflow](https://llvm.org/docs/LangRef.html#arithmetic-with-overflow-intrinsics).

### Boolean fold

Use a tail-recursive fold over an existing list. Derive XOR from the two Boolean
matches and check all four input pairs. The loop carries the cursor and the
accumulator. The private layout represents `Nil` as null and `Cons` as an
immutable `{ i8, ptr }` cell with a canonical `0` or `1` field. The harness owns
the cells through the call. Its conversion cost is charged separately from the
worker. The fold itself allocates no list, argument pair, or environment.

```ash
type Flags =
    Nil
    | Cons(Bool, Flags)

xor : (Bool, Bool) -> Bool
xor (left, right) = match left {
    false => right
    true => match right {
        false => true
        true => false
    }
}

fold : (Bool, Flags) -> Bool
fold (total, Nil) = total
fold (total, Cons(bit, rest)) = fold (xor (total, bit), rest)

main : Unit -> (Bool, Bool, Bool, Bool)
main () = (
    fold (false, Nil),
    fold (true, Nil),
    fold (false, Cons(true, Cons(false, Nil))),
    fold (true, Cons(true, Cons(false, Nil)))
)
```

```text
fold(total: bool, xs: flags) -> bool
entry:
    jump loop(total, xs)
loop(acc: bool, cursor: flags):
    switch cursor [Nil -> done(acc), Cons(cell) -> step(acc, cell)]
step(acc: bool, cell: Cons):
    bit, rest = fields cell
    next = xor acc, bit
    jump loop(next, rest)
done(acc: bool):
    return acc
```

```llvm
%Cons = type { i8, ptr }

define i1 @fold(i1 %total, ptr %xs) {
entry:
  br label %loop
loop:
  %acc = phi i1 [ %total, %entry ], [ %next, %step ]
  %cursor = phi ptr [ %xs, %entry ], [ %rest, %step ]
  %empty = icmp eq ptr %cursor, null
  br i1 %empty, label %done, label %step
step:
  %bit_addr = getelementptr %Cons, ptr %cursor, i32 0, i32 0
  %rest_addr = getelementptr %Cons, ptr %cursor, i32 0, i32 1
  %byte = load i8, ptr %bit_addr
  %bit = trunc i8 %byte to i1
  %rest = load ptr, ptr %rest_addr
  %next = xor i1 %acc, %bit
  br label %loop
done:
  ret i1 %acc
}
```

### Checked `I32` chain

Compute `(a + b) * c` under the canonical `i32_handle`. The success scalar
from add flows directly into multiply. Both failing edges reach the same
handler result and the first edge bypasses multiply. The private result is
`(success, value)` with `false, 0` for `I32Unrepresentable`. This worker has
only add and multiply, so its result needs no zero-divisor case. The admitted
callee identities come from the same canonical functions as the existing
[operand-elision fixture](../../tests/fixtures/machine-numerics/direct_checked_operands.ash).

```ash
no prelude
import @builtin.machine as M

chain : (M.I32, M.I32, M.I32) -> M.I32Arithmetic
chain (a, b, c) = M.i32_handle (fn(_) {
    M.i32_checked_mul (M.i32_checked_add (a, b), c)
})

word : Int -> M.I32
word value = match M.i32_from_int value {
    M.I32Converted(number) => number
    M.I32OutOfRange => word value
}

main : Unit -> (M.I32Arithmetic, M.I32Arithmetic, M.I32Arithmetic)
main () = (
    chain (word 2, word 3, word 4),
    chain (word 2147483647, word 1, word 0),
    chain (word 1073741823, word 1, word 2)
)
```

```text
chain(a: i32, b: i32, c: i32) -> (bool, i32)
entry:
    add_i32_checked a, b -> multiply(sum), overflow
multiply(sum: i32):
    mul_i32_checked sum, c -> done(product), overflow
done(product: i32):
    return (true, product)
overflow:
    return (false, 0)
```

```llvm
declare { i32, i1 } @llvm.sadd.with.overflow.i32(i32, i32)
declare { i32, i1 } @llvm.smul.with.overflow.i32(i32, i32)

define { i1, i32 } @chain(i32 %a, i32 %b, i32 %c) {
entry:
  %added = call { i32, i1 } @llvm.sadd.with.overflow.i32(i32 %a, i32 %b)
  %sum = extractvalue { i32, i1 } %added, 0
  %add_failed = extractvalue { i32, i1 } %added, 1
  br i1 %add_failed, label %overflow, label %multiply
multiply:
  %multiplied = call { i32, i1 } @llvm.smul.with.overflow.i32(i32 %sum, i32 %c)
  %product = extractvalue { i32, i1 } %multiplied, 0
  %mul_failed = extractvalue { i32, i1 } %multiplied, 1
  br i1 %mul_failed, label %overflow, label %done
done:
  %result = insertvalue { i1, i32 } { i1 true, i32 0 }, i32 %product, 1
  ret { i1, i32 } %result
overflow:
  ret { i1, i32 } { i1 false, i32 0 }
}
```

#### Local overflow-check comparison

Compare the unrestricted `I32` worker above with a variant that takes three
dynamic `U8` inputs. In Ash, widen each input with `u8_to_int` and
`i32_from_int`. Recognize the canonical conversion sequence in validated Core.
Every `U8` value is in `[0, 255]`, so the conversion succeeds and can lower to
`zext i8` to `i32`. The sum is in `[0, 510]` and the product is in
`[0, 130050]`. Connect the same checked add and multiply edges in both workers
and let LLVM use the widened input types. The bound comes from the local
operand producers. [Machine scalar rules](../../spec/dynamic-semantics.md#machine-scalar-operations)

The preliminary comparison used the handwritten worker above on Linux x86-64
with LLVM 21.1.8. It changed selected inputs to `i8` followed by `zext`,
substituted constants, or called an internal copy with the three constant
triples from `main`. It inspected IR after `opt -passes='default<O2>' -S` and
x86-64 assembly from `llc -O2`.

| Inputs visible to LLVM | Observed result |
| --- | --- |
| Three unrestricted `i32` values | Both overflow checks remain, with two overflow jumps in the assembly. |
| Three widened bytes | LLVM replaces both checked operations with plain add and multiply. The assembly has no overflow jumps. |
| Widened bytes for `a` and `b`, unrestricted `c` | LLVM removes the add check. The multiply still tests overflow. |
| Dynamic `a` and `b`, constant `c` of `0` or `1` | LLVM removes the multiply check. The add's overflow flag still determines success. |
| Three constant triples from `main` | LLVM inlines and folds the calls to `(true, 20)`, `(false, 0)`, and `(false, 0)`. The add overflow in the second case takes precedence over multiplication by zero. |

The [Core-derived comparison][checked-chain-probe] reproduced the
unrestricted, three-byte, and three-constant-triple results in the table with
LLVM 21.1.8. Core, the block interpreter, and native execution at `-O0` and
`-O2` agreed on six unrestricted and four dynamic byte cases. The native
constant adapters call the emitted unrestricted worker with the same triples
used by Core. LLVM folded all three adapters at `-O2`, including the failed
addition with a zero multiplier. Before optimization the byte worker contains
both checked operations and three zero extensions. After optimization it
contains ordinary add and multiply and no overflow tests. The mixed-width and
single-constant rows describe the handwritten comparison.

The probe derives the bound from the local widening operation. A separate
interval pass would need evidence that the block interpreter benefits or that
checked LLVM lowering retains a redundant test after the bound is exposed.
The comparison measures code shape and agreement across execution paths.

[checked-chain-probe]: block-lowering/README.md#checked-i32-chain-lowerer

### Fixed handler and local success continuation

Use a resumable `Answer.ask` whose known handler can omit the success function
or invoke it once in tail position. The source continuation uses `mask` after
the request. Reuse `xor` from the fold example and replace that example's
`main` with the entry below. The handler value `accept`, the payload, and
`mask` are all worker inputs. The defining effect, implementation and runner
are known from Core. The first-class callable and separately defined source
entry types retain their ordinary contracts.

```ash
interface IAnswer<H, A> {
    ask : (H, Bool, Bool -> A) -> A
}

effect Answer handler<H, A> uses IAnswer<H, A>

impl IAnswer<Bool, Bool> {
    ask (accept, payload, next) = match accept {
        true => next payload
        false => false
    }
}

finish : Bool -> Bool
finish value = value

run : Bool -> ((Bool, Bool -> Bool) -> Bool) -> Bool
run accept body = body (accept, finish)

masked : (Bool, Bool) -> Bool ! {Answer}
using (Answer : Bool) answering Bool
masked (payload, mask) = {
    let reply = perform Answer.ask (payload)
    xor (reply, mask)
}

dispatch : (Bool, Bool, Bool) -> Bool
dispatch (accept, payload, mask) = handle (Answer) using (run accept) {
    masked (payload, mask)
}

main : Unit -> (Bool, Bool, Bool)
main () = (
    dispatch (false, false, true),
    dispatch (true, false, true),
    dispatch (true, true, true)
)
```

After specializing the runner and its identity finish function, a baseline
can express the ordinary calls as follows. `after_ask` has its own return
convention and receives the captured `mask` through an environment. A
non-escaping environment may live in a stack slot in this baseline.

```text
dispatch(accept: bool, payload: bool, mask: bool) -> bool
entry:
    next = closure after_ask [mask]
    answer = call ask(accept, payload, next)
    return answer

ask(accept: bool, payload: bool, next: bool -> bool) -> bool
entry:
    branch accept -> resume(payload, next), decline
resume(payload: bool, next: bool -> bool):
    answer = call_indirect next(payload)
    return answer
decline:
    return false

after_ask(env: {mask: bool}, reply: bool) -> bool
entry:
    return xor reply, env.mask
```

The baseline LLVM shape passes a code pointer and a stack-backed capture.
The call remains eligible for ordinary LLVM inlining.

```llvm
define internal i1 @after_ask(ptr %env, i1 %reply) {
  %mask = load i1, ptr %env
  %answer = xor i1 %reply, %mask
  ret i1 %answer
}

define internal i1 @ask(i1 %accept, i1 %payload, ptr %code, ptr %env) {
entry:
  br i1 %accept, label %resume, label %decline
resume:
  %answer = call i1 %code(ptr %env, i1 %payload)
  ret i1 %answer
decline:
  ret i1 false
}

define i1 @dispatch_calls(i1 %accept, i1 %payload, i1 %mask) {
  %env = alloca i1
  store i1 %mask, ptr %env
  %answer = call i1 @ask(i1 %accept, i1 %payload, ptr @after_ask, ptr %env)
  ret i1 %answer
}
```

Specialize `ask` at this call site and turn the known `next` transfer into a
jump. The value that would have occupied a capture slot becomes a block
argument. Declining branches around all the work after the request. This is
where representing a CPS continuation as a local block removes indirection.

```text
dispatch(accept: bool, payload: bool, mask: bool) -> bool
entry:
    branch accept -> after_ask(payload, mask), decline
after_ask(reply: bool, mask: bool):
    result = xor reply, mask
    return result
decline:
    return false
```

```llvm
define i1 @dispatch(i1 %accept, i1 %payload, i1 %mask) {
entry:
  br i1 %accept, label %after_ask, label %decline
after_ask:
  %answer = xor i1 %payload, %mask
  ret i1 %answer
decline:
  ret i1 false
}
```

LLVM may simplify this function further because the XOR is safe to speculate.
The lowered control graph still distinguishes success from omission. A runner
that stores the continuation, uses an unknown callee, or does intervening work
after a call to it is a refusal control for this local transform. Known repeated
use requires its own analysis and remains in the ordinary call representation
in this experiment.

## Evidence and experiments

Use one end-to-end probe path. A single experiment owner connects the normal
file compiler's validated Core to worker admission, independent block
validation, execution in a small block interpreter, and LLVM emission and
execution. The same case manifest supplies dynamic inputs to the reference
Core evaluator and the probe. Source `main` is the oracle entry for these
examples. The probe selects the worker by its checked defining binder and
derives its body from Core. Its native harness translates only fixture inputs
and return envelopes. Compare full source observations as well as worker-only
timings so preparation and teardown costs remain visible.

[Pinned reference cases and runner](block-lowering/README.md) provide the
shared source and native comparison inputs.

### Commit slices

Each slice leaves an executable check at its own boundary. The subjects name
prospective commits. The prototype remains isolated from ordinary source
execution and `ash build`.

1. **Pin lowering reference cases.** Record the source workers, case inputs,
   reference outputs, target, and tool versions. Save expectations independently
   of the lowerer. Run the cases with current `ash`, then assemble and execute
   the handwritten LLVM workers against the same inputs.
2. **Lower the Boolean fold end to end.** Add the experiment entry, typed
   blocks, independent validator, interpreter, and LLVM emitter. Derive the
   worker from checked Core. Compare Core, block, and native results for empty,
   singleton, mixed, shared-tail, and long lists with both seeds. Check all four
   XOR inputs. Reject a wrong block argument type and a field read without a
   `Cons` refinement. Inspect the backedge for allocation, call, and
   environment-walk elimination.
3. **Lower checked I32 success and failure edges.** Admit the canonical add,
   multiply, and enclosing boundary. Add typed success edges and the overflow
   envelope. Compare success, signed extremes, and both overflow sites. In an
   instrumented run, overflow at the add must bypass the multiply block.
   Repeat the [local overflow-check comparison](#local-overflow-check-comparison)
   with the widened-byte variant and constant controls. Compare the Core,
   block, and native results and inspect the optimized overflow edges.
   Reject use of the sum on the failure edge and reject unsupported callees.
   Run the existing nested-boundary and division-order fixture as a Core
   reference control.
4. **Lower a fixed handler through ordinary calls.** Admit the exact fixed slot,
   selected method, and runner. Emit the success function with its capture as
   the LLVM inlining baseline. Compare block and native execution with Core for
   all eight inputs. Refuse unsupported specialization. Run the
   [equal-key fixture](../../tests/fixtures/interface-effects/coalesced.ash)
   as a Core reference control against collapsing published slots.
5. **Lower a local success continuation to a block.** Add one rewrite for known
   local tail transfers. Carry `mask` as a block argument and keep the omitted
   path. Revalidate and compare both variants on all inputs. Check that the
   rewrite emits neither a continuation record nor an indirect call. Give the
   analysis an escaping or non-tail use and check that it keeps the ordinary
   callable.
6. **Measure and record the comparison.** Compile both handler variants with
   the same LLVM build and target at `-O0` and `-O2`. Record compile time,
   worker runtime, end-to-end time, code size, calls, managed allocations, and
   peak frame or stack usage. Inspect generated IR and machine code. Record
   cases where LLVM already removes the continuation or harness overhead
   dominates.

The existing [pure benchmark corpus](../../benchmarks/pure/README.md) can
provide workload inputs. Use runtime parameters and repeat enough work per
sample to measure the workers separately from process startup. A positive
result is agreement with Core plus the predicted code shapes. Evidence for a
dedicated continuation pass requires a difference that survives ordinary LLVM
optimization, or an independently useful improvement in block interpretation.
Keep ordinary call lowering as the candidate if the native paths converge and
the block interpreter sees no gain.

### Preliminary check of the examples

The displayed source entries run on `d0500ee7`. The fixed handler also
matches its truth table on all eight inputs. On Linux x86-64, LLVM 21.1.8
assembles and verifies the handwritten workers. Native checks at `-O0` and
`-O2` cover empty and shared-tail lists, a 100,000-node fold, 3,335 checked
integer triples, and all eight inputs through both handler variants.

LLVM's `default<O2>` pipeline reduces both handwritten handler variants to
an XOR, a select, and a return. Ordinary inlining and simplification already
remove the continuation in this sample. The measured comparison below
uses IR derived from Core and also measures block interpretation.

Retain exact inputs, commands, output checks, IR, measurements, and contrary
findings as design evidence. Dispose of the probe after the comparison unless
it remains useful as an isolated reproduction. A later production decision
would identify the retained owner, runtime contracts, and integration gate.

### Measured handler comparison

The [benchmark runner](block-lowering/README.md#handler-benchmark) uses the
eight pinned handler cases in manifest order. Each lane checks every output.
The repeat counts apply to full eight-input batches. The optimized Rust
test harness measures Core and the two block workers. Clang compiles each
emitted worker at `-O0` and `-O2` for the same `x86_64-pc-linux-gnu`
target. The C loop and the existing integer ABI adapters use `-O2`
and link as separate objects without LTO.

The steady time excludes compilation. Core initializes and tears down
a fresh evaluator and executes the source `main` for each batch. Its
per-input time includes a share of that work and the result tuple. The
block lanes reuse the validated worker and include its frame scratch
storage. The native lanes pass runtime inputs through the adapter and
accumulate results in the C loop. The worker time includes that loop and
adapter. The harness warms each steady lane with about 10% as many batches
as it times.

Source preparation compiles and validates Core. For the block lanes it also
selects the fixed slot, lowers and validates the block program, and applies
and validates the local rewrite for that lane. The Core end-to-end sample
includes source preparation, execution through the driver, and observing the
result. The block sample sums source preparation, one checked result batch,
and teardown. The native sample sums source preparation, writing the LLVM
IR, Rust teardown, Clang's worker compile and link, and a fresh process
checking one result batch. The native samples reuse the C loop and adapter
objects. All samples use warm filesystem caches and exclude building the
experiment tooling.

#### Timings

The run used logical CPU 0 on an AMD Ryzen 7 7435HS under Linux, with
Rust 1.97.1 and LLVM 21.1.8. Each lane recorded nine samples. Each steady
sample ran 4,000 Core batches, 200,000 block batches, or 4,000,000 native
batches. The table shows medians. The [measurement receipt][handler-results]
includes raw samples, ranges, and input and emitted IR hashes.

| Lane | Steady ns/input | Prepare ms | End-to-end ms |
| --- | ---: | ---: | ---: |
| Core | 33,849.68 | 4.45 | 4.85 |
| Block ordinary | 355.95 | 4.56 | 4.64 |
| Block local | 144.19 | 4.53 | 4.62 |
| LLVM ordinary `-O0` | 7.27 | 28.70 | 75.62 |
| LLVM local `-O0` | 3.22 | 26.97 | 73.52 |
| LLVM ordinary `-O2` | 2.87 | 30.03 | 76.41 |
| LLVM local `-O2` | 2.88 | 29.09 | 75.68 |

The preparation column measures source preparation for Core and the block
interpreter, and LLVM IR-to-object compilation for the native lanes. Each
end-to-end measurement includes one eight-input batch. Source preparation
dominates the interpreter totals. Native link time alone was about 41 ms,
and a fresh run of an already linked worker took 1.23–1.28 ms across the four
lane medians. Both costs dominate the time for one batch of worker calls.

[handler-results]: block-lowering/benchmark-results.json

#### Calls, allocations, and code shape

| Lane | Calls per batch | Heap cells per batch | Peak depth or stack | Text |
| --- | ---: | ---: | --- | ---: |
| Core | 69 | 53 | 4 evaluator frames | — |
| Block ordinary | 12 | 0 | 3 worker activations | — |
| Block local | 0 | 0 | 1 worker activation | — |
| LLVM ordinary `-O0` | 12 | 0 | 48 B | 119 B |
| LLVM local `-O0` | 0 | 0 | 2 B | 37 B |
| LLVM ordinary `-O2` | 0 | 0 | 0 B | 7 B |
| LLVM local `-O2` | 0 | 0 | 0 B | 7 B |

Core counts dynamic `Apply` entries across the full source batch, retained
evaluator heap cells, and the machine's maximum explicit frame depth.
The heap count covers cells. Environments, trace buffers, and frame scratch
storage use separate host allocations. The blocks and native workers make
no Ash heap cells. The ordinary block interpreter creates the closure value
in its registers and allocates argument scratch for each worker activation.
Four accepted inputs reach the indirect success call. All eight enter the
method through the direct call. The local block worker has neither call.

Native text sizes cover the whole worker object's `.text` section, including
alignment between functions. Worker stack depths measure the furthest
address below the dispatch entry stack pointer and exclude the adapter and
C loop. The ordinary `-O0` call chain uses 8 bytes in dispatch, 24 in the
method, and two 8-byte return addresses on the accepting path. It stores
the Boolean mask on the stack and reads it through the continuation
environment. The local `-O0` worker branches within one function, with
two bytes of spill storage in the x86-64 red zone. Clang's stack report
records zero frame adjustment for that worker.

LLVM's `default<O2>` IR reduces both Core-derived variants to an XOR,
a select, and a return. Clang emits byte-identical worker text with a
move, XOR, AND, and return. Both calls and all stack traffic within
the worker disappear.

The local rewrite cut steady block interpretation by 59% in this probe,
where fewer worker activations also mean less register and argument setup.
The native `-O0` loop took 56% less time. At `-O2`, the measured ranges
overlap.

## Open questions

- Which representation wins once list preparation is charged to the same run?
- Which remaining lexical metadata matters for native requests and restricted
  captures when subsequent experiments admit those boundaries?
