# TASK-0084: Design the native handler and continuation profile

- ID: `TASK-0084`
- Status: design evidence recorded, delivery decision pending
- Related: [DN-0079](../design/DN-0079-compiled-native-modules.md#planned-abi-extensions-beyond-the-first-scalar-profile),
  [AD-0020](../decisions/AD-0020-incremental-standalone-native-modules.md),
  [TASK-0079](TASK-0079-incremental-standalone-native-modules.md),
  [TASK-0080](TASK-0080-cross-module-native-closures.md),
  [TASK-0083](TASK-0083-native-polymorphic-evidence-profile.md)

> This task organizes work. It does not define Ash semantics.

## Dependencies

The [source checking rules](../../spec/static-semantics.md#local-interface-backed-requests-and-handlers)
and [Core elaboration](../../spec/elaboration.md#interface-backed-requests-and-fixed-callables)
govern source handlers. [Ordinary application](../../spec/dynamic-semantics.md#application)
governs the resulting calls. AD-0020 governs the separate-object boundary
and TASK-0080 supplies the native closure entries.

## Work

Trace an existing explicit continuation protocol across separately compiled
objects. Identify the signature and admission premises, invocation owner,
and lifetime of control state. Account for ordinary calls, tail calls, deep
spill, and failure cleanup. Check separately whether any caller-provided
handler case is expressible under current Ash. A case that needs new language
semantics belongs in a change proposal.

## Progress

### Explicit continuation passed as an ordinary closure

`resume_with` below takes a caller-supplied, unrestricted `Bool -> Bool`
continuation and tail-applies it to `true`. In Core, `run` constructs the
closure over `seed` and passes it to the imported definition. The provider
applies that closure. The consumer's match observes the first reply and then
passes the same closure through 600 non-tail calls before applying
`resume_with` again. The outer matches observe the second reply.

The consumer owns both callback entries and constructs the environment in the
shared `AshInvocation`. The provider's fast entry takes the closure pointer as
its source argument. It loads the fast address from header word 0 and passes
the word-erased reply, the environment pointer and the same invocation, with
depth incremented for the adapter. A signature-compatible direct tail call
can use `musttail`. This indirect fast call uses the ordinary bounded call
adapter and forwards its status and result.

At depth 512 the shallow entry starts the explicit control loop with a root
reply slot on its stack. Active frames have separate storage from managed
Ash values. A non-tail call saves its next step and gives the child its reply
slot. The consumer's terminal `descend` branch passes the current frame to the
provider's push entry. The provider loads the callback's push address from
header word 1 and passes the same parent, reply destination and frame for
reuse. The starter can replace the frame if it needs more capacity. Returning
writes the reply, frees the completed frame and resumes the parent. Failure
propagates through the same status, and invocation teardown releases the
managed environment. The trampoline owns active frames and the closure
retains its lexical environment. See
[LLVM control](../../src/build/stage0/llvm/control.rs),
[frame allocation and return](../../src/build/stage0/control.ll), and
[invocation teardown](../../src/build/stage0/runtime.c).

TASK-0080's callable ABI covers these synchronous callbacks. Binary admission
already pairs the object with the expected semantic fingerprint, nested
callable signature, ABI revision and ELF entry symbols. The same
representation can serve a checked ready
evidence callable in TASK-0083's proposed scope. A deferred recipe requires
instantiation and separate admission evidence. Cross-object ownership for
callables with lexical authority requires evidence about use permissions
and scope support under the [qualified value rules](../../spec/static-semantics.md#qualified-values-and-lexical-authority).

### Source `handle` with an imported fixed entry

The `Query` example below is expressible in current Ash. The provider's
verified summary publishes `ask`'s source row, checked ordinary entry and
ordered exact keys. The consumer supplies the `Bool` handler slot and the
success continuation. The Core installation applies `run` to a generated
body closure. That closure calls the ordinary `ask` entry with its slot, the
source `false` argument and the rest of the computation. `ask` calls the
checked `IQuery<Bool, Bool>.query` method with the slot, payload and reply
continuation. The method replies with the slot's `true`, and the consumer's
suffix and `finish` return `true`. The callbacks run within the same invocation.
The trampoline executes the checked ordinary calls and their replies.

The separate-object build falls back to one program object. The current
[signature encoder](../../src/build/stage0/native_modules.rs) cannot encode
the fixed entry's mixed tuple domain `(Bool, Bool, Bool -> Bool)`. It accepts
only flat scalar tuple parameters and has no general tuple lane. The fixture's
public implementation-method export also independently makes this module
ineligible. The [verified summary codec](../../src/core/module_container/summary_codec.rs)
already carries the fixed source scheme and ordered exact keys. A native
extension can authenticate those facts through the existing semantic premise.

If native delivery is needed, start with this monomorphic, single resumable
slot. The checked entry would need an agreed mixed-tuple representation and
a way to satisfy the public backing implementation requirement. Its ready,
unrestricted closures can reuse the fast and push entries. Admission must bind
the canonical definition, complete effect key and slot position to the checked
entry, alongside the physical tuple, reply and closure conventions. Retain
the checked evidence relationship for the concrete backing method. Evidence
for effectful or authority-bearing callbacks, including restricted captures
or live Scope arguments, requires its own admission and lifetime analysis.
Keep the first slice to direct installation and ready evidence. Residual
forwarding and coalesced slots require further design. Syntax transformers use
companion Core or source. Their checked entry runs with a fresh compiler host
and transfers output before disposal under the [transformer execution rules](../../spec/syntax-expansion.md#transformer-execution).

## Verification

Both pairs below use `provider.ash` and `consumer.ash` in their own directory.
Run `ash --cache-dir DIR consumer.ash` and then
`ash build --backend standalone --output FILE --cache-dir DIR consumer.ash`.
With local `main` at `333f9cb4`, the prebuilt CLI and Clang 21.1.8 on x86-64
GNU produced `true : Bool` in Core and standalone for each pair. The CLI
was reused without a Cargo build. Its SHA-256 was
`914d0f095b70284abeae36039707480d783e276d6e4eac278c6a3252d40f4515`.

### Ordinary continuation fixture

`provider.ash`

```ash
pub resume_with : (Bool -> Bool) -> Bool
resume_with next = next true
```

`consumer.ash`

```ash
import provider (resume_with)

descend : (Int, Bool -> Bool) -> Bool
descend (n, next) = match n == 600 {
    true => resume_with next
    false => match descend(n + 1, next) {
        true => true
        false => false
    }
}

run : Bool -> Bool
run seed = {
    let next : Bool -> Bool = fn(reply) {
        match 18446744073709551616 + 1 == 18446744073709551617 {
            true => match reply {
                true => seed
                false => false
            }
            false => false
        }
    }
    match resume_with next {
        true => descend(0, next)
        false => false
    }
}

main : Unit -> Bool
main () = run true
```

The build published two `.o`/`.ashn` pairs. `llvm-nm-21` showed the provider
defining both entries and the consumer importing both. GDB observed a shared
invocation across fast entries at depths 2 and 3 and the same nonnull frame
passed for reuse across the two push entries. For the failure probe, change
the initial work operand in `ash-glue.ll` from `18446744073709551615` to `7006`
before compiling glue, as in the
[existing glue limit injection](../../tests/program_build_standalone.rs).
Both module object hashes stayed equal. The shallow call completed, and the
deep callback reached its first large integer literal with zero work remaining.
The executable exited 2 with empty stdout, `runtime.work-budget-exhausted`,
and cleanup status `complete`. GDB observed all 92 spill-frame allocations
freed and the managed callback allocation freed once.

Changing only the provider body to `next false` made Core and standalone
return `false : Bool`. The cache retained a new provider pair and the
consumer object's path, modification time and SHA-256 stayed equal.

### Fixed handler fixture

`provider.ash`

```ash
pub interface IQuery<H, A> {
    query : (H, Bool, Bool -> A) -> A
}

pub effect Query handler<H, A> uses IQuery<H, A>

pub impl IQuery<Bool, Bool> {
    query (chosen, _, next) = next chosen
}

pub ask : Bool -> Bool ! {Query}
using (Query : Bool) answering Bool
ask input = perform Query.query (input)
```

`consumer.ash`

```ash
import provider (Query, ask, impl IQuery)

finish : Bool -> Bool
finish value = value

run : ((Bool, Bool -> Bool) -> Bool) -> Bool
run body = body (true, finish)

main : Unit -> Bool
main () = handle (Query) using (run) {
    match ask false {
        true => true
        false => false
    }
}
```

The standalone build emitted `ash-module.o` and published zero module pairs.
Removing the public implementation route produced `constraint.unsatisfied`.
Adding `Other` with the same backing interface and changing the consumer to
`handle (Other)` produced `effect.interface-contract` with `absent-selection`.
The native counterpart must reject a substituted `Other` slot against the
checked `Query` premise even when the lowered entry has the same physical
signature and the pair passes digest and ELF checks. The current fallback
leaves this native negative, separate-object spill and failure cleanup for the
fixed entry, and provider-only rebuild with consumer reuse unverified.

Existing [continuation-control tests](../../tests/continuation_control.rs)
passed for fixed-call evidence visibility, coalesced keys, source macros and
linear, affine and unrestricted callback use. Product delivery of the fixed
entry needs an accepted decision and the outstanding connected native checks.
