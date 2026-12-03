# TASK-0082: Invocation-owned native module globals

- ID: `TASK-0082`
- Status: deferred, no demonstrated need
- Related: [AD-0020](../decisions/AD-0020-incremental-standalone-native-modules.md#follow-on-abi-boundaries-and-explicit-exclusions),
  [DN-0079](../design/DN-0079-compiled-native-modules.md#planned-abi-extensions-beyond-the-first-scalar-profile),
  [TASK-0079](TASK-0079-incremental-standalone-native-modules.md)

> This task organizes work. It does not define Ash semantics.

## Dependencies

Revisit when a concrete library shows a requirement for once-per-invocation
initialization that explicit construction and parameter passing cannot meet.
Use that case to determine whether a special form is warranted. Any change to
source or Core semantics requires an accepted change proposal.

## Work

AD-0020 reserves an ABI that would store module data in a fixed-offset
`void **modules` table on `AshInvocation`. A stateful object would carry a
link-defined slot reference and a `__init` entry. The Native Binding Record
would describe those requirements, and executable glue would run the
initializers in dependency order before `main ()`. Backing would attach to
`ctx->head` for teardown. This design remains an option if a use case warrants
reopening the task.

## Progress

The task is deferred because there is no demonstrated need for implicit
module initialization. Libraries can construct managed data explicitly and
pass the resulting value to their operations.

The production pipeline has no source producer for allocated module data.
[Global function presentations](../../spec/syntax.md#global-function-presentations)
require at least one pattern or a typed function header. A probe with
`saved : Box` and `saved = Box(41)` fails at the missing equation pattern.
[Declaration transformers](../../spec/syntax-expansion.md#imported-declaration-syntax) use the
same module grammar. The internal foreign-constant lowering is restricted to
ground `Int` literals. Local guarded recursive data already has an execution
path inside a function. The reserved slot and initializer ABI specifies how to
link an admitted module value once one exists.

## Verification

If the reserved ABI is adopted:

- Link one unchanged stateful object into two programs that assign it different
  slots. Check dependency reads and initialization order against Core.
- Exercise repeated invocations and a failure after partial initialization.
  Verify isolation and complete cleanup. Reject a missing required initializer
  or slot binding and check that stateless modules request neither.
