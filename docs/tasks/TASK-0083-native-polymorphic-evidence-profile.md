# TASK-0083: Design the native polymorphic evidence profile

- ID: `TASK-0083`
- Status: planned, design
- Related: [DN-0079](../design/DN-0079-compiled-native-modules.md#planned-abi-extensions-beyond-the-first-scalar-profile),
  [AD-0020](../decisions/AD-0020-incremental-standalone-native-modules.md),
  [TASK-0079](TASK-0079-incremental-standalone-native-modules.md),
  [TASK-0080](TASK-0080-cross-module-native-closures.md)

> This task organizes work. It does not define Ash semantics.

## Dependencies

Start from the [current method evidence rules](../../spec/README.md#polymorphic-method-evidence)
and authenticated evidence adapters in verified Core. Resolve whether the
native profile needs TASK-0080's callable ABI before scheduling delivery.

## Work

Trace an imported constrained function call from selected implementation and
Core evidence adapter through the provider's exported native interface to the
consumer's call. Identify the method scheme and identity that native admission
must match, where any erased adapter runs, and what producer changes can leave
consumer objects reusable. Keep evidence authority with the existing checked
Core relationship.

## Progress

The profile boundary and delivery scope are open.

## Verification

Record one separately compiled provider/consumer case with a method-local type
parameter, its expected Core result, and a negative case with mismatched method
identity or evidence scheme. Use the cases to justify a bounded profile or record
the gap that keeps it deferred. Product delivery needs an accepted decision.
