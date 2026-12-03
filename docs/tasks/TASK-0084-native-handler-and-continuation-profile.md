# TASK-0084: Design the native handler and continuation profile

- ID: `TASK-0084`
- Status: planned, design
- Related: [DN-0079](../design/DN-0079-compiled-native-modules.md#planned-abi-extensions-beyond-the-first-scalar-profile),
  [AD-0020](../decisions/AD-0020-incremental-standalone-native-modules.md),
  [TASK-0079](TASK-0079-incremental-standalone-native-modules.md),
  [TASK-0080](TASK-0080-cross-module-native-closures.md),
  [TASK-0083](TASK-0083-native-polymorphic-evidence-profile.md)

> This task organizes work. It does not define Ash semantics.

## Dependencies

Start from the [current control semantics](../../spec/dynamic-semantics.md)
and the existing standalone control runtime. Determine which closure and
evidence contracts the supported caller-supplied forms need across objects.

## Work

Trace an existing explicit continuation protocol across separately compiled
objects. Identify the signature and admission premises, invocation owner,
and lifetime of control state. Account for ordinary calls, tail calls, deep
spill, and failure cleanup. Check separately whether any caller-provided
handler case is expressible under current Ash. A case that needs new language
semantics belongs in a change proposal.

## Progress

The profile boundary and delivery scope are open.

## Verification

Record a provider/consumer case and its Core trace through normal completion,
deep spill and failure. Identify a mismatched control premise that admission
must reject. Use the evidence to justify a bounded profile or record the gap
that keeps it deferred. Product delivery needs an accepted decision.
