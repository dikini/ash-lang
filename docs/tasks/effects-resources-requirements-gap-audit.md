# Effects and resources: requirements-to-implementation gap audit

Task-owned audit for [TASK-0065](TASK-0065-effects-through-ordinary-interface-composition.md),
started 2026-11-14. This records implementation evidence and remaining work;
it defines no language semantics and authorizes no extension.

## Baseline and method

The signed checkpoint `checkpoint/effects-foundation-2026-11-14` names commit
`c3e826a15a6f36648a903e20324e2238f6d1e697`. Local-main merge
`0dfcfb947d2a7f71f162266cf4299f70644a13f3` retains its exact tree
`dc39af33332869ed8176ec42d6cf3cd07ca68a12`. Independent review confirmed that
the [successful seven-stage gate](../../target/codex-managed-construction/legacy-removal-gate/final-gate-10.json)
and its 3,489 passing tests cover this unchanged tree. This audit ran no builds,
tests or probes. Two read-only passes compared the requirements with current
specification, prior obligations and actual Source/Core/runtime consumers;
the independent integration reviewer checked the retained refs and findings.

The bounded sequential implementation is delivered. One previously recorded
private summary consistency repair remains open. General soundness proofs and
broader expressivity are separate work; neither test success nor this audit
proves their completion.

## Requirement dispositions

| Requirement | Current disposition and evidence | Remaining boundary |
| --- | --- | --- |
| Ordinary types, interfaces and impls express services and explicit control | Delivered within the [ordinary callable/interface rules](../../spec/static-semantics.md#interfaces-and-constrained-schemes). Checked impls supply evidence; qualified schemes and authenticated evidence cross opaque imports. [Core](../../spec/elaboration.md) checks actual composition. | Opaque clients use published contracts without reopening hidden bodies or forging authenticated facts. |
| L/A/U values, arrows and actual captures | Delivered under [value usage](../../spec/static-semantics.md#value-usage-permissions) and [qualified capture](../../spec/static-semantics.md#qualified-values-and-lexical-authority). Capture transfer is distinct from latent argument use. | Generic Type actuals remain U-only; restricted recursive/type-abstraction and unresolved evidence capture cases reject. |
| Lexical lifetimes, support, fresh authority and early close | Delivered. Full Names differ from retained support; `Scope` activation and monotone phases govern current validity. [Opaque resource](../../tests/fixtures/value-usage/scoped_resource.ash) owns actual authority and a saved linear action. | Native freshness, isolation and release laws remain primitive assumptions. Lexical identity alone creates no owner. |
| One-shot, discardable and multi-shot control | Delivered fixed-permission sequential contracts in [modes](../../tests/fixtures/continuation-control/modes.ash) and [owned replay](../../tests/fixtures/continuation-control/owned.ash). | A consuming use can enter, transfer or settle; it does not promise body entry. Affine omission runs no cleanup. Owned replay returns a successor; owning-stack cloning, overlap and rollback are excluded. |
| Actual completion through opaque interfaces | Delivered explicit saved-action settlement in [resource](../../tests/fixtures/value-usage/scoped_resource.ash), [coroutine](../../tests/fixtures/generic-capture/coroutine.ash) and [non-memory Ticket](../../tests/fixtures/generic-capture/pure_coroutine.ash) cases. | Normal paths only. Termination and abnormal/cancellation completion are not established. |
| Imports, transforms, images and real native consumers | Delivered connected [continuation](../../src/driver/continuation_control_tests.rs), [coroutine](../../src/driver/generic_capture_tests.rs) and [resource](../../src/driver/scoped_resource_tests.rs) paths, including execution after Source removal. | This is executable evidence, not a compiler/runtime simulation theorem. The isolated summary consistency gap below remains open. |
| Minimize compiler forms and remove legacy builtins | Delivered wholesale retirement without successor resource builtins. Effect Core retains synchronous `Request` and lexical `NativeInterpret`; managed backing and compiler Syntax have explicit consumers. | Retired dynamic handler, Store, cell, cleanup, hook and worker behavior has no compatibility guarantee. |
| Verification aligned with general types and witnesses | Source and Core check actual usage, support, Names, evidence and phase composition; [published-contract map](foundation-acceptance-and-legacy-removal-plan.md#foundation-obligation-and-witness-map) identifies producers/consumers. | General rule/inference/elaboration soundness remains unproved. The private summary helper has a concrete consistency omission. |
| Learn from experiments and reuse meaningful fixtures | [F01–F23 map](foundation-acceptance-and-legacy-removal-plan.md#foundation-obligation-and-witness-map), [concept catalogue](../design/effects-logic/redesign-catalogue-and-proof-plan.md#concept-reference) and existing Amb/minimax/coroutine examples retain bounded evidence. | Historical models keep their original premises; deleted test machinery is not a future dependency. |
| Macro syntax and user-facing ergonomics | Separate [TASK-0066](TASK-0066-effects-resources-syntax-and-dx.md); syntax was explicitly secondary. | Ordinary contracts must stand before new surface sugar. |

## Concrete implementation remainder

The isolated summary reauthenticator accepts a unique nominal header's supplied
support without checking correspondence to its canonical representation. The
[live nominal admission](../../src/resolved.rs) compares usage/support when an
alias repeats an already registered nominal, but inserts the first header's
supplied facts directly. Deferred representation checks authenticate kinds and
provenance; they do not derive that support correspondence.

[TASK-0065's existing observation](TASK-0065-effects-through-ordinary-interface-composition.md#foreign-scope-summary-repair-2026-11-13)
records an erased-support mutation accepted by this helper and schedules its
repair at the combined summary/linker checkpoint. That obligation was not
discharged by legacy removal. The fields are private; separate Source/Core
correspondence and checked-image expected facts protect executable ingress.
There is no demonstrated Source/Core/image/runtime bypass. This finding leaves
the bounded removal acceptance intact while preventing closure of the broader
summary obligation.

The smallest next implementation is to derive and check the first header's
support against its authenticated representation using existing qualification
queries. Reuse the recorded mutation and a retained positive opaque import;
add no observer, census, tariff model or new harness. Confirm the exact repair
boundary before editing and run only the affected checks after a coherent fix.

## Formal bridges

[GenericCaptureSubstitution](../design/effects-logic/GenericCaptureSubstitution.lean)
proves bounded fixed-U environment/value substitution but has no invocation or
phase-operation syntax. [QualifiedCaptureExecution](../design/effects-logic/QualifiedCaptureExecution.lean)
proves frame and phase properties for its constructed steps. Their immediate
missing connection is ordinary application with concrete Scope contracts:
callee evaluation, argument evaluation, body entry, substitution and held-frame
safety across an early close.

General value/Scope substitution, progress/preservation, inference soundness and
typed elaboration/execution correspondence remain broader obligations. Reuse
these kernels; a second set-level frame lemma or a full compiler-proof project
is not required to repair the concrete summary omission. Foreign correctness
requires verified native implementations or explicit assumptions.

## Extensions requiring a concrete API

General permission/support/phase polymorphism, permission-aware restricted
generic actuals, supported restricted recursion, explicit qualified impl heads,
loans, abnormal control, concurrent replay and indexed heap placement remain
unsupported extensions. They are not confirmed blockers for the delivered
sequential cases.

For example, a generic Type formal cannot accept linear `Template<S>`; fixed
receiver protocols work today. A generic phase-changing close cannot assume an
unknown payload is apart from the closing Scope. Existing coroutine `finish`
returns the payload and an A-free settlement carrier, which concrete code
settles before close. Qualified impl heads require matching/coherence rules
because distinct heads can coincide after substitution. These restrictions
need an expressivity case before additional type forms are selected.

## Next work

Root owns the next handoff: repair the summary-header support correspondence
omission, with independent review and focused evidence. Keep the call/frame
proof bridge separately visible. Revisit the original acceptance criteria after
that repair; no optional extension or additional test infrastructure is a
default completion dependency.
