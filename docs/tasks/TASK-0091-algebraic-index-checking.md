# TASK-0091: Algebraic index checking

- ID: `TASK-0091`
- Status: active
- Related: [CP-0044](../proposals/CP-0044-algebraic-index-checking.md),
  [AD-0019](../decisions/AD-0019-verified-core-modules-and-incremental-cache.md)

> This task organizes work. It does not define Ash semantics.

## Dependencies

CP-0044 was accepted at `00447c21` above the checked source-hole integration
at `42d39020`. [The implementation on `main`][retained] has the same Git tree,
`d1b0b5b6e9e083a63bfb1c18553e61a34ca8aa2c`, as the
[independently reviewed candidate][candidate].

## Work

The first production path starts with an opaque `Plan` declaration in one
source module. Its importer infers the suffix when calling `stripRead` and
executes the checked selection through the ordinary source driver.

| Checkpoint | Producer and consumer | Verification | CP-0044 evidence |
| --- | --- | --- | --- |
| A | Parser and resolver produce kinded index operands and defining generator identities. The source checker consumes them under the existing binder and structural work policies. | Parse, resolve, and execute the opaque import. Reject incorrect index kinds, order, and identities. | 1–3 |
| B | Source inference retains origin-bearing equations. Closure and candidate trials consume the same obligations and substitutions. | Run split fixtures with monomorphic, generalized, unused, and hole-candidate uses. | 3–4 |
| C | The checked source module supplies canonical types and generator facts to independent Core admission and the verified summary. Source-backed link and cache consumers check the same facts. | Run cold and warm source paths. Reject forged generators and inference variables. | 1, 3, 5 |
| D | Typed pre-lowering key uses and instantiations supply the restriction fixed point. Independent producer verification authenticates the uses and recomputes restrictions for checked Core and summaries. Calls, re-exports, and linking consume the verified positions. | Compare erased keys, filled candidates, recursive and local propagation, interface method arguments, and warm summary hashes. | 2, 6–7 |
| E | Effect Core's lexical type arguments supply the runtime instantiation context. The evaluator's ledger pays for substituted forms before retention. | Run symbolic trace expansion within a budget and require exhaustion under a short budget. | 8 |
| F | The delivery candidate advances through independent review, a frozen workspace gate, and authorized integration. | Run `cargo xtask verify`, check the specification against tested behavior, and record review and retention evidence. | 1–8 |

The implementation order is A with its Core and summary consumers from C,
then B, the remaining admission checks in C, D, and E. One local writer owns
the connected path. The source checker keeps unresolved equations; verified
Core and summaries accept closed index arguments. Each consumer charges its
own existing ledger. Generator identities retain the defining module across
import routes and keep their declaration visibility.

## Acceptance evidence

On 2026-12-05, `cargo xtask verify --reuse` passed all seven workspace stages
on the reviewed tree, with all stages executed. The run included 1,908 library
tests and 23 algebraic-index integration tests. The saved gate receipt is
`target/verification/run-1796446262541298967-3.json`, with SHA-256
`3683d7536afafd63c4d1664e3b08d2a8cbc140ecd5a91e8d9e32ee39f1bd9220`.
The receipt and its stage logs were checked against their recorded hashes.

After integration, the 23 source tests and 10 focused compiler and runtime
tests passed again. Additional source and debugger probes on the retained tree
covered the cases named below. Independent review of the retained evidence
found no remaining acceptance blocker. Task closure awaits PM confirmation.

| [CP-0044 criterion](../proposals/CP-0044-algebraic-index-checking.md#required-evidence) | Verified result on `main` |
| --- | --- |
| 1. Trace inference and identity | The opaque importer inferred `[Close]` for the unannotated binding and returned `17`. The same generator worked through an alias and re-export. Reverse order, a same-spelled foreign generator, and qualified or targeted lookup of a private event were rejected. A private-event value passed between public exports and returned `23`. [Source tests][source-tests] |
| 2. Dimensions, kinds, and keys | Cancellation and single-variable dimension inference passed. Incompatible dimensions and cross-kind uses reported `type.argument` and `kind.argument`. An unused `Plan(())` with an unresolved trace and no equation reported `type.ambiguous`. Tests also rejected indexed generic keys, the dependent argument of a determined interface, and a binder erased by cancellation. [Source tests][source-tests] |
| 3. Residual closure and work | A monomorphic split retained its residual, and an unused split prevented publication. A local `fn` wrapping `split(example(()))` failed with `type.index-unresolved` during generalization of the two trace variables. The source normalization test doubled a trace ten times and rejected a short budget. The independent Core test and the repeated-doubling probe below verified the Core exhaustion path. [Source normalization][normalization] · [Core tests][core-tests] |
| 4. Hole review and replay | Review selected and replayed `stripRead(full)`, returning `17`. It rejected `full` with expected `Plan<[Close]>` and found `Plan<[Read, Close]>`, and rejected a candidate containing an ambiguous split. In the authored-split variant, `suffix` replayed successfully and `stripRead(full)` left the authored residual unresolved. [Source tests][source-tests] |
| 5. Verified producer and independent Core | A warm build rechecked the caller against an opaque verified producer and returned `23`. Independent Core rejected forged generator identities and inference atoms. [Verified module tests][module-tests] · [Core tests][core-tests] |
| 6. Restriction propagation | Cold and warm calls accepted ordinary arguments and rejected indexed arguments through a forwarding wrapper. Restrictions propagated through a generalized local, the mutually recursive `forward` and `relay`, and the higher-kinded argument `F<E>` with `F = Box`. A body-only restriction changed the semantic hash, and independent admission rejected a missing restriction. Abstract method-local instantiation rejected the indexed value, and ordinary identity accepted it. [Source tests][source-tests] · [Verified module tests][module-tests] |
| 7. Pre-erasure authentication | The `Pass<E>` and `Pass<Unit>` producers lower to ordinary calls. Only `Pass<E>` restricts `E`. Producer admission rejected an altered or omitted inferred actual and an omitted deferred key from a filled hole. [Source tests][source-tests] · [Verified module tests][module-tests] |
| 8. Runtime work | Symbolic Effect Core forwarded repeated trace doublings and returned `42` with the normal ledger. A short evaluation ledger reported work exhaustion. [Runtime test][runtime-test] |

The additional Core probe called `double` twelve times on a one-event trace
and returned `42` at normal limits. In a separate debugger run, the independent
Core ledger was capped at 103,573 work units immediately before the final
2,048-to-4,096-atom substitution. The validator refused the growth charge
with 2,048 atoms retained and reported `core.validation.resource`. The cap
applied only to the independent Core validator.

[retained]: https://github.com/dikini/ash-lang/commit/2b6a97dcd738a33485a4ab0ba34af392c06072d1
[candidate]: https://github.com/dikini/ash-lang/commit/e17c723e1fb7aa656c983fb120d135aa2ef7b9e7
[source-tests]: ../../tests/algebraic_indices.rs
[module-tests]: ../../src/core/verified_module_tests.rs
[core-tests]: ../../src/core/validate.rs
[normalization]: ../../src/elaborate.rs
[runtime-test]: ../../src/eval/machine.rs
