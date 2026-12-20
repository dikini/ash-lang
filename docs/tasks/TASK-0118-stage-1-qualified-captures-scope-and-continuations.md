# TASK-0118: Stage-1 qualified captures, lexical Scope, usage, and continuation protocols

- ID: `TASK-0118`
- Status: done
- Related: [AD-0006](../decisions/AD-0006-front-end-semantic-boundaries.md),
  [AD-0007](../decisions/AD-0007-typed-core-dialects.md),
  [AD-0008](../decisions/AD-0008-explicit-evaluator-machine.md),
  [AD-0018](../decisions/AD-0018-standalone-llvm-builds.md),
  [AD-0023](../decisions/AD-0023-stage-0-baseline-and-cli-services.md),
  [AD-0024](../decisions/AD-0024-stage-1-workspace-layout-and-scaffolding.md),
  [TASK-0116](TASK-0116-stage-1-standalone-native-codegen-backend.md),
  [TASK-0117](TASK-0117-stage-1-self-hosting-bootstrap.md),
  [Stage-1 guide](../project/stage-1-guide.md)

> This task organizes work. It does not define Ash semantics.

## Dependencies

Follows [TASK-0117](TASK-0117-stage-1-self-hosting-bootstrap.md) (complete on
`main` at `9c15b276`; Stage-1 self-hosts `ash1 -> ash2 -> ash3` with bit-for-bit
convergence).

Normative language truth is defined exclusively by `spec/`:

- [Value usage permissions](../../spec/static-semantics.md#value-usage-permissions)
- [Qualified values and lexical authority](../../spec/static-semantics.md#qualified-values-and-lexical-authority)
- [Source foreign declarations](../../spec/static-semantics.md#source-foreign-declarations) (`foreign [linear|affine] type` and scoped/phase-contracted `foreign library` symbols)
- [Local interface-backed requests and handlers](../../spec/static-semantics.md#local-interface-backed-requests-and-handlers) and [Fixed effectful callable signatures](../../spec/static-semantics.md#fixed-effectful-callable-signatures)
- [Elaboration and validation boundary](../../spec/elaboration.md#validation-boundary)
- [Dynamic semantics](../../spec/dynamic-semantics.md) (fresh lexical `Scope` activation, consuming calls, native interpretation)

### Semantic scope clarification (read before coding)

In current Ash (`spec/README.md`, `spec/elaboration.md`, `spec/dynamic-semantics.md`),
**there are no separate Core or runtime `Prompt`, `Control`, `Capture`, or `Resume`
primitives**:

1. **Interface-backed CPS effects** (`effect ... handler<H, A> uses I<...>`,
   `perform`, `handle ... matching ... using [continuation] (runner) { ... }`,
   and fixed-effect `using (...) answering ...`) already exist in Stage-1
   (`TASK-0104`, `stage1/src/types/{elaborate,effect_handlers}.ash`) and lower
   via CPS into ordinary `CValLambda` / `CExprApp`.
2. **Retained continuation protocols** (one-shot `linear`, at-most-once `affine`,
   replayable unrestricted continuations, pending settlement wrappers, and
   coroutines as in `tests/fixtures/continuation-control/{modes,owned}*.ash`,
   `tests/fixtures/generic-capture/{pure_coroutine,coroutine,native}*.ash`, and
   `tests/fixtures/value-usage/scoped_*.ash`) are **ordinary functions and
   nominal carriers** checked by value-usage permissions, capture permission
   intersection, retained lexical support (`@ { ... }`, `support(A)`), full-type
   `Names` coverage, lexical `Scope` escape, and live-authority `state { ... }`
   contracts.
3. **Explicit exclusions** (do not implement):
   - No `Prompt`/`Control`/`Resume` Core nodes, runtime handler registries,
     stack-cloning multi-shot control, or cleanup on abnormal outcomes.
   - No instantiating unrestricted type parameters with restricted (`linear`/
     `affine`) types; no explicit qualifications in `impl` heads or
     prerequisites; no restricted globals, recursive bindings, or local
     `newtype`s.
   - No `Bytes` or canonical machine scalar slots on `Scope`-parameterized or
     phase-contracted `foreign library` symbols (only `Unit`, Address-like, flat
     Address-like argument tuples, and `Unit`/Address-like/pair-of-Address
     results).
   - No source `Scope` values, automatic destructors, or region/arena runtime
     replacement in `ash1_rt.c`.

## Current Stage-1 baseline and known gaps

Audit of `main` (`9c15b276`) against `spec/` and Stage-0 (`0.1.5`):

| Layer | Already present in Stage-1 | Concrete gaps and bugs to fix |
| --- | --- | --- |
| **Stage-0 host** (`src/syntax_resource.rs`) | `SYNTAX_WORK_LIMIT = 1_500_000` (`ash 0.1.5`). | `stage1/Ash.toml` (33,980 lines) sits within ~35 lines of `1_500_000` (`TASK-0117` Discoveries). Adding `TASK-0118` (~1,500–2,500 lines) will immediately fail cold Stage-0 `ash check`/`build.sh` unless bumped first (Phase 0). |
| **Lex / Parse** (`stage1/src/{lex,parse}/`) | `parser.ash` already parses `linear`/`affine` on nominals, `foreign type`, and `QualifiedType`; `@ { ... }` / `support(A)`; `state { S: P1 -> P2 }`; `scope<S> { ... }`; `effect`/`perform`/`handle`/`using continuation`/`using (...) answering ...`. | Verify parser parity on `tests/fixtures/{value-usage,generic-capture,continuation-control}/` (already covered by `767/767` `ash-diff compare parse`). |
| **Surface AST & projection** (`stage1/src/surface/`) | `KindScope`, `SupportBound`, `AuthorityStep`, `TypeUsage`, `TypeSupport`, `TypeAuthority`, `ExprScope`, `DeclForeignAbstract`, `is_cont` on `ExprEffectHandler`. | 1. `TypeUsage(TypeExpr, ByteSpan)` and `cst_util.ash:485` collapse `linear` vs `affine` into a bare span.<br>2. `DeclType`, `DeclNewtype`, `DeclForeignAbstract` drop `linear`/`affine`.<br>3. `DeclForeignAbstract` (`ast.ash:322`, `project.ash:652`) drops `: TypeExpr`.<br>4. **Bug** (`project_type.ash:271–289`): `project_qualified_type` never inspects `ScopeSupport` children inside `C.QualifiedType`, silently dropping `@ { ... }`.<br>5. **Bug** (`project_type.ash:443–457`): `project_authority_steps_acc` picks `first`/`second` of `collect_upper_tokens`, which includes the scope name `E` in `E : S1 -> S2`, shifting `S1`/`S2` and dropping `S2`.<br>6. `project_operational_hdr` (`project.ash:525–546`) drops `AuthorityContract`. |
| **Resolution** (`stage1/src/resolve/`) | `RKindScope`, `ResolvedSupportBound`, `RExprScope`, `RDeclForeignAbstract`, `resolve_scope_expr`. | 1. `resolve_type.ash:258,260` erase `TypeUsage` and `TypeAuthority`.<br>2. **Bug** (`resolve_type.ash:651–665`): `resolve_support_bounds` silently drops `R.RefTypeVar` (so `S : Scope` parameters cannot appear in `@ {S}`), skips `RKindScope` checks, and skips `support(A)` validation.<br>3. `collect_free_type_vars` (`resolve_type.ash:158–160`) does not walk `SupportBound`/`AuthorityStep`.<br>4. `NominalExport` (`ids.ash:108`) omits usage, support template, and foreign-abstract metadata.<br>5. `resolve_fixed_handler_type` (`resolve_type.ash:53–75`) has a temporary shortcut rejecting any `TypeUsage` in fixed handler types. |
| **Types & Elaboration** (`stage1/src/types/`) | `TySupport`, `env_push_scope`, `ty_mentions_scope` in `synth_scope`, `effect_handlers.ash` CPS lowering (`is_cont` supported), `all_scope_params` (unused in `foreign.ash:198`). | 1. No `ValueUsage`, `ScopeAtom`, `ScopePhase`, `AuthorityContract`, `TyQualified`, or outer value-restriction.<br>2. **Bug** (`unify.ash:877`): `subst_tv_ty` leaves `TySupport` bounds unsubstituted.<br>3. `unify_support` (`unify.ash:761`) compares raw ordered lists without canonical set equality or `support(A)` expansion.<br>4. **Bug** (`elaborate.ash:1972`): `cps_scope` omits `ty_mentions_scope` escape checking.<br>5. `module_check.ash:707` unconditionally rejects `RDeclForeignAbstract`; `foreign.ash:255` unconditionally rejects scoped `foreign library` symbols.<br>6. No `OpNativeInterpret` local scope discharge for scoped native calls inside `scope<S>`.<br>7. Zero usage/linearity/affinity, capture intersection, `NamesFootprint`, or `state` live-authority checking. |
| **Core & Validator** (`stage1/src/core/`) | `CExprScope`, `OpForeignRequest`, `CoreForeignSymbol`. | 1. No `CoreNominalMeta`, no `OpNativeInterpret`, no `Scope` actuals on `OpForeignRequest`, no `Scope` params/`AuthorityContract` on `CoreForeignSymbol`.<br>2. `validate.ash:704` skips `CExprScope` escape checks; `valid_symbol_slots` (`validate.ash:521`) hardcodes `has_scopes = false` and `foreign_abstracts = Nil`.<br>3. No independent validation of usage demand, capture permissions, `NamesFootprint`, or live-authority `PhaseContext`. |
| **Eval** (`stage1/src/eval/`) | `FrameScopeExit` (no-op), CPS closures execute as `VClosure`. | 1. `CExprScope` does not allocate a fresh lexical activation ID on `Machine`.<br>2. `format.ash` must unwrap `TyQualified` to print unqualified nominal/shape types.<br>3. `OpNativeInterpret` needs explicit handling in `machine.ash`. |
| **Emit & Native RT** (`stage1/src/emit/`, `stage1/native/`) | `CExprScope` erased, `OpForeignRequest` lowers scalar/`Address`/`Bytes`/void C calls, `is_tail` propagation. | 1. Missing `AbiAddrPair` (`{ ptr, ptr }`) return marshaling for `(Authority<S>, View<S>)` / `(Authority<S>, F.Address)` (`AshScopePair` in `scoped-native-resource.h`).<br>2. `classify_foreign_ty`, `foreign_arg_tys`, `unbox_foreign_args`, and `lower_foreign` must unwrap `TyQualified` and erase `OpNativeInterpret`. |

## Boundary map (connected delivery)

Production vertical slice: a multi-module Ash program declaring `foreign linear type`,
`Scope`-parameterized `foreign library` symbols with `state { ... }` contracts,
`opaque linear type` wrappers holding qualified `linear (...) @ {S}` continuations
and generic `support(A)` views, and `scope<S> { ... }` blocks — checked with
`ash1 check --deny-assumed`, evaluated (or rejected with matching reason codes)
via `ash1 run`, and compiled/linked against C native libraries via `ash1 build --native-lib`.

| Crossed boundary | Producer → Consumer | Data / evidence transferred | Failure behavior & reason codes | Production check |
| --- | --- | --- | --- | --- |
| Surface → Resolve | `surface/project*.ash` → `resolve/{resolve,resolve_type}.ash` | `UsageQualifier`, `TypeQualified`, `SupportBound`, `AuthorityStep`, `DeclForeignAbstract` rep | No recovery nodes cross; projection preserves exact spans | Pure `surface_projection.ash` + new qualified projection cases |
| Resolve → Module Summary / Types | `resolve/*.ash` → `types/{module_check,elaborate,foreign}.ash` | `RUsage`, `ResolvedSupportBound` (nominal or `Scope` var or `Type` param), `ResolvedAuthorityContract`, `NominalExport` usage/support/foreign rep | `resolve.unknown-type`, `resolve.type-kind`, `foreign.contract` | Pure `resolve_qualified.ash` + cross-module summary tests |
| Types → Core Fragment | `types/{elaborate,module_check,foreign}.ash` → `core/{core,qualified,validate}.ash` | Typed Core with `TyQualified`, `TyFun(..., AuthorityContract)`, `CoreNominalMeta`, `CoreForeignSymbol` (scope params + authority), `OpForeignRequest` (actuals), `OpNativeInterpret` | `type.value-usage`, `type.scope-escape`, `type.mismatch`, `foreign.contract` | Module check runs shared `core/qualified.ash` before publication |
| Core Link → Independent Validator | `core/link.ash` → `core/{validate,qualified}.ash` | Linked `CoreProgram` (`CoreNominalMeta`, `CoreForeignSymbol`, `CoreGlobal`) | `core.validation.node-type`, `core.validation.scope`, `core.validation.registry` | Tampered/synthetic Core tests prove validator reconstructs captures & demand |
| Validated Core → Eval | `core/validate.ash` → `eval/{machine,frame,format}.ash` | Validated `CoreProgram` | `runtime.unsupported-effect` on unlinked native ops; fresh `Scope` activation IDs | `ash1 run` differential parity on pure `value-usage`, `generic-capture`, `continuation-control/modes` |
| Validated Core → Standalone Emit | `core/validate.ash` → `emit/{ir,lower,driver}.ash` + `clang` + `ash1_rt.c` | Validated `CoreProgram` + `--native-lib` C archives | C-ABI `{ ptr, ptr }` pair return unboxing, `Address`-erasing `foreign type`, `OpNativeInterpret` erasure | `ash1 build --native-lib` executes `scoped_entry.ash`, `generic-capture/native_entry.ash`, `continuation-control/owned_entry.ash` (plus `descend 520`) matching Stage-0 stdout & exit code |

## Plan

Execute in seven ordered phases (`Phase 0`–`Phase 6`). Verify each phase gate
before advancing. Keep all new `.ash` code compliant with `--deny-assumed` and
the [implementation guardrails](#implementation-guardrails-for-dev-agents).

### Phase 0: Raise Stage-0 `SYNTAX_WORK_LIMIT` (`0.1.6`)

Follow the exact precedent of commit `66368eb4` (which bumped Stage-0 to `0.1.3`
to raise `INTERFACE_CONSTRAINT_WORK_LIMIT` for Stage-1):

1. In [src/syntax_resource.rs](../../src/syntax_resource.rs#L7), raise
   `SYNTAX_WORK_LIMIT` from `1_500_000` to `8_000_000` (sufficient headroom for
   `TASK-0118` through `TASK-0121`).
2. Bump package version from `0.1.5` to `0.1.6` in [Cargo.toml](../../Cargo.toml)
   (and update `Cargo.lock` via Cargo). Leave `tests/diagnostic_input.rs:408`
   and `src/message.rs:1371` intact unless any Rust test asserts the old limit.
3. Run `cargo test syntax_resource` and `cargo xtask install-stage0`, then verify
   `ash --version` (`0.1.6`), `ash doctor`, `ash check --manifest stage1/Ash.toml --deny-assumed`,
   and `./stage1/scripts/build.sh`.

### Phase 1: Surface AST and projection fixes (`stage1/src/surface/`)

1. In [stage1/src/surface/ast.ash](../../stage1/src/surface/ast.ash):
   - Add `pub type UsageQualifier = UsageUnrestricted | UsageAffine | UsageLinear`.
   - Update `TypeUsage(UsageQualifier, TypeExpr, ByteSpan)` (replacing the
     span-only variant).
   - Add `UsageQualifier` to `DeclType`, `DeclNewtype`, and `DeclForeignAbstract`.
   - Add `TypeExpr` (representation type) to `DeclForeignAbstract`:
     `DeclForeignAbstract(Visibility, UsageQualifier, SpannedName, List<TypeParam>, TypeExpr, ByteSpan)`.
2. In [stage1/src/surface/cst_util.ash](../../stage1/src/surface/cst_util.ash):
   - Replace/supplement `usage_qualifier_span` (L485) with a helper returning
     `Option<(UsageQualifier, ByteSpan)>` distinguishing `"linear"` vs `"affine"`.
3. In [stage1/src/surface/project_type.ash](../../stage1/src/surface/project_type.ash):
   - Fix `project_qualified_type` (L271–289): inspect BOTH usage modifier AND
     any `C.ScopeSupport` child inside `C.QualifiedType`, wrapping `TypeSupport`
     and `TypeUsage` in exact source order so `linear (A -> B) @ {S}` and
     `T @ {S}` retain both qualifiers.
   - Fix `project_authority_steps_acc` (L443–457): extract the two phase
     identifiers from tokens **after** the `:` (`Colon`) token (specifically
     before and after `->` / `Arrow`), not `first`/`second` of all
     `UpperIdentifier` tokens in the step.
4. In [stage1/src/surface/project.ash](../../stage1/src/surface/project.ash):
   - Project `UsageQualifier` in `project_type_decl` (L289), `project_newtype_decl`
     (L337), and `project_foreign_abstract` (L652).
   - Project the `: TypeExpr` child in `project_foreign_abstract`.
   - Wrap `AuthorityContract` children in `project_operational_hdr` (L525–546).
5. **Phase 1 verify**: Update existing callers of `DeclType`/`DeclNewtype`/
   `DeclForeignAbstract`/`TypeUsage`, add focused projection assertions to
   `stage1/tests/surface_projection.ash` covering `linear`/`affine`, `@ {S}`,
   `support(A)`, `state { S: Unissued -> Live }`, `M.S: Live -> Closed`, and
   `foreign linear type Authority<S: Scope> : F.Address @ {S}`, then run
   `ash test --manifest stage1/Ash.toml --deny-assumed stage1/tests/surface_projection.ash`.

### Phase 2: Name resolution and module summaries (`stage1/src/resolve/`)

1. In [stage1/src/resolve/ids.ash](../../stage1/src/resolve/ids.ash):
   - Add `NominalUsage` (or reuse `A.UsageQualifier`) and `is_foreign_abstract: Bool`
     metadata on `NominalExport` (or a parallel `NominalQualExport` list on
     `ModuleSummary` to keep `NominalExport` churn minimal).
2. In [stage1/src/resolve/resolved.ash](../../stage1/src/resolve/resolved.ash):
   - Extend `ResolvedSupportBound` with `RSupportScopeVar(TypeVariableId, ByteSpan)`
     alongside `RSupportScope(NominalId, ByteSpan)` and
     `RSupportProjection(TypeVariableId, ByteSpan)`.
   - Add `ResolvedScopePhase` (`RPhaseUnissued | RPhaseLive | RPhaseClosed`),
     `ResolvedScopeRef` (`RScopeNominal(NominalId) | RScopeVar(TypeVariableId)`),
     and `ResolvedAuthorityStep(ResolvedScopeRef, ResolvedScopePhase, ResolvedScopePhase, ByteSpan)`.
   - Add `RTypeUsage(A.UsageQualifier, ResolvedType, ByteSpan)` and
     `RTypeAuthority(List<ResolvedAuthorityStep>, ResolvedType, ByteSpan)` (or
     attach `List<ResolvedAuthorityStep>` to `RTypeFunction`).
   - Carry `A.UsageQualifier` on `RDeclType`, `RDeclNewtype`, `RDeclForeignAbstract`,
     and `ResolvedType` representation on `RDeclForeignAbstract`.
   - Carry `List<ResolvedTypeVariable>` (`Scope` params) and
     `List<ResolvedAuthorityStep>` on resolved foreign library symbols.
3. In [stage1/src/resolve/resolve_type.ash](../../stage1/src/resolve/resolve_type.ash)
   and [stage1/src/resolve/resolve.ash](../../stage1/src/resolve/resolve.ash):
   - Preserve `RTypeUsage` and resolve `TypeAuthority` steps (`Unissued`/`Live`/
     `Closed`; reject unknown phase names or non-`Scope` references with
     `resolve.type-kind` / `resolve.unknown-type`).
   - Fix `resolve_support_bounds` (L651–665):
     - Resolve `A.SupportScope(ref, sp)` to `RSupportScope(nid, sp)` when `nid`
       has `RKindScope`, OR `RSupportScopeVar(tvid, sp)` when `tvid` has
       `RKindScope`; reject non-`Scope` heads with `resolve.type-kind`.
     - Validate `A.SupportProjection(SpannedName(name, sp), _)` names an
       unqualified already-bound `TypeVariableId` of kind `RKindType` (not a
       nominal, `Scope`, `EffectRow`, or higher-kinded parameter).
   - Traverse `SupportBound` and `AuthorityStep` inside `collect_free_type_vars`
     (L158–160) so free `Scope` or `Type` variables in `@ { ... }` / `state { ... }`
     are discovered consistently (respecting `spec/static-semantics.md`: omitted
     global binder lists only discover `Type` and `EffectRow`; undeclared `Scope`
     variables reject as `resolve.unknown-type`).
   - Resolve `RDeclForeignAbstract` representation type and usage modifier
     (confirming zero constructors are exported or bound in its defining module).
   - Resolve `foreign library` symbol `Scope` type parameters (rejecting non-`Scope`
     symbol parameters with `foreign.contract` / `resolve.type-kind`) and
     `state { ... }` authority contracts.
   - Retain `resolve_fixed_handler_type` check only until Phase 4 replaces it
     with real usage/impl-head validation (remove the temporary shortcut in Phase 4).
4. **Phase 2 verify**: Add pure resolution tests (positive & negative for
   `linear`/`affine`, `@ {S}` with both lexical `scope<S>` and formal `S: Scope`,
   `support(A)` kind checks, `state { S: Live -> Closed }`, `foreign linear type`
   constructor absence) and run `ash test --manifest stage1/Ash.toml --deny-assumed stage1/tests/resolve_scopes.ash stage1/tests/resolve_blocks.ash stage1/tests/resolve_diagnostics.ash`.

### Phase 3: Qualification algebra, unification, `foreign type`, and scoped elaboration (`stage1/src/types/`)

1. **Qualification algebra module** (`stage1/src/types/qual.ash` + [stage1/src/types/ty.ash](../../stage1/src/types/ty.ash)):
   - Define `ValueUsage` (`UUnrestricted | UAffine | ULinear`) with total
     `match`-defined `usage_allows_drop`, `usage_allows_copy`, `usage_intersect`,
     `usage_le` (`UUnrestricted <= UAffine <= ULinear`, i.e., `a` has at least
     all permissions of `b`).
   - Define `ScopePhase` (`PhaseUnissued | PhaseLive | PhaseClosed`) with total
     `phase_le` (`Unissued <= Live <= Closed`).
   - Encode **compile-time `law`/`prove` obligations** (discharged under
     `--deny-assumed`, zero `unsafe assume`):
     - `usage_intersect` commutativity, associativity, idempotence, and
       `UUnrestricted` identity / `ULinear` absorption.
     - `phase_le` reflexivity, antisymmetry, and transitivity.
   - Define `ScopeAtom` (`ScopeNominal(ID.NominalId) | ScopeVar(ID.TypeVariableId) | ScopeMeta(Int)`),
     `SupportAtom` (`SupScope(ScopeAtom) | SupTypeParam(ID.TypeVariableId) | SupEvidence(Int)`),
     `AuthorityStep(ScopeAtom, ScopePhase, ScopePhase)`, and
     `AuthorityContract(List<AuthorityStep>, List<(ScopeAtom, ScopeAtom)>)`
     (canonical sorted/deduped steps and apartness pairs).
   - Update `Ty` in `ty.ash`:
     - Replace `TySupport(List<SupportBoundTy>, Ty)` with
       `TyQualified(Ty, ValueUsage, List<SupportAtom>)` (normalize nested
       qualifications and strip redundant `TyQualified(t, UUnrestricted, Nil)`
       via one canonical constructor `mk_qualified`).
     - Extend `TyFun(Ty, Ty, EffectRowTy, AuthorityContract)` (keep `ty_fun_pure`
       defaulting to `empty_authority ()` to minimize call-site noise).
     - Add `unqualify_ty : Ty -> Ty` helper for shape inspection.
2. **Type environment & nominal qualification metadata** ([stage1/src/types/env.ash](../../stage1/src/types/env.ash), [stage1/src/types/module_check.ash](../../stage1/src/types/module_check.ash)):
   - Extend `NominalInfo` (and cross-module `CheckedModuleExport`) with:
     - `usage: ValueUsage`
     - `support_template: List<SupportAtom>` (computed from constructor fields /
       newtype rep / `foreign type` rep, surviving `opaque` imports!)
     - `is_foreign_abstract: Bool` and `foreign_rep: Option<Ty>`
   - Enforce declaration-level rules during `module_check.ash`:
     - Every constructor payload and `newtype` representation must support all
       permissions promised by its nominal declaration (`type.value-usage`).
     - Reject restricted (`linear`/`affine`) local `newtype`, restricted globals,
       and restricted recursive bindings (`type.value-usage`).
     - Reject explicit qualifications (`linear`/`affine`/`@ { ... }`) in `impl`
       heads or prerequisite constraints (`type.value-usage`).
     - Check `foreign [linear|affine] type` declarations (remove the
       unconditional rejection at `module_check.ash:707–710`): admit direct
       primitive or canonical `@builtin.foreign.Address` representations under
       supported `Type`/`Scope` parameters and qualifications; verify no Ash
       constructors exist.
3. **Unification, substitution, and outer value-restriction** ([stage1/src/types/unify.ash](../../stage1/src/types/unify.ash)):
   - Implement canonical `ScopeSupport` set equality and `AuthorityContract`
     equality (comparing steps and apartness; empty effect row does NOT erase a
     nonempty `AuthorityContract`).
   - Support `ScopeMeta(Int)` unification and zonking (reject unresolved
     `ScopeMeta` before module publication).
   - Fix `subst_tv_ty` (L877):
     - Substitute `ScopeVar(tv)` in `SupportAtom` and `AuthorityContract` (when
       actual is `TyNominal(sid, Nil)` or `TyVar(tv2)` or `TyMeta(m)` of kind
       `Scope`).
     - Expand `SupTypeParam(tv)` by computing the authenticated retained support
       of the actual `Ty` (via `retained_support_of_ty` using `NominalInfo`
       support templates and tuple/qualified recursion); preserve `SupTypeParam`
       for still-generic `Type` actuals; reject cyclic or unresolved deferred
       projections before publication (`type.value-usage`).
   - Enforce **unrestricted type-parameter instantiation**: unifying or
     instantiating an ordinary `Type` parameter with a restricted (`Affine`/
     `Linear`) nominal or tuple rejects with `type.value-usage`.
   - Implement `safe_value_restriction(actual, expected)`:
     - Permitted ONLY at an outer qualified-value boundary (expression checked
       against an expected type, e.g., `let affine_view : affine View<S> = first_view`,
       `let action : linear (...) @ {S} = fn(ready) { ... }`).
     - Allows dropping permissions (`UUnrestricted -> UAffine -> ULinear`) and
       widening retained support (`actual_support ⊆ expected_support`).
     - Keeps underlying shape, nested qualifications, effect row, and
       `AuthorityContract` invariant.
4. **Scoped foreign symbols & `scope<S>` elaboration** ([stage1/src/types/foreign.ash](../../stage1/src/types/foreign.ash), [stage1/src/types/elaborate.ash](../../stage1/src/types/elaborate.ash)):
   - In `foreign.ash`:
     - Remove the unconditional `tvs != Nil` rejection (`foreign.ash:255–258`).
     - Wire up existing `all_scope_params` (`foreign.ash:198`) and pass the
       module's checked `foreign_abstracts` list into `is_valid_foreign_domain`
       and `is_valid_foreign_result` (rejecting `Bytes` and machine scalars
       whenever `tvs != Nil` or `authority != empty_authority ()`, requiring a
       bare outer function arrow, and requiring native `foreign type` slots to
       erase directly to `@builtin.foreign.Address` with `Scope`-only indices).
     - Record `Scope` params and `AuthorityContract` on `CoreForeignSymbol` and
       preserve them on the generated `callable` wrapper scheme (including
       first-class use and cross-module imports).
   - In `elaborate.ash`:
     - **Scoped native discharge**: in `synth_scope` (L711) and `cps_scope`
       (L1972), match Stage-0 `src/elaborate/scoped_native.rs`: identify exact
       foreign symbol requirements in the body's effect row parameterized by the
       local `Scope` nominal `sid`, subtract them from the outward effect row,
       and wrap the body in `CExprOp(OpNativeInterpret(discharged_effects, body), ...)`
       inside `CExprScope(sid, ...)`.
     - Fix `cps_scope` (L1972–1978) to enforce `ty_mentions_scope` escape
       checking (matching `synth_scope`).
     - Support constructor patterns whose projected payload needs its actual
       type from the expected pattern/parameter type (`spec/elaboration.md`
       L119–130).
     - Preserve qualified expected types when checking lambdas (`check_lambda`)
       and `let` initializers so `safe_value_restriction` applies cleanly at the
       outer boundary.
5. **Phase 3 verify**: Add pure tests covering `qual.ash` `law`/`prove`
   obligations, `subst_tv_ty` `support(A)` expansion, `safe_value_restriction`,
   restricted type-param rejection, `foreign linear type`, and scoped
   `foreign library` checking; verify `ash check --manifest stage1/Ash.toml --deny-assumed`.

### Phase 4: Shared Core-level usage, qualified capture `Names`, live authority checker, and independent Core validation (`stage1/src/core/`)

Design note (simplicity & zero duplication): implement **one** pure Core-level
analyzer in `stage1/src/core/qualified.ash` (matching Stage-0's
`src/core/{usage,authority,qualified}.rs`) and call it from **both**:
- `stage1/src/types/module_check.ash` before publishing each module fragment
  (mapping errors to `type.value-usage` / `type.scope-escape`), and
- `stage1/src/core/validate.ash` on the linked `CoreProgram` (mapping errors to
  `core.validation.node-type` / `core.validation.scope` / `core.validation.registry`).

This guarantees independent Core validation reconstructs captures, demand,
`NamesFootprint`, and `PhaseContext` from the Core graph rather than trusting
source annotations.

1. **Core IR extensions** ([stage1/src/core/core.ash](../../stage1/src/core/core.ash),
   [stage1/src/core/transform.ash](../../stage1/src/core/transform.ash),
   [stage1/src/core/link.ash](../../stage1/src/core/link.ash)):
   - Add `OpNativeInterpret(List<ID.EffectId>, CoreExpr)` to `CoreOpFamily`
     (AD-0007 operation-family boundary — no changes to unrelated pure nodes).
   - Extend `OpForeignRequest` to carry instantiated `List<T.Ty>` type/scope
     actuals (`OpForeignRequest(ID.EffectId, List<T.Ty>, ID.OperationId, CoreExpr)`).
   - Extend `CoreForeignSymbol` with `List<ID.TypeVarRecord>` (`Scope` params)
     and `T.AuthorityContract`.
   - Add `CoreNominalMeta(ID.NominalId, T.ValueUsage, List<ID.TypeVarRecord>, List<T.SupportAtom>, Option<T.Ty>)`
     to `CoreModuleFragment` and `CoreProgram` (linked in `link.ash`).
2. **Core-level qualified, usage, and authority checker** (`stage1/src/core/qualified.ash`):
   - **Demand / value-usage checking (`family value-use`)**:
     - Track per-binder demand `[low, high]` saturated at `2` across every
       `CoreExpr` node (`U-Sequence`, `U-Alternative`, `U-Binding`).
     - Linear bindings require `[1, 1]` (no omission, no wildcard `_` discard,
       no duplication); affine bindings require `high <= 1` (omission allowed,
       no duplication).
     - Matching consumes the wrapper and checks pattern-bound fields under their
       own types.
     - Introducing a `CValLambda` transfers each restricted free capture once
       into the closure; check the latent body separately under its own declared
       `AuthorityContract` and argument/capture permissions (so a closed
       reusable function can consume a fresh linear argument per call).
     - Forbid restricted captures inside polymorphic abstractions, recursive
       closures (`CExprLetRec`), or interface evidence.
     - Compute inferred closure permission by `usage_intersect` of all actual
       captured values/evidence and verify it satisfies the closure's declared
       `TyQualified` permission (outer tightening allowed; weakening/omission/
       duplication rejected) and retained support (`actual_support ⊆ declared_support`).
   - **Generic capture `NamesFootprint`**:
     - Collect all free `Scope` nominals/variables, type parameters, and row
       parameters occurring in captured value types, selected evidence, and the
       closure body's types/rows/contracts (excluding binders local to the
       closure).
     - Require every such free parameter/scope to appear as a **full type
       occurrence** in the stored callable type (`exposed_names`, explicitly
       **excluding** `SupTypeParam(A)` in `@ { support(A) }` because
       substituting `A` can introduce latent `Scope` names absent from
       `support(A)`). Reject hidden generic/scope captures with
       `type.value-usage` / `core.validation.node-type`.
   - **Live-authority `PhaseContext` and framing**:
     - Maintain `PhaseContext(phases: List<(ScopeAtom, ScopePhase)>, apart: List<(ScopeAtom, ScopeAtom)>)`,
       live held-frame support (`held`), mandatory linear support (`mandatory`),
       and symbolic `support(A)` validity premises (`symbols`).
     - **Callable entry**: initialize `PhaseContext` from the callable's
       declared `AuthorityContract` (verify bounded formation: every changing
       `Scope` is apart from every other `Scope` named in domain, result, rows,
       selected evidence, retained support, and free code metadata; reject
       unknown projections where apartness is required).
     - **Fresh `scope<S>` (`CExprScope`)**: open `S` in `PhaseUnissued`, apart
       from all ambient scopes. On exit (`EndScope`), require `S` in
       `PhaseUnissued` or `PhaseClosed` (reject `PhaseLive`!) and forbid `S`
       from appearing in outgoing result/row/held/mandatory `Names`; preserve
       outer phase changes.
     - **Liveness on use**: every read, move, projection, capture, argument
       transfer, constructor packing, invocation, or return of a supported value
       requires its concrete support to be `PhaseLive` (or covered by a current
       symbolic premise in `symbols`).
     - **Held-frame protection**: during strict evaluation (`CExprApp` callee
       while evaluating argument, `CExprTuple` earlier elements while evaluating
       later elements), keep already-evaluated values in `held` so an argument
       cannot close a scope required by the pending callee or tuple sibling.
     - **Call transition & early close / snapshot-after-close**:
       - Look up callee's `AuthorityContract` (from `TyFun` or instantiated
         `OpForeignRequest` via `CoreForeignSymbol`).
       - Verify preconditions and required apartness, verify all `held` and
         `mandatory` scopes remain `PhaseLive` and apart from any changing
         scope, advance phases monotonically (`Unissued -> Live -> Closed`), and
         clear `symbols` on any phase-changing transition.
       - Accept declared call results whose concrete support is `PhaseLive`
         (bare/unscoped data such as `F.Address`, `Int`, `Bool`, `Unit` carry
         empty support and therefore survive subsequent `close` and `EndScope`).
       - **Snapshot-after-close rejection**: every invocation of a closure
         rechecks its stored `@ { ... }` support against the **current**
         `PhaseContext`; creation-time validity does NOT revive a `Closed`
         scope. Unused unrestricted values may remain inert after close.
     - **Match arms (`CExprMatch`)**: check all arms from the same entry state;
       require equal outgoing phases across arms and intersect apartness and
       symbolic premises.
     - **Normal return**: verify final `PhaseContext` satisfies the callable's
       declared postconditions and does not leave an undeclared phase change.
3. **Independent Core validator updates** ([stage1/src/core/validate.ash](../../stage1/src/core/validate.ash)):
   - Invoke `core/qualified.ash` on every `CoreGlobal` in `validate_program`.
   - Validate `CExprScope` lexical containment (no use of `sid` outside its
     `CExprScope`) and non-escape of `sid` in result type/row.
   - Validate `OpNativeInterpret` and pass real `has_scopes` / `foreign_abstracts`
     (from `CoreNominalMeta` and `CoreForeignSymbol`) into `valid_symbol_slots`
     (removing the hardcoded `false` / `Nil` at `validate.ash:521–531`).
   - Validate `CoreNominalMeta` declaration correspondence (constructor fields
     respect nominal permissions; foreign abstracts have zero constructors and
     admitted representations).
4. **Remove temporary fixed-handler shortcut**:
   - Remove the hardcoded `resolve_fixed_handler_type` rejection at
     [stage1/src/resolve/resolve_type.ash](../../stage1/src/resolve/resolve_type.ash#L53-L75)
     and confirm `tests/fixtures/interface-effects/coalesced_restricted.ash` is
     now rejected with `type.value-usage` by the real usage / `impl`-head
     checker.
5. **Phase 4 verify**:
   - Add pure unit & property tests (`stage1/tests/types_qualified.ash`,
     `stage1/tests/core_qualified_validation.ash`, plus seeded property tests for
     usage demand and phase-context monotonicity).
   - Verify `tests/fixtures/interface-effects/coalesced_restricted.ash` and all
     26 cases in `stage1/scripts/test_effects.py` still pass.

### Phase 5: Evaluator fresh `Scope` activation and standalone native lowering (`stage1/src/eval/`, `stage1/src/emit/`)

1. **Evaluator** ([stage1/src/eval/frame.ash](../../stage1/src/eval/frame.ash),
   [stage1/src/eval/machine.ash](../../stage1/src/eval/machine.ash),
   [stage1/src/eval/format.ash](../../stage1/src/eval/format.ash)):
   - Add a monotonic `next_scope_activation: Int` counter and active lexical
     scope map `List<(ID.NominalId, Int)>` to machine state (`machine.ash`),
     pushing a fresh activation on `CExprScope(sid, ...)` and restoring the
     previous binding on `FrameScopeExit(sid, prev, span)` (`spec/dynamic-semantics.md`
     L39–44). No heap allocation or source `Scope` value is added.
   - Handle `CExprOp(OpNativeInterpret(_, body), _, _)` in `machine.ash` by
     evaluating `body` (ordinary `OpForeignRequest` in pure interpreter mode
     continues returning structured `runtime.unsupported-effect` without a
     linked native host).
   - In `format.ash`, unwrap `TyQualified(inner, _, _)` when formatting observed
     result types so output matches Stage-0 (`<value> : <UnqualifiedType>`).
2. **Standalone native LLVM IR backend** ([stage1/src/emit/ir.ash](../../stage1/src/emit/ir.ash),
   [stage1/src/emit/lower.ash](../../stage1/src/emit/lower.ash)):
   - In `ir.ash`:
     - Add `AbiAddrPair` to `CAbiTy` (`abi_ty_llvm AbiAddrPair = "{ ptr, ptr }"`),
       updating the `law`/`prove` obligations in `ir.ash` so they still pass
       under `--deny-assumed`.
     - Update `classify_foreign_ty` (L82–94) to unwrap `T.TyQualified(inner, _, _)`
       first, and when `is_ret == true`, map `T.TyTuple(Cons(_, Cons(_, Nil)))`
       (2-tuple of Address-like slots) to `AbiAddrPair`.
   - In `lower.ash`:
     - Unwrap `T.TyQualified` in `foreign_arg_tys`, `unbox_foreign_args`,
       `lower_foreign`, and constructor/newtype metadata helpers.
     - In `box_foreign_ret`, handle `AbiAddrPair`:
       - `extractvalue { ptr, ptr } %rr, 0` and `1`
       - box both pointers via `call ptr @ash_rt_addr(ptr ...)`
       - allocate and populate a 2-tuple via `call ptr @ash_rt_tuple_new(i64 2)`
         + `ash_rt_tuple_set` (indices `0` and `1`).
     - In `lower_expr` (L568–571): erase `CExprOp(C.OpNativeInterpret(_, body), _, _)`
       directly to `lower_expr((body, lenv, is_tail, st))` (matching `CExprScope`
       erasure and Stage-0 `src/build/stage0/lower/expression.rs:360-367`).
     - Match `OpForeignRequest(eid, _, _, arg)` (ignoring erased `Scope` actuals
       at codegen time).
   - Verify `stage1/native/ash1_rt.c` requires no new runtime tags or GC changes
     (existing `ash_rt_addr` + `ash_rt_tuple_new` + `ash_rt_tuple_set` suffice;
     compile-check with `clang-21 -std=c11 -O2 -Wall -Wextra -Werror -c`).
3. **Phase 5 verify**:
   - Extend `stage1/tests/emit_llvm.ash` with a unit test asserting `{ ptr, ptr }`
     declaration and `extractvalue` emission for an `AshScopePair`-returning
     scoped foreign symbol.
   - Build `stage1/build/ash1` via `./stage1/scripts/build.sh` and manually compile
     & run `tests/fixtures/value-usage/scoped_entry.ash` linked against
     `tests/fixtures/value-usage/scoped-native-resource.c`, verifying exact
     stdout `21 : Int` and exit code `0`.

### Phase 6: Differential parity suite, bootstrap convergence, and final gates

1. **Pure Stage-1 test entries** (register in `stage1/Ash.toml` and
   `stage1/tests/expected_true.json`):
   - `stage1/tests/types_qualified.ash` (usage lattice `law`/`prove`, linear/
     affine demand, capture intersection, outer value-restriction, `support(A)`,
     `NamesFootprint`, `state` contracts, apartness, early close, snapshot-after-
     close rejection, `foreign linear type`, scoped foreign symbols).
   - `stage1/tests/core_qualified_validation.ash` (independent Core validator
     rejecting tampered capture permissions, dropped linear bindings, leaked
     `CExprScope`, hidden `NamesFootprint`, and invalid `PhaseContext`
     transitions).
   - `stage1/tests/props_qualified.ash` (seeded pure-Ash property tests over
     demand composition `U-Sequence`/`U-Alternative` and `PhaseContext`
     monotonicity/join invariants).
2. **Differential & native parity script** (`stage1/scripts/test_qualified_parity.py`,
   parametrized by `ASH1_BIN` and recording via `resource_accounting.py`):
   - Compare Stage-0 (`ash` / `ash-diff`) vs Stage-1 (`ash1` and direct `ash2`)
     on:
     - **Pure `run` parity**:
       - `tests/fixtures/value-usage/entry.ash`
       - `tests/fixtures/generic-capture/pure_coroutine_entry.ash`
       - `tests/fixtures/generic-capture/data_entry.ash`
       - `tests/fixtures/generic-capture/newtype_entry.ash`
       - `tests/fixtures/generic-capture/projected_requirement_entry.ash`
       - `tests/fixtures/generic-capture/summary_mirror_entry.ash`
       - `tests/fixtures/continuation-control/modes_entry.ash`
     - **Negative rejection parity** (exact reason codes `type.value-usage`,
       `type.scope-escape`, `resolve.type-kind`, `foreign.contract`):
       - Omitted linear binding, wildcard discard of linear value, duplicated
         linear/affine binding.
       - Closure duplicating captured linear value or weakening `linear` capture
         to unrestricted/affine annotation.
       - Generic capture hiding `Scope` behind `support(A)` without a full type
         occurrence of `A`.
       - `scope<S>` exiting while `S` is `Live`, `S` escaping in result type or
         effect row, and `cps_scope` escape inside a `handle` block.
       - **Snapshot-after-close rejection**: invoking a closure or reading a
         `View<S>` after `close(ready)` transitions `S: Live -> Closed`, contrasted
         with positive plain `F.Address` snapshot surviving `close` and `scope<S>`
         exit.
       - Non-apart alias call (`S` aliased with `T` across a phase-changing
         contract), restricted instantiation of an unrestricted type parameter,
         explicit qualification in an `impl` head, and `Bytes`/scalar slot on a
         scoped foreign symbol.
     - **Standalone C-linked native `build` parity** (compile fixture C library
       with `clang-21`, build with `ash1 build --native-lib`, execute binary,
       compare stdout/exit status against Stage-0 `ash build --backend standalone`):
       - `tests/fixtures/value-usage/scoped_entry.ash` + `scoped-native-resource.c` (`21 : Int`)
       - `tests/fixtures/generic-capture/native_entry.ash` + `coroutine-native-resource.c`
       - `tests/fixtures/continuation-control/owned_entry.ash` + `continuation-native-resource.c` (`(231, 20, true) : (Int, Int, Bool)`) — plus deep `descend 520` variant matching `src/driver/continuation_control_tests.rs:118-138` and both native completion-failure mutations!
3. **Full regression, bootstrap, and review gates**:
   - `ash check --manifest stage1/Ash.toml --deny-assumed`
   - `python3 stage1/scripts/test.py` (all pure entries green, including new entries)
   - `./stage1/scripts/build.sh` (`stage1/build/ash1`)
   - `python3 stage1/scripts/bootstrap.py` (`ash1 -> ash2 -> ash3` bit-for-bit
     convergence + direct `ash2 check --manifest stage1/Ash.toml --deny-assumed`)
   - Run all suites against **both** `stage1/scripts/ash1` and
     `ASH1_BIN=stage1/build/ash2`:
     - `python3 stage1/scripts/test_qualified_parity.py`
     - `python3 stage1/scripts/test_check.py` (42/42+)
     - `python3 stage1/scripts/test_build.py` (25/25+)
     - `python3 stage1/scripts/test_run_parity.py` (81/81+)
     - `python3 stage1/scripts/test_effects.py` (26/26+)
   - `ash-diff` corpora against `stage1/build/ash2`:
     - `767/767` `lex`, `767/767` `parse`, `767/767` `parse --tree`
     - `23/23` curated `run` (`tests/stage1-diff/manifest.json`)
     - `156/157` `syntax.json` (retaining only the documented `int64_t` wrap
       deviation on `entry_acceptance_host_ops`)
   - `python3 tools/ash_indent.py --check` on all modified/added `.ash` files
     and `git diff --check`.
   - `cargo xtask verify` (full Rust + documentation workspace gate, required
     because Phase 0 updates Stage-0 `src/syntax_resource.rs` and `Cargo.toml`).
   - Independent review (`ash-reviewer`, `APPROVED` verdict) before marking
     `TASK-0118` `done` and updating [docs/tasks/README.md](README.md).

## Implementation guardrails for dev agents

Follow [stage-1-guide.md](../project/stage-1-guide.md#4-stage-0-compiler-limits-and-authoring-gotchas):

1. **Nested `match` depth (`<= 3` per function)**: Stage-0 enforces
   `STRUCTURAL_DEPTH_LIMIT = 128` (`MATCH_STRUCTURAL_WEIGHT = 32`). Keep every
   function to at most 3 nested `match` expressions; split deeper ladders into
   small helper functions.
2. **Pattern coverage work limit**: Never match tuples containing large sum
   types (`Ty`, `CoreExpr`, `TokenKind`); destructure one ADT layer per `let`
   binding or use small predicate helpers.
3. **Single-line effect rows**: Keep every `! { ... }` effect row on one logical
   line.
4. **Strict assumption admission**: Always check and test with `--deny-assumed`.
   Never introduce `unsafe assume` in Stage-1 compiler modules.
5. **Laws and property tests**: Encode finite algebraic helpers (`usage_intersect`,
   `phase_le`, `CAbiTy` helpers) with `match` bodies and compile-time `law` +
   `prove` obligations so Stage-0 and Stage-1 both discharge them statically.
6. **Keep `stage1/src/` pure**: Do not import `@cabi` or declare
   `foreign library` outside `stage1/src/main.ash`.

## Work

1. Raise Stage-0 `SYNTAX_WORK_LIMIT` to `8_000_000` (`0.1.6`, `cargo xtask install-stage0`)
   so Stage-0 cold builds (`build.sh`, `ash check`, `ash1 -> ash2 -> ash3`)
   retain headroom for `TASK-0118`–`TASK-0121`.
2. Fix Stage-1 surface AST/projection, name resolution, typechecking, and
   independent Core validation for qualified captures, value usage (`linear`/
   `affine`), fresh lexical `Scope` parameters and escape rules, retained
   support (`@ { ... }`, `support(A)`), `NamesFootprint`, live authority
   `state { ... }` contracts, constructorless `foreign [linear|affine] type`,
   and scoped `foreign library` symbols with `OpNativeInterpret` discharge.
3. Complete explicit continuation-protocol parity across checking (removing the
   `resolve_fixed_handler_type` shortcut, enforcing `cps_scope` escape and
   retained one-shot/affine/replayable closure usage/authority), evaluator
   execution (`stage1/src/eval/` fresh `Scope` activation and `OpNativeInterpret`),
   and standalone native lowering (`stage1/src/emit/` `{ ptr, ptr }`
   `AbiAddrPair` C-ABI return marshaling and `TyQualified`/`OpNativeInterpret`
   erasure).
4. Add pure unit/property tests and differential `run` + C-linked `build` parity
   cases covering scoped resource lifetimes, snapshot-after-close rejection,
   generic capture views, and retained one-shot continuation protocols, and
   verify full regression + `ash2`/`ash3` bootstrap convergence.

## Progress

- Stage-0 `0.1.6` is installed with the syntax, interface-constraint, and coverage work budgets described below. `ash doctor` passed with toolchain fingerprint `b7a7aa20f7eb61ccfdc3ee4061e2fc486104463d10031e077911e57532bad503`.
- Stage-1 retains qualified surface syntax, nominal usage and support metadata, generic support substitutions, Scope-kind authority contracts, and exact scoped native interpretation instances through resolution, source checking, and independent Core validation. The evaluator assigns fresh activations to lexical `Scope` entries and closures retain those activations. Native lowering supports the scoped C address-pair return ABI.
- The first rebuilt candidate passed 47/49 expanded parity checks. It accepted a restricted implementation head and used the wrong diagnostic category for an unsupported foreign representation. Both issues were repaired and all 49 checks passed on the final `ash1` and direct `ash2` executables.
- Independent review and Core mutation tests exposed and closed additional paths for weakening mandatory captures, hiding retained Names, forging registry metadata and authority contracts, using an invalid phantom Scope argument, and dropping a constructorless foreign nominal after removing its metadata. Source checking and independent Core validation share the qualification algebra.
- Added strict projection, evaluator activation, qualified algebra, seeded support and demand properties, Core mutation, and emitted scoped pair ABI tests. The scoped runtime compiled with strict C warnings.

## Verification

- `ash check --manifest stage1/Ash.toml --deny-assumed` and `stage1/scripts/build.sh` passed on the final source. `ash1` SHA-256 is `1e3d2bd2453d7fa557eaee4c59c27f853d2dc12aea08d53a455b8c6040b2ef14`.
- `stage1/scripts/bootstrap.py` passed with byte-identical `ash2` and `ash3` (`4e72f69f3876b1f9c7658b35591fc1482c2d9bcb5787c6bba7458e6d407d2f6b`) and strict direct `ash2` self-check (`bootstrap-eqo8a0jb.jsonl`).
- Expanded qualification parity passed 49/49 on each executable (`qualified-parity-y2_jl0yw.jsonl`, `qualified-parity-rwfdp5dl.jsonl`), including seven pure runs, 33 negative checks, three positive static controls, and six C-linked native executions. Native cases included deep continuation descent at 520 and both expected abort variants.
- Final `ash1` and direct `ash2` each passed `test_check.py` 42/42, `test_build.py` 25/25, `test_run_parity.py` 81/81, and `test_effects.py` 26/26. The respective `ash1` ledgers are `check-_hciab2u.jsonl`, `build-koy4f7pw.jsonl`, `run-parity-fyeb9vl9.jsonl`, and `effects-ohrk4771.jsonl`. The respective `ash2` ledgers are `check-zjdg6pq5.jsonl`, `build-yra2x9oj.jsonl`, `run-parity-frm1_i89.jsonl`, and `effects-z5agt1jg.jsonl`.
- Stage-0 differential corpora against final `ash2` matched 767/767 each for lex, parse, and parse tree, 23/23 curated run, and 156/157 syntax run. The only syntax difference is the retained `entry_acceptance_host_ops` limitation (`command-nam9l8de.jsonl`, `command-0rp1kv18.jsonl`, `command-vjlien6z.jsonl`, `command-a6otukac.jsonl`, `command-iulzs6ak.jsonl`).
- All 70 final entries in `stage1/Ash.toml` passed strict pure testing. The full `stage1/scripts/test.py` run passed 68 of 69 entries (`fixtures-espfqgrl.jsonl`); the existing combined `types_contracts.ash` fixture exhausted its 40,000,000-step runtime allowance. Its eight unchanged assertions were partitioned into `types_contracts.ash` and `types_contract_failures.ash`; both passed direct `ash test --assumption-policy deny --spec-input stage1/tests/expected_true.json` with the original limit (39.86s and 46.61s). The other 68 passing fixture hashes match the final entries. The reviewer approved reusing their evidence after the test-only split.
- Fresh `cargo xtask verify` passed all seven stages, including Rust tests and warning-denied documentation, in 659.23s (`target/verification/latest.json`). All three coverage-boundary regressions passed with fixtures adapted to the new coverage budget. The final contract-fixture split changes only test entry registration and test source.
- `python3 tools/ash_indent.py --check` passed for all modified and added Ash files. `git diff --check` passed. Independent review recorded `APPROVED` on the implementation and subsequent contract-fixture split. The split's final strict runs satisfied the remaining test condition.

## Discoveries

- `stage1/Ash.toml` (33,980 lines across 62 Stage-1 + 16 `@std` modules) is
  within ~35 lines of Stage-0 `0.1.5`'s `SYNTAX_WORK_LIMIT = 1_500_000`;
  Phase 0 raises this host implementation budget to `8_000_000` (`0.1.6`) before
  adding Stage-1 code.
- Stage-1 already parses all `TASK-0118` surface forms and implements
  interface-backed CPS effects (`effect`/`perform`/`handle`/`using continuation`/
  fixed `using (...) answering ...`), but has concrete projection/resolution/
  unification bugs (`project_qualified_type` dropping `@ { ... }`,
  `project_authority_steps_acc` shifting upper tokens, `resolve_support_bounds`
  dropping `Scope` type variables, `subst_tv_ty` leaving support bounds
  unsubstituted, `cps_scope` skipping escape checks, and `emit/ir.ash` lacking
  `{ ptr, ptr }` return ABI).

## Deviations

- Raised `INTERFACE_CONSTRAINT_WORK_LIMIT` to `64_000_000` in Stage-0 `0.1.6` (`stage1/src/main.ash` exhausted `22_020_096`). Updated `tests/data_and_adts.rs` and `tests/parser.rs` to derive their fixture width from `SYNTAX_WORK_LIMIT`.
- Raised the graph-wide Stage-0 coverage budget from 1,000,000 to 4,000,000 and simplified nested case patterns in the Stage-1 elaborator. Coverage-boundary Rust fixtures now scale constructor width with the square root of the work limit. A wide tuple fixture distinguishes its final Boolean so specialization exhausts coverage before the separate type-work limit. The original resource stage and reason assertions remain unchanged.
- The final `syntax.json` run matched 156/157, retaining the previously documented `int64_t` wrap deviation on `entry_acceptance_host_ops`.
- Split the scoped address-pair emission fixture and the existing contract assertions into separate pure entries to retain the 40,000,000-step per-entry runtime allowance.
