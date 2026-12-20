//! Typing environment, checked module exports, builtin typed signatures, and check state (AD-0006).
import @builtin.integer as I
import @builtin.string as S
import @std.core.option (Option, None, Some)
import @std.core.ord (Ordering, Lt, compare_int)
import @std.data.list (List, Nil, Cons, append, reverse)
import @stage1.source (ByteSpan)
import @stage1.resolve.ids as ID
import @stage1.resolve.resolved as R
import @stage1.types.ty as T
import @stage1.types.qual as Q
import @stage1.types.compiler_syntax as Syntax
import @stage1.types.machine_u32 as U32
import @stage1.types.machine_scalars as MS
import @stage1.types.unify as U
import @stage1.core.core as C

/// Constructor typing record.
pub type CtorInfo = CtorInfo(ID.ConstructorId, ID.NominalId, List<ID.TypeVarRecord>, Option<T.Ty>, T.Ty)

/// Nominal type record (`Bool` = `is_newtype`).
pub type NominalInfo = NominalInfo(ID.NominalId, Bool, List<ID.TypeVarRecord>, List<ID.ConstructorId>)

/// Interface method typing record (id, interface, method name, interface params, method params, method type).
pub type MethodInfo = MethodInfo(ID.MethodId, ID.InterfaceId, String, List<ID.TypeVarRecord>, List<ID.TypeVarRecord>, T.Ty)

/// Interface prerequisite (`implies`) record: `(child_iface, child_tvs, parent_constraint)`.
pub type InterfaceRule =
    ImpliesInfo(ID.InterfaceId, List<ID.TypeVarRecord>, T.ConstraintTy)
    | Determines(ID.InterfaceId, List<Bool>)

/// Implementation typing record with deterministic route ranks from `ImplFact` and lowered method binders.
pub type ImplInfo = ImplInfo(ID.ImplId, ID.InterfaceId, List<ID.TypeVarRecord>, List<T.Ty>, List<T.ConstraintTy>, Int, Int, Int, List<(ID.MethodId, ID.BinderId)>)

/// One fixed-effect slot on a fixed effectful callable (`E<args> : H`).
pub type FixedSlotInfo = FixedSlotInfo(ID.EffectId, List<T.Ty>, T.Ty)

/// Effect metadata exported by a checked module: interface-backed effect handlers and fixed effectful callables.
pub type EffectOpInfo =
    ForeignEffectMeta(ID.EffectId)
    | EffectOpLegacy(ID.OperationId, ID.EffectId, List<ID.TypeVarRecord>, T.Ty)
    | EffectHandlerMeta(ID.EffectId, List<ID.TypeVarRecord>, ID.TypeVarRecord, ID.TypeVarRecord, ID.InterfaceId, List<T.Ty>)
    | FixedCallableMeta(ID.BinderId, List<ID.TypeVarRecord>, List<FixedSlotInfo>, T.Ty)

// These exact IDs are used only after name resolution authenticates access.
// Definition-site private signatures never appear in a public ModuleSummary.
pub opaque type DefinitionTyping = DefinitionTyping(
    List<NominalInfo>, List<CtorInfo>, List<MethodInfo>, List<InterfaceRule>,
    List<EffectOpInfo>, List<(ID.BinderId, T.Scheme)>
)

/// Verified typed export metadata published by a checked dependency module (AD-0006, AD-0007).
pub type CheckedModuleExport = CheckedModuleExport(
    ID.ModuleId,
    ID.ModuleSummary,
    List<NominalInfo>,
    (List<CtorInfo>, Option<DefinitionTyping>),
    List<MethodInfo>,
    List<InterfaceRule>,
    List<ImplInfo>,
    List<EffectOpInfo>,
    List<(ID.BinderId, T.Scheme)>,
    C.CoreModuleFragment
)

/// An installed slot and its checked key, handler type and runtime binder.
pub type ActiveSlot = ActiveSlot(ID.EffectId, List<T.Ty>, T.Ty, ID.BinderId)

/// A checked use, unresolved fixed slot, or enclosing exact-selector audit.
pub type HandlerUse = HandlerUse(ID.BinderId, T.EffectInstanceTy)
    | PendingSlot(ID.BinderId, T.EffectInstanceTy, T.Ty, List<ActiveSlot>, ByteSpan)
    | ExactSelectorAudit(List<T.EffectInstanceTy>, List<ID.BinderId>, ByteSpan)
    | ProbedCallKeys(ByteSpan, List<T.EffectInstanceTy>)
    | OpenPredicate

/// One checked exact lexical source and its local method binders.
pub type LexicalSource = LexicalSource(ID.LexicalEvidenceId, T.ConstraintTy, List<(ID.MethodId, ID.BinderId)>)

/// The target of a constrained reference, before evidence selection.
pub type WantedTarget = WantedMethod(ID.MethodId)
    | WantedBinder(ID.BinderId)
    | WantedCheck

/// Every constrained occurrence retains its own lexical sources until closure.
pub type WantedOccurrence = WantedOccurrence(ID.BinderId, WantedTarget, List<T.ConstraintTy>, List<LexicalSource>)

/// Outward types that must not contain a nominal introduced by this block.
pub type NominalBoundary = NominalBoundary(ID.NominalId, T.Ty, List<(ID.BinderId, T.Scheme)>, T.EffectRowTy, ByteSpan, ByteSpan)

/// Elaboration state tracks the effect dialect, local handler uses, and lexical constructor signatures.
pub type CheckState = CheckState(ID.ModuleId, U.Subst, Int, Int, List<WantedOccurrence>, List<T.TypeDiagnostic>, Bool, (Bool, List<HandlerUse>, List<C.CoreCtorSig>, List<NominalBoundary>))

/// Typing environment for bidirectional elaboration.
pub type TypeEnv = TypeEnv(
    List<(ID.BinderId, T.Scheme)>,
    List<NominalInfo>,
    List<CtorInfo>,
    List<MethodInfo>,
    List<InterfaceRule>,
    List<ImplInfo>,
    List<EffectOpInfo>,
    List<ID.NominalId>,
    T.EffectRowTy,
    ((List<T.ConstraintTy>, Option<T.ConstraintTy>), Bool, List<HandlerUse>, List<LexicalSource>)
)

pub init_state : ID.ModuleId -> CheckState
init_state mid = CheckState(mid, U.empty_subst (), 1, 100000, Nil, Nil, false, (false, Nil, Nil, Nil))

pub empty_env : Unit -> TypeEnv
empty_env () = TypeEnv(Nil, Nil, Nil, Nil, Nil, Nil, Nil, Nil, T.pure_row (), ((Nil, None), false, Nil, Nil))

// --- CheckState helpers ---

pub state_subst : CheckState -> U.Subst
state_subst (CheckState(_, sub, _, _, _, _, _, _)) = sub

pub state_diags : CheckState -> List<T.TypeDiagnostic>
state_diags (CheckState(_, _, _, _, _, ds, _, _)) = ds

pub state_wanted : CheckState -> List<WantedOccurrence>
state_wanted (CheckState(_, _, _, _, ws, _, _, _)) = ws

pub state_uses_assume : CheckState -> Bool
state_uses_assume (CheckState(_, _, _, _, _, _, ua, _)) = ua

pub state_uses_effects : CheckState -> Bool
state_uses_effects st = {
    let CheckState(_, _, _, _, _, _, _, effects) = st
    let (native, _, _, _) = effects
    native
}

pub state_handler_uses : CheckState -> List<HandlerUse>
state_handler_uses st = {
    let CheckState(_, _, _, _, _, _, _, effects) = st
    let (_, uses, _, _) = effects
    uses
}

pub state_lexical_ctors : CheckState -> List<C.CoreCtorSig>
state_lexical_ctors st = {
    let CheckState(_, _, _, _, _, _, _, extra) = st
    let (_, _, ctors, _) = extra
    reverse(ctors)
}

pub record_lexical_ctor : (CheckState, C.CoreCtorSig) -> CheckState
record_lexical_ctor (st, ctor) = {
    let CheckState(mid, sub, nm, nb, wanted, diagnostics, assumes, extra) = st
    let (native, uses, ctors, boundaries) = extra
    CheckState(mid, sub, nm, nb, wanted, diagnostics, assumes, (native, uses, Cons(ctor, ctors), boundaries))
}

pub record_nominal_boundary : (CheckState, NominalBoundary) -> CheckState
record_nominal_boundary (st, boundary) = {
    let CheckState(mid, sub, nm, nb, wanted, diagnostics, assumes, extra) = st
    let (native, uses, ctors, boundaries) = extra
    CheckState(mid, sub, nm, nb, wanted, diagnostics, assumes, (native, uses, ctors, Cons(boundary, boundaries)))
}

pub state_nominal_boundaries : CheckState -> List<NominalBoundary>
state_nominal_boundaries (CheckState(_, _, _, _, _, _, _, extra)) = {
    let (_, _, _, boundaries) = extra
    reverse(boundaries)
}

pub record_handler_use : (CheckState, ID.BinderId, T.EffectInstanceTy) -> CheckState
record_handler_use (st, bid, key) = add_handler_use((st, HandlerUse(bid, key)))

pub add_handler_use : (CheckState, HandlerUse) -> CheckState
add_handler_use (st, event) = {
    let CheckState(mid, sub, nm, nb, ws, ds, ua, effects) = st
    let (native, uses, ctors, boundaries) = effects
    CheckState(mid, sub, nm, nb, ws, ds, ua, (native, Cons(event, uses), ctors, boundaries))
}

pub set_subst : (CheckState, U.Subst) -> CheckState
set_subst (st, sub) = {
    let CheckState(mid, _, nm, nb, ws, ds, ua, ue) = st
    CheckState(mid, sub, nm, nb, ws, ds, ua, ue)
}

pub fresh_meta : CheckState -> (T.Ty, CheckState)
fresh_meta st = {
    let CheckState(mid, sub, nm, nb, ws, ds, ua, ue) = st
    (T.TyMeta(nm), CheckState(mid, sub, I.add((nm, 1)), nb, ws, ds, ua, ue))
}

pub fresh_row_meta : CheckState -> (T.EffectRowTy, CheckState)
fresh_row_meta st = {
    let CheckState(mid, sub, nm, nb, ws, ds, ua, ue) = st
    (T.EffectRowTy(Nil, Some(T.TailMeta(nm))), CheckState(mid, sub, I.add((nm, 1)), nb, ws, ds, ua, ue))
}

pub fresh_synth_binder : CheckState -> (ID.BinderId, CheckState)
fresh_synth_binder st = {
    let CheckState(mid, sub, nm, nb, ws, ds, ua, ue) = st
    (ID.BinderId(mid, nb), CheckState(mid, sub, nm, I.add((nb, 1)), ws, ds, ua, ue))
}

pub add_diag : (CheckState, T.TypeDiagnostic) -> CheckState
add_diag (st, d) = {
    let CheckState(mid, sub, nm, nb, ws, ds, ua, ue) = st
    CheckState(mid, sub, nm, nb, ws, Cons(d, ds), ua, ue)
}

pub record_wanted : (CheckState, TypeEnv, WantedTarget, List<T.ConstraintTy>) -> (ID.BinderId, CheckState)
record_wanted (st, env, target, cs) = {
    let (token, st1) = fresh_synth_binder(st)
    let CheckState(mid, sub, nm, nb, ws, ds, ua, ue) = st1
    let occurrence = WantedOccurrence(token, target, cs, env_lexical_sources(env))
    (token, CheckState(mid, sub, nm, nb, Cons(occurrence, ws), ds, ua, ue))
}

pub mark_assumed : CheckState -> CheckState
mark_assumed st = {
    let CheckState(mid, sub, nm, nb, ws, ds, _, ue) = st
    CheckState(mid, sub, nm, nb, ws, ds, true, ue)
}

pub mark_effectful : CheckState -> CheckState
mark_effectful st = {
    let CheckState(mid, sub, nm, nb, ws, ds, ua, effects) = st
    let (_, uses, ctors, boundaries) = effects
    CheckState(mid, sub, nm, nb, ws, ds, ua, (true, uses, ctors, boundaries))
}

pub set_next_meta : (CheckState, Int) -> CheckState
set_next_meta (st, nm2) = {
    let CheckState(mid, sub, _, nb, ws, ds, ua, ue) = st
    CheckState(mid, sub, nm2, nb, ws, ds, ua, ue)
}

pub state_next_meta : CheckState -> Int
state_next_meta (CheckState(_, _, nm, _, _, _, _, _)) = nm

pub checked_resolved_ty : (CheckState, R.ResolvedType, ByteSpan) -> (T.Ty, CheckState)
checked_resolved_ty (st, rty, sp) = {
    let ty = U.resolved_to_ty(rty)
    match U.valid_resolved_support((state_subst(st), rty)) {
        true => (ty, st)
        false => (ty, add_diag((st, T.diag_simple(("type.value-usage", sp, "Written support bound omits intrinsic retained support")))))
    }
}

pub require_formal_usage : (CheckState, List<ID.TypeVarRecord>, ByteSpan) -> CheckState
require_formal_usage (st, tvs, sp) = set_subst((st, U.require_unrestricted_formals((state_subst(st), tvs, state_next_meta(st), sp))))

pub instantiate_checked_scheme : (CheckState, T.Scheme, ByteSpan) -> (T.Ty, List<T.ConstraintTy>, CheckState)
instantiate_checked_scheme (st, sch, sp) = {
    let T.Scheme(tvs, _, _) = sch
    let (ty, constraints, next) = U.instantiate_scheme((sch, state_next_meta(st)))
    let checked = require_formal_usage((st, tvs, sp))
    (ty, constraints, set_next_meta((checked, next)))
}

add_instantiation_diags : (CheckState, List<ByteSpan>) -> CheckState
add_instantiation_diags (st, spans) = match spans {
    Nil => st
    Cons(sp, rest) => add_instantiation_diags((add_diag((st, T.diag_simple(("type.value-usage", sp, "An unrestricted Type formal cannot receive an affine or linear actual")))), rest))
}

pub check_instantiation_usage : CheckState -> CheckState
check_instantiation_usage st = add_instantiation_diags((st, U.restricted_instantiation_spans(state_subst(st))))

// --- Unification wrapper recording structured TypeDiagnostic ---

pub unify_or_diag : (CheckState, T.Ty, T.Ty, ByteSpan, String) -> CheckState
unify_or_diag (st, expected, found, sp, help) = {
    let sub = state_subst(st)
    match U.unify((sub, expected, found)) {
        U.UnifyOk(sub2) => set_subst((st, sub2))
        U.UnifyMismatch(_, _) => add_diag((st, T.diag_mismatch(("type.mismatch", sp, U.apply_subst_ty((sub, expected)), U.apply_subst_ty((sub, found)), help))))
        U.UnifyOccurs(_, tb) => add_diag((st, T.diag_mismatch(("type.occurs-check", sp, expected, tb, "Recursive infinite type is not permitted"))))
        U.UnifyRowMismatch(_, _) => add_diag((st, T.diag_mismatch(("type.effect-row-mismatch", sp, expected, found, "Effect rows are incompatible"))))
    }
}

/// Adds a callee label to an argument's own type mismatch.
pub label_argument_mismatch : (CheckState, ByteSpan, ByteSpan) -> CheckState
label_argument_mismatch (st, arg, callee) = {
    let CheckState(mid, sub, nm, nb, ws, ds, ua, effects) = st
    CheckState(mid, sub, nm, nb, ws, label_matching_diag((ds, arg, callee)), ua, effects)
}

label_matching_diag : (List<T.TypeDiagnostic>, ByteSpan, ByteSpan) -> List<T.TypeDiagnostic>
label_matching_diag (ds, arg, callee) = match ds {
    Cons(T.TypeDiagnostic(reason, sp, Nil, expected, found, help), rest) => {
        let ByteSpan(start, stop) = arg
        let ByteSpan(lo, hi) = sp
        match (S.equal((reason, "type.mismatch")), I.equal((start, lo)), I.equal((stop, hi))) {
            (true, true, true) => Cons(T.TypeDiagnostic(reason, sp, Cons(callee, Nil), expected, found, help), rest)
            _ => ds
        }
    }
    _ => ds
}

pub unify_rows_or_diag : (CheckState, T.EffectRowTy, T.EffectRowTy, ByteSpan, String) -> CheckState
unify_rows_or_diag (st, expected, found, sp, help) = {
    let sub = state_subst(st)
    match U.unify_rows((sub, expected, found)) {
        U.UnifyOk(sub2) => set_subst((st, sub2))
        _ => add_diag((st, T.diag_simple(("type.effect-row-mismatch", sp, help))))
    }
}

pub admit_call_row_or_diag : (CheckState, T.EffectRowTy, T.EffectRowTy, ByteSpan, String) -> CheckState
admit_call_row_or_diag (st, ambient, required, sp, help) = match U.admit_call_row((state_subst(st), ambient, required)) {
    U.UnifyOk(sub) => set_subst((st, sub))
    _ => add_diag((st, T.diag_simple(("type.effect-row-mismatch", sp, help))))
}

// --- TypeEnv lookup & extension helpers ---

pub env_bind : (TypeEnv, ID.BinderId, T.Scheme) -> TypeEnv
env_bind (env, bid, sch) = {
    let TypeEnv(bs, ns, cs, ms, imp_pre, imps, ops, scopes, row, evidence_scope) = env
    TypeEnv(Cons((bid, sch), bs), ns, cs, ms, imp_pre, imps, ops, scopes, row, evidence_scope)
}

pub env_bind_many : (TypeEnv, List<(ID.BinderId, T.Scheme)>) -> TypeEnv
env_bind_many (env, new_bs) = {
    let TypeEnv(bs, ns, cs, ms, imp_pre, imps, ops, scopes, row, evidence_scope) = env
    TypeEnv(append((new_bs, bs)), ns, cs, ms, imp_pre, imps, ops, scopes, row, evidence_scope)
}

pub env_add_nominal : (TypeEnv, NominalInfo) -> TypeEnv
env_add_nominal (env, ni) = {
    let TypeEnv(bs, ns, cs, ms, imp_pre, imps, ops, scopes, row, evidence_scope) = env
    TypeEnv(bs, Cons(ni, ns), cs, ms, imp_pre, imps, ops, scopes, row, evidence_scope)
}

pub env_add_ctor : (TypeEnv, CtorInfo) -> TypeEnv
env_add_ctor (env, ci) = {
    let TypeEnv(bs, ns, cs, ms, imp_pre, imps, ops, scopes, row, evidence_scope) = env
    TypeEnv(bs, ns, Cons(ci, cs), ms, imp_pre, imps, ops, scopes, row, evidence_scope)
}

pub env_add_method : (TypeEnv, MethodInfo) -> TypeEnv
env_add_method (env, mi) = {
    let TypeEnv(bs, ns, cs, ms, imp_pre, imps, ops, scopes, row, evidence_scope) = env
    TypeEnv(bs, ns, cs, Cons(mi, ms), imp_pre, imps, ops, scopes, row, evidence_scope)
}

pub env_add_impl : (TypeEnv, ImplInfo) -> TypeEnv
env_add_impl (env, ii) = {
    let TypeEnv(bs, ns, cs, ms, imp_pre, imps, ops, scopes, row, evidence_scope) = env
    TypeEnv(bs, ns, cs, ms, imp_pre, Cons(ii, imps), ops, scopes, row, evidence_scope)
}

pub env_add_interface_rule : (TypeEnv, InterfaceRule) -> TypeEnv
env_add_interface_rule (env, imp) = {
    let TypeEnv(bs, ns, cs, ms, imp_pre, imps, ops, scopes, row, evidence_scope) = env
    TypeEnv(bs, ns, cs, ms, Cons(imp, imp_pre), imps, ops, scopes, row, evidence_scope)
}

pub env_interface_rules : TypeEnv -> List<InterfaceRule>
env_interface_rules (TypeEnv(_, _, _, _, imp_pre, _, _, _, _, _)) = imp_pre

pub env_add_eff_op : (TypeEnv, EffectOpInfo) -> TypeEnv
env_add_eff_op (env, oi) = {
    let TypeEnv(bs, ns, cs, ms, imp_pre, imps, ops, scopes, row, evidence_scope) = env
    TypeEnv(bs, ns, cs, ms, imp_pre, imps, Cons(oi, ops), scopes, row, evidence_scope)
}

pub env_push_scope : (TypeEnv, ID.NominalId) -> TypeEnv
env_push_scope (env, sid) = {
    let TypeEnv(bs, ns, cs, ms, imp_pre, imps, ops, scopes, row, evidence_scope) = env
    TypeEnv(bs, ns, cs, ms, imp_pre, imps, ops, Cons(sid, scopes), row, evidence_scope)
}

pub env_without_scopes : TypeEnv -> TypeEnv
env_without_scopes env = {
    let TypeEnv(bs, ns, cs, ms, imp_pre, imps, ops, _, row, evidence_scope) = env
    TypeEnv(bs, ns, cs, ms, imp_pre, imps, ops, Nil, row, evidence_scope)
}

pub env_scopes : TypeEnv -> List<ID.NominalId>
env_scopes env = {
    let TypeEnv(_, _, _, _, _, _, _, scopes, _, _) = env
    scopes
}

pub env_with_row : (TypeEnv, T.EffectRowTy) -> TypeEnv
env_with_row (env, row) = {
    let TypeEnv(bs, ns, cs, ms, imp_pre, imps, ops, scopes, _, evidence_scope) = env
    TypeEnv(bs, ns, cs, ms, imp_pre, imps, ops, scopes, row, evidence_scope)
}

pub env_row : TypeEnv -> T.EffectRowTy
env_row (TypeEnv(_, _, _, _, _, _, _, _, row, _)) = row

pub env_impls : TypeEnv -> List<ImplInfo>
env_impls (TypeEnv(_, _, _, _, _, imps, _, _, _, _)) = imps

pub env_with_evidence_scope : (TypeEnv, List<T.ConstraintTy>, Option<T.ConstraintTy>) -> TypeEnv
env_with_evidence_scope (env, givens, current) = {
    let TypeEnv(bs, ns, cs, ms, rules, imps, ops, scopes, row, context) = env
    let (_, probing, hints, lexical) = context
    TypeEnv(bs, ns, cs, ms, rules, imps, ops, scopes, row, ((givens, current), probing, hints, lexical))
}

pub env_evidence_scope : TypeEnv -> (List<T.ConstraintTy>, Option<T.ConstraintTy>)
env_evidence_scope (TypeEnv(_, _, _, _, _, _, _, _, _, context)) = {
    let (evidence_scope, _, _, _) = context
    evidence_scope
}

pub env_lexical_sources : TypeEnv -> List<LexicalSource>
env_lexical_sources (TypeEnv(_, _, _, _, _, _, _, _, _, context)) = {
    let (_, _, _, lexical) = context
    lexical
}

pub env_with_lexical_sources : (TypeEnv, List<LexicalSource>) -> TypeEnv
env_with_lexical_sources (env, lexical) = {
    let TypeEnv(bs, ns, cs, ms, rules, imps, ops, scopes, row, context) = env
    let (ev, probing, hints, _) = context
    TypeEnv(bs, ns, cs, ms, rules, imps, ops, scopes, row, (ev, probing, hints, lexical))
}

pub env_active_nominals : TypeEnv -> List<ID.NominalId>
env_active_nominals (TypeEnv(_, _, _, _, _, _, _, scopes, _, _)) = scopes

pub env_bindings : TypeEnv -> List<(ID.BinderId, T.Scheme)>
env_bindings (TypeEnv(bs, _, _, _, _, _, _, _, _, _)) = bs

pub env_for_handler_probe : TypeEnv -> TypeEnv
env_for_handler_probe env = {
    let TypeEnv(bs, ns, cs, ms, rules, imps, ops, scopes, row, context) = env
    let (evidence_scope, _, hints, lexical) = context
    TypeEnv(bs, ns, cs, ms, rules, imps, ops, scopes, row, (evidence_scope, true, hints, lexical))
}

pub env_is_handler_probe : TypeEnv -> Bool
env_is_handler_probe (TypeEnv(_, _, _, _, _, _, _, _, _, context)) = {
    let (_, probing, _, _) = context
    probing
}

pub env_with_handler_hints : (TypeEnv, List<HandlerUse>) -> TypeEnv
env_with_handler_hints (env, hints) = {
    let TypeEnv(bs, ns, cs, ms, rules, imps, ops, scopes, row, context) = env
    let (evidence_scope, probing, _, lexical) = context
    TypeEnv(bs, ns, cs, ms, rules, imps, ops, scopes, row, (evidence_scope, probing, hints, lexical))
}

pub env_handler_hints : TypeEnv -> List<HandlerUse>
env_handler_hints (TypeEnv(_, _, _, _, _, _, _, _, _, context)) = {
    let (_, _, hints, _) = context
    hints
}

pub env_ctors : TypeEnv -> List<CtorInfo>
env_ctors (TypeEnv(_, _, cs, _, _, _, _, _, _, _)) = cs

lookup_binder_list : (ID.BinderId, List<(ID.BinderId, T.Scheme)>) -> Option<T.Scheme>
lookup_binder_list (bid, xs) = match xs {
    Nil => None
    Cons(pair, rest) => {
        let (k, sch) = pair
        match ID.binder_id_equal((k, bid)) {
            true => Some(sch)
            false => lookup_binder_list((bid, rest))
        }
    }
}

pub lookup_binder : (TypeEnv, ID.BinderId) -> Option<T.Scheme>
lookup_binder (TypeEnv(bs, _, _, _, _, _, _, _, _, _), bid) = {
    let ID.BinderId(mid, ordinal) = bid
    match ID.module_id_equal((mid, ID.syntax_module_id ())) {
        true => Syntax.scheme(ordinal)
        false => lookup_binder_list((bid, bs))
    }
}

lookup_ctor_list : (ID.ConstructorId, List<CtorInfo>) -> Option<CtorInfo>
lookup_ctor_list (cid, xs) = match xs {
    Nil => None
    Cons(ci, rest) => {
        let CtorInfo(other, _, _, _, _) = ci
        match ID.constructor_id_equal((other, cid)) {
            true => Some(ci)
            false => lookup_ctor_list((cid, rest))
        }
    }
}

pub lookup_ctor : (TypeEnv, ID.ConstructorId) -> Option<CtorInfo>
lookup_ctor (TypeEnv(_, _, cs, _, _, _, _, _, _, _), cid) = {
    let ID.ConstructorId(owner, ordinal) = cid
    let ID.NominalId(mid, owner_num, lexical) = owner
    match ID.module_id_equal((mid, ID.syntax_module_id ())) {
        true => syntax_ctor_info((owner_num, ordinal, lexical))
        false => lookup_ctor_list((cid, cs))
    }
}

syntax_ctor_info : (Int, Int, Bool) -> Option<CtorInfo>
syntax_ctor_info (owner, ordinal, lexical) = match lexical {
    true => None
    false => match Syntax.constructor((owner, ordinal)) {
        None => None
        Some(sig) => {
            let C.CoreCtorSig(id, nid, payload, result) = sig
            Some(CtorInfo(id, nid, Nil, payload, result))
        }
    }
}

lookup_nominal_list : (ID.NominalId, List<NominalInfo>) -> Option<NominalInfo>
lookup_nominal_list (nid, xs) = match xs {
    Nil => None
    Cons(ni, rest) => {
        let NominalInfo(other, _, _, _) = ni
        match ID.nominal_id_equal((other, nid)) {
            true => Some(ni)
            false => lookup_nominal_list((nid, rest))
        }
    }
}

pub lookup_nominal : (TypeEnv, ID.NominalId) -> Option<NominalInfo>
lookup_nominal (TypeEnv(_, ns, _, _, _, _, _, _, _, _), nid) = {
    let ID.NominalId(mid, ordinal, lexical) = nid
    match ID.module_id_equal((mid, ID.syntax_module_id ())) {
        true => syntax_nominal_info((nid, ordinal, lexical))
        false => lookup_nominal_list((nid, ns))
    }
}

syntax_nominal_info : (ID.NominalId, Int, Bool) -> Option<NominalInfo>
syntax_nominal_info (nid, ordinal, lexical) = match lexical {
    true => None
    false => match Syntax.family_ids(ordinal) {
        Some(ctors) => Some(NominalInfo(nid, false, Nil, ctors))
        None => None
    }
}

lookup_method_list : (ID.MethodId, List<MethodInfo>) -> Option<MethodInfo>
lookup_method_list (mid, xs) = match xs {
    Nil => None
    Cons(mi, rest) => {
        let MethodInfo(other, _, _, _, _, _) = mi
        match ID.method_id_equal((other, mid)) {
            true => Some(mi)
            false => lookup_method_list((mid, rest))
        }
    }
}

pub lookup_method : (TypeEnv, ID.MethodId) -> Option<MethodInfo>
lookup_method (TypeEnv(_, _, _, ms, _, _, _, _, _, _), mid) = lookup_method_list((mid, ms))

lookup_method_by_name_list : (ID.InterfaceId, String, List<MethodInfo>) -> Option<MethodInfo>
lookup_method_by_name_list (iid, name, xs) = match xs {
    Nil => None
    Cons(mi, rest) => {
        let MethodInfo(_, miid, mname, _, _, _) = mi
        match ID.interface_id_equal((iid, miid)) {
            true => match S.equal((name, mname)) {
                true => Some(mi)
                false => lookup_method_by_name_list((iid, name, rest))
            }
            false => lookup_method_by_name_list((iid, name, rest))
        }
    }
}

pub lookup_method_by_name : (TypeEnv, ID.InterfaceId, String) -> Option<MethodInfo>
lookup_method_by_name (TypeEnv(_, _, _, ms, _, _, _, _, _, _), iid, name) = lookup_method_by_name_list((iid, name, ms))

lookup_effect_handler_list : (ID.EffectId, List<EffectOpInfo>) -> Option<(List<ID.TypeVarRecord>, ID.TypeVarRecord, ID.TypeVarRecord, ID.InterfaceId, List<T.Ty>)>
lookup_effect_handler_list (eid, xs) = match xs {
    Nil => None
    Cons(info, rest) => match info {
        EffectHandlerMeta(other, tvs, h_tv, a_tv, iid, args) => match ID.effect_id_equal((eid, other)) {
            true => Some((tvs, h_tv, a_tv, iid, args))
            false => lookup_effect_handler_list((eid, rest))
        }
        _ => lookup_effect_handler_list((eid, rest))
    }
}

is_foreign_effect_list : (ID.EffectId, List<EffectOpInfo>) -> Bool
is_foreign_effect_list (eid, xs) = match xs {
    Nil => false
    Cons(ForeignEffectMeta(other), rest) => match ID.effect_id_equal((eid, other)) {
        true => true
        false => is_foreign_effect_list((eid, rest))
    }
    Cons(_, rest) => is_foreign_effect_list((eid, rest))
}

pub is_foreign_effect : (TypeEnv, ID.EffectId) -> Bool
is_foreign_effect (TypeEnv(_, _, _, _, _, _, ops, _, _, _), eid) = is_foreign_effect_list((eid, ops))

pub lookup_effect_handler : (TypeEnv, ID.EffectId) -> Option<(List<ID.TypeVarRecord>, ID.TypeVarRecord, ID.TypeVarRecord, ID.InterfaceId, List<T.Ty>)>
lookup_effect_handler (TypeEnv(_, _, _, _, _, _, ops, _, _, _), eid) = lookup_effect_handler_list((eid, ops))

lookup_fixed_callable_list : (ID.BinderId, List<EffectOpInfo>) -> Option<(List<ID.TypeVarRecord>, List<FixedSlotInfo>, T.Ty)>
lookup_fixed_callable_list (bid, xs) = match xs {
    Nil => None
    Cons(info, rest) => match info {
        FixedCallableMeta(other, tvs, slots, ans) => match ID.binder_id_equal((bid, other)) {
            true => Some((tvs, slots, ans))
            false => lookup_fixed_callable_list((bid, rest))
        }
        _ => lookup_fixed_callable_list((bid, rest))
    }
}

pub lookup_fixed_callable : (TypeEnv, ID.BinderId) -> Option<(List<ID.TypeVarRecord>, List<FixedSlotInfo>, T.Ty)>
lookup_fixed_callable (TypeEnv(_, _, _, _, _, _, ops, _, _, _), bid) = lookup_fixed_callable_list((bid, ops))

fixed_slot_handler_tys : List<FixedSlotInfo> -> List<T.Ty>
fixed_slot_handler_tys slots = match slots {
    Nil => Nil
    Cons(s, rest) => {
        let FixedSlotInfo(_, _, hty) = s
        Cons(hty, fixed_slot_handler_tys(rest))
    }
}

/// Retains the source arrow's direct effects after CPS lowering.
pub fixed_residual_row : (TypeEnv, T.EffectRowTy) -> T.EffectRowTy
fixed_residual_row (env, row) = {
    let T.EffectRowTy(instances, tail) = row
    T.EffectRowTy(direct_effect_instances((env, instances)), tail)
}

direct_effect_instances : (TypeEnv, List<T.EffectInstanceTy>) -> List<T.EffectInstanceTy>
direct_effect_instances (env, xs) = match xs {
    Nil => Nil
    Cons(inst, rest) => {
        let T.EffectInstanceTy(eid, _) = inst
        let direct = direct_effect_instances((env, rest))
        match lookup_effect_handler((env, eid)) {
            None => Cons(inst, direct)
            Some(_) => direct
        }
    }
}

/// Computes the ordinary entry type, with the fixed handler slots in declaration order.
pub fixed_entry_type : (List<FixedSlotInfo>, T.Ty, T.Ty, T.Ty, T.EffectRowTy) -> T.Ty
fixed_entry_type (slots, dom, cod, ans, row) = {
    let k_ty = T.ty_fun_pure((cod, ans))
    let tuple_elems = append((fixed_slot_handler_tys(slots), Cons(dom, Cons(k_ty, Nil))))
    T.TyFun(T.TyTuple(tuple_elems), ans, row, Q.empty_authority ())
}

lookup_pair_method : (ID.MethodId, List<(ID.MethodId, ID.BinderId)>) -> Option<ID.BinderId>
lookup_pair_method (mid, xs) = match xs {
    Nil => None
    Cons(pair, rest) => {
        let (other, bid) = pair
        match ID.method_id_equal((mid, other)) {
            true => Some(bid)
            false => lookup_pair_method((mid, rest))
        }
    }
}

lookup_impl_method_list : (ID.ImplId, ID.MethodId, List<ImplInfo>) -> Option<ID.BinderId>
lookup_impl_method_list (imp_id, mid, imps) = match imps {
    Nil => None
    Cons(ii, rest) => {
        let ImplInfo(other, _, _, _, _, _, _, _, mb) = ii
        match ID.impl_id_equal((imp_id, other)) {
            true => lookup_pair_method((mid, mb))
            false => lookup_impl_method_list((imp_id, mid, rest))
        }
    }
}

/// Looks up the lowered `CoreGlobal` binder ID for `(impl_id, method_id)`.
pub lookup_impl_method : (TypeEnv, ID.ImplId, ID.MethodId) -> Option<ID.BinderId>
lookup_impl_method (TypeEnv(_, _, _, _, _, imps, _, _, _, _), imp_id, mid) = lookup_impl_method_list((imp_id, mid, imps))

lookup_impl_info_list : (ID.ImplId, List<ImplInfo>) -> Option<ImplInfo>
lookup_impl_info_list (imp_id, imps) = match imps {
    Nil => None
    Cons(ii, rest) => {
        let ImplInfo(other, _, _, _, _, _, _, _, _) = ii
        match ID.impl_id_equal((imp_id, other)) {
            true => Some(ii)
            false => lookup_impl_info_list((imp_id, rest))
        }
    }
}

/// Looks up the `ImplInfo` record for `imp_id`.
pub lookup_impl_info : (TypeEnv, ID.ImplId) -> Option<ImplInfo>
lookup_impl_info (TypeEnv(_, _, _, _, _, imps, _, _, _, _), imp_id) = lookup_impl_info_list((imp_id, imps))

insert_method_ordered : (MethodInfo, List<MethodInfo>) -> List<MethodInfo>
insert_method_ordered (mi, xs) = match xs {
    Nil => Cons(mi, Nil)
    Cons(x, rest) => {
        let MethodInfo(ID.MethodId(_, o1), _, _, _, _, _) = mi
        let MethodInfo(ID.MethodId(_, o2), _, _, _, _, _) = x
        match compare_int((o1, o2)) {
            Lt => Cons(mi, xs)
            _ => match I.equal((o1, o2)) {
                true => xs
                false => Cons(x, insert_method_ordered((mi, rest)))
            }
        }
    }
}

collect_iface_methods : (ID.InterfaceId, List<MethodInfo>, List<MethodInfo>) -> List<MethodInfo>
collect_iface_methods (iid, ms, acc) = match ms {
    Nil => acc
    Cons(mi, rest) => {
        let MethodInfo(_, miid, _, _, _, _) = mi
        match ID.interface_id_equal((iid, miid)) {
            true => collect_iface_methods((iid, rest, insert_method_ordered((mi, acc))))
            false => collect_iface_methods((iid, rest, acc))
        }
    }
}

/// Returns all methods declared by `iid` in interface declaration order.
pub methods_for_interface : (TypeEnv, ID.InterfaceId) -> List<MethodInfo>
methods_for_interface (TypeEnv(_, _, _, ms, _, _, _, _, _, _), iid) = collect_iface_methods((iid, ms, Nil))

/// Retains the defining module's typed signatures before checking its bodies.
pub definition_typing : (TypeEnv, ID.ModuleId) -> DefinitionTyping
definition_typing (env, owner) = {
    let TypeEnv(bs, ns, cs, ms, rules, _, ops, _, _, _) = env
    DefinitionTyping(
        owned_prefix((owner, ns, nominal_owner)),
        owned_prefix((owner, cs, ctor_owner)),
        owned_prefix((owner, ms, method_owner)),
        owned_prefix((owner, rules, rule_owner)),
        owned_prefix((owner, ops, op_owner)),
        owned_prefix((owner, bs, binder_owner))
    )
}

// Resolution's declaration pass prepends its own entries to dependency metadata.
owned_prefix : (ID.ModuleId, List<A>, A -> ID.ModuleId) -> List<A>
owned_prefix (owner, entries, entry_owner) = match entries {
    Nil => Nil
    Cons(entry, rest) => match ID.module_id_equal((owner, entry_owner(entry))) {
        true => Cons(entry, owned_prefix((owner, rest, entry_owner)))
        false => Nil
    }
}

nominal_owner : NominalInfo -> ID.ModuleId
nominal_owner (NominalInfo(ID.NominalId(owner, _, _), _, _, _)) = owner

ctor_owner : CtorInfo -> ID.ModuleId
ctor_owner (CtorInfo(_, ID.NominalId(owner, _, _), _, _, _)) = owner

method_owner : MethodInfo -> ID.ModuleId
method_owner (MethodInfo(_, ID.InterfaceId(owner, _), _, _, _, _)) = owner

rule_owner : InterfaceRule -> ID.ModuleId
rule_owner rule = match rule {
    ImpliesInfo(ID.InterfaceId(owner, _), _, _) => owner
    Determines(ID.InterfaceId(owner, _), _) => owner
}

op_owner : EffectOpInfo -> ID.ModuleId
op_owner info = match info {
    ForeignEffectMeta(ID.EffectId(owner, _)) => owner
    EffectOpLegacy(_, ID.EffectId(owner, _), _, _) => owner
    EffectHandlerMeta(ID.EffectId(owner, _), _, _, _, _, _) => owner
    FixedCallableMeta(ID.BinderId(owner, _), _, _, _) => owner
}

binder_owner : (ID.BinderId, T.Scheme) -> ID.ModuleId
binder_owner (ID.BinderId(owner, _), _) = owner

/// Installs public typing records, or exact metadata for a used syntax owner.
pub install_exports : (TypeEnv, List<CheckedModuleExport>, List<ID.ModuleId>) -> TypeEnv
install_exports (env, exports, syntax_owners) = match exports {
    Nil => env
    Cons(exp, rest) => install_exports((install_one_export((env, exp, syntax_owners)), rest, syntax_owners))
}

install_one_export : (TypeEnv, CheckedModuleExport, List<ID.ModuleId>) -> TypeEnv
install_one_export (env, exp, syntax_owners) = {
    let CheckedModuleExport(owner, _, ns, ctors, ms, rules, _, ops, bs, _) = exp
    let (cs, definition) = ctors
    let selected = match definition {
        Some(typing) => select_definition_typing((owner, syntax_owners, typing))
        None => None
    }
    match selected {
        Some(typing) => install_typing((env, typing))
        None => install_typing((env, DefinitionTyping(ns, cs, ms, rules, ops, bs)))
    }
}

select_definition_typing : (ID.ModuleId, List<ID.ModuleId>, DefinitionTyping) -> Option<DefinitionTyping>
select_definition_typing (owner, owners, definition) = match owners {
    Nil => None
    Cons(mid, rest) => match ID.module_id_equal((owner, mid)) {
        true => Some(definition)
        false => select_definition_typing((owner, rest, definition))
    }
}

install_typing : (TypeEnv, DefinitionTyping) -> TypeEnv
install_typing (env, typing) = {
    let TypeEnv(ebs, ens, ecs, ems, erules, eimps, eops, scopes, row, evidence_scope) = env
    let DefinitionTyping(ns, cs, ms, rules, ops, bs) = typing
    TypeEnv(
        append((bs, ebs)), append((ns, ens)), append((cs, ecs)),
        append((ms, ems)), append((rules, erules)), eimps,
        append((ops, eops)), scopes, row, evidence_scope
    )
}

// A re-export routes to the defining checked record in the dependency graph.
find_exported_impl : (ID.ImplId, List<CheckedModuleExport>) -> Option<ImplInfo>
find_exported_impl (id, exports) = match exports {
    Nil => None
    Cons(exp, rest) => {
        let CheckedModuleExport(_, _, _, _, _, _, imps, _, _, _) = exp
        match lookup_impl_info_list((id, imps)) {
            None => find_exported_impl((id, rest))
            found => found
        }
    }
}

/// Installs the resolver's deduplicated effective selections in the caller's environment.
pub install_selected_impls : (TypeEnv, List<CheckedModuleExport>, List<ID.ImplFact>) -> TypeEnv
install_selected_impls (env, exports, facts) = match facts {
    Nil => env
    Cons(fact, rest) => {
        let ID.ImplFact(id, _, _, hops, rank, order) = fact
        let next = match find_exported_impl((id, exports)) {
            None => env
            Some(info) => {
                let ImplInfo(_, iface, params, args, reqs, _, _, _, methods) = info
                env_add_impl((env, ImplInfo(id, iface, params, args, reqs, hops, rank, order, methods)))
            }
        }
        install_selected_impls((next, exports, rest))
    }
}

/// Installs compiler-owned `@builtin.{integer,bytes,string,machine}` typed signatures.
pub with_builtin_env : TypeEnv -> TypeEnv
with_builtin_env env = {
    let int_t = T.ty_int ()
    let bool_t = T.ty_bool ()
    let unit_t = T.ty_unit ()
    let str_t = T.ty_string ()
    let bytes_t = T.ty_bytes ()
    let int_pair = T.TyTuple(Cons(int_t, Cons(int_t, Nil)))
    let bytes_pair = T.TyTuple(Cons(bytes_t, Cons(bytes_t, Nil)))
    let bytes_int = T.TyTuple(Cons(bytes_t, Cons(int_t, Nil)))
    let str_pair = T.TyTuple(Cons(str_t, Cons(str_t, Nil)))
    let int_mid = ID.ModuleId(100)
    let split_nid = ID.NominalId(int_mid, 1, false)
    let split_ty = T.TyNominal(split_nid, Nil)
    let parts_cid = ID.ConstructorId(split_nid, 0)
    let neg_cid = ID.ConstructorId(split_nid, 1)
    let bytes_mid = ID.ModuleId(101)
    let app_nid = ID.NominalId(bytes_mid, 1, false)
    let app_ty = T.TyNominal(app_nid, Nil)
    let app_ok_cid = ID.ConstructorId(app_nid, 0)
    let app_err_cid = ID.ConstructorId(app_nid, 1)
    let rd_nid = ID.NominalId(bytes_mid, 2, false)
    let rd_ty = T.TyNominal(rd_nid, Nil)
    let rd_ok_cid = ID.ConstructorId(rd_nid, 0)
    let rd_err_cid = ID.ConstructorId(rd_nid, 1)
    let str_mid = ID.ModuleId(102)
    let dec_nid = ID.NominalId(str_mid, 1, false)
    let dec_ty = T.TyNominal(dec_nid, Nil)
    let dec_ok_cid = ID.ConstructorId(dec_nid, 0)
    let dec_err_cid = ID.ConstructorId(dec_nid, 1)
    let e1 = env_add_nominal((env, NominalInfo(split_nid, false, Nil, Cons(parts_cid, Cons(neg_cid, Nil)))))
    let e2 = env_add_ctor((e1, CtorInfo(parts_cid, split_nid, Nil, Some(int_pair), split_ty)))
    let e3 = env_add_ctor((e2, CtorInfo(neg_cid, split_nid, Nil, None, split_ty)))
    let e4 = env_add_nominal((e3, NominalInfo(app_nid, false, Nil, Cons(app_ok_cid, Cons(app_err_cid, Nil)))))
    let e5 = env_add_ctor((e4, CtorInfo(app_ok_cid, app_nid, Nil, Some(bytes_t), app_ty)))
    let e6 = env_add_ctor((e5, CtorInfo(app_err_cid, app_nid, Nil, None, app_ty)))
    let e7 = env_add_nominal((e6, NominalInfo(rd_nid, false, Nil, Cons(rd_ok_cid, Cons(rd_err_cid, Nil)))))
    let e8 = env_add_ctor((e7, CtorInfo(rd_ok_cid, rd_nid, Nil, Some(int_t), rd_ty)))
    let e9 = env_add_ctor((e8, CtorInfo(rd_err_cid, rd_nid, Nil, None, rd_ty)))
    let e10 = env_add_nominal((e9, NominalInfo(dec_nid, false, Nil, Cons(dec_ok_cid, Cons(dec_err_cid, Nil)))))
    let e11 = env_add_ctor((e10, CtorInfo(dec_ok_cid, dec_nid, Nil, Some(str_t), dec_ty)))
    let e12 = env_add_ctor((e11, CtorInfo(dec_err_cid, dec_nid, Nil, None, dec_ty)))
    let b1 = env_bind((e12, ID.BinderId(int_mid, 1), T.mono_scheme(T.ty_fun_pure((int_t, split_ty)))))
    let b2 = env_bind((b1, ID.BinderId(int_mid, 2), T.mono_scheme(T.ty_fun_pure((int_pair, int_t)))))
    let b3 = env_bind((b2, ID.BinderId(int_mid, 3), T.mono_scheme(T.ty_fun_pure((int_pair, int_t)))))
    let b4 = env_bind((b3, ID.BinderId(int_mid, 4), T.mono_scheme(T.ty_fun_pure((int_pair, bool_t)))))
    let b5 = env_bind((b4, ID.BinderId(bytes_mid, 1), T.mono_scheme(T.ty_fun_pure((unit_t, bytes_t)))))
    let b6 = env_bind((b5, ID.BinderId(bytes_mid, 2), T.mono_scheme(T.ty_fun_pure((bytes_t, int_t)))))
    let b7 = env_bind((b6, ID.BinderId(bytes_mid, 3), T.mono_scheme(T.ty_fun_pure((bytes_pair, bool_t)))))
    let b8 = env_bind((b7, ID.BinderId(bytes_mid, 4), T.mono_scheme(T.ty_fun_pure((bytes_int, app_ty)))))
    let b9 = env_bind((b8, ID.BinderId(bytes_mid, 5), T.mono_scheme(T.ty_fun_pure((bytes_int, rd_ty)))))
    let b10 = env_bind((b9, ID.BinderId(str_mid, 1), T.mono_scheme(T.ty_fun_pure((str_t, bytes_t)))))
    let b11 = env_bind((b10, ID.BinderId(str_mid, 2), T.mono_scheme(T.ty_fun_pure((bytes_t, dec_ty)))))
    let b12 = env_bind((b11, ID.BinderId(str_mid, 3), T.mono_scheme(T.ty_fun_pure((str_t, int_t)))))
    let b13 = env_bind((b12, ID.BinderId(str_mid, 4), T.mono_scheme(T.ty_fun_pure((str_pair, bool_t)))))
    with_extra_scalars_env(with_machine_u32_env(with_machine_i32_env(b13)))
}

install_opaque_nominals : (TypeEnv, List<ID.NominalId>) -> TypeEnv
install_opaque_nominals (env, nids) = match nids {
    Nil => env
    Cons(nid, rest) => install_opaque_nominals((env_add_nominal((env, NominalInfo(nid, false, Nil, Nil))), rest))
}

with_extra_scalars_env : TypeEnv -> TypeEnv
with_extra_scalars_env env = {
    let (extra_noms, _, _) = ID.extra_scalar_exports ()
    let e1 = env_add_nominal((env, NominalInfo(MS.foreign_address_nominal (), false, Nil, Nil)))
    let e2 = install_opaque_nominals((e1, MS.opaque_machine_nominals ()))
    let e3 = install_u32_nominals((e2, extra_noms))
    let e4 = install_u32_ctors((e3, MS.ctor_sigs ()))
    let e5 = install_u32_schemes((e4, MS.foreign_schemes ()))
    install_u32_schemes((e5, MS.schemes ()))
}

with_machine_u32_env : TypeEnv -> TypeEnv
with_machine_u32_env env = {
    let (nominals, _, _) = ID.u32_exports ()
    let with_nominals = install_u32_nominals((env, nominals))
    let with_ctors = install_u32_ctors((with_nominals, U32.ctor_sigs ()))
    install_u32_schemes((with_ctors, U32.schemes ()))
}

install_u32_nominals : (TypeEnv, List<ID.NominalExport>) -> TypeEnv
install_u32_nominals (env, nominals) = match nominals {
    Nil => env
    Cons(export, rest) => {
        let ID.NominalExport(_, id, _, params, ctors, _, _) = export
        let next = env_add_nominal((env, NominalInfo(id, false, params, exported_ctor_ids(ctors))))
        install_u32_nominals((next, rest))
    }
}

exported_ctor_ids : List<ID.ConstructorExport> -> List<ID.ConstructorId>
exported_ctor_ids ctors = match ctors {
    Nil => Nil
    Cons(export, rest) => {
        let ID.ConstructorExport(_, id, _, _, _) = export
        Cons(id, exported_ctor_ids(rest))
    }
}

install_u32_ctors : (TypeEnv, List<C.CoreCtorSig>) -> TypeEnv
install_u32_ctors (env, ctors) = match ctors {
    Nil => env
    Cons(sig, rest) => {
        let C.CoreCtorSig(id, owner, payload, result) = sig
        let next = env_add_ctor((env, CtorInfo(id, owner, Nil, payload, result)))
        install_u32_ctors((next, rest))
    }
}

install_u32_schemes : (TypeEnv, List<(ID.BinderId, T.Scheme)>) -> TypeEnv
install_u32_schemes (env, binds) = match binds {
    Nil => env
    Cons((id, scheme), rest) => install_u32_schemes((env_bind((env, id, scheme)), rest))
}

with_machine_i32_env : TypeEnv -> TypeEnv
with_machine_i32_env env = {
    let int_t = T.ty_int ()
    let unit_t = T.ty_unit ()
    let mid = ID.ModuleId(104)
    let i32_nid = ID.NominalId(mid, 5, false)
    let i32_t = T.TyNominal(i32_nid, Nil)
    let i32_pair = T.TyTuple(Cons(i32_t, Cons(i32_t, Nil)))
    let conv_nid = ID.NominalId(mid, 16, false)
    let conv_ty = T.TyNominal(conv_nid, Nil)
    let conv_ok = ID.ConstructorId(conv_nid, 0)
    let conv_err = ID.ConstructorId(conv_nid, 1)
    let arith_nid = ID.NominalId(mid, 17, false)
    let arith_ty = T.TyNominal(arith_nid, Nil)
    let arith_ok = ID.ConstructorId(arith_nid, 0)
    let arith_zdiv = ID.ConstructorId(arith_nid, 1)
    let arith_unrep = ID.ConstructorId(arith_nid, 2)
    let fail_row = T.EffectRowTy(Cons(T.EffectInstanceTy(ID.EffectId(mid, 1), Nil), Nil), None)
    let e1 = env_add_nominal((env, NominalInfo(i32_nid, false, Nil, Nil)))
    let e2 = env_add_nominal((e1, NominalInfo(conv_nid, false, Nil, Cons(conv_ok, Cons(conv_err, Nil)))))
    let e3 = env_add_ctor((e2, CtorInfo(conv_ok, conv_nid, Nil, Some(i32_t), conv_ty)))
    let e4 = env_add_ctor((e3, CtorInfo(conv_err, conv_nid, Nil, None, conv_ty)))
    let e5 = env_add_nominal((e4, NominalInfo(arith_nid, false, Nil, Cons(arith_ok, Cons(arith_zdiv, Cons(arith_unrep, Nil))))))
    let e6 = env_add_ctor((e5, CtorInfo(arith_ok, arith_nid, Nil, Some(i32_t), arith_ty)))
    let e7 = env_add_ctor((e6, CtorInfo(arith_zdiv, arith_nid, Nil, None, arith_ty)))
    let e8 = env_add_ctor((e7, CtorInfo(arith_unrep, arith_nid, Nil, None, arith_ty)))
    let b1 = env_bind((e8, ID.BinderId(mid, 1), T.mono_scheme(T.ty_fun_pure((int_t, conv_ty)))))
    let b2 = env_bind((b1, ID.BinderId(mid, 2), T.mono_scheme(T.ty_fun_pure((i32_t, int_t)))))
    let b3 = env_bind((b2, ID.BinderId(mid, 3), T.mono_scheme(T.ty_fun_pure((i32_pair, arith_ty)))))
    let b4 = env_bind((b3, ID.BinderId(mid, 4), T.mono_scheme(T.ty_fun_pure((i32_pair, arith_ty)))))
    let b5 = env_bind((b4, ID.BinderId(mid, 5), T.mono_scheme(T.ty_fun_pure((i32_pair, arith_ty)))))
    let b6 = env_bind((b5, ID.BinderId(mid, 6), T.mono_scheme(T.ty_fun_pure((i32_pair, i32_t)))))
    let b7 = env_bind((b6, ID.BinderId(mid, 7), T.mono_scheme(T.TyFun(i32_pair, i32_t, fail_row, Q.empty_authority ()))))
    let b8 = env_bind((b7, ID.BinderId(mid, 8), T.mono_scheme(T.TyFun(i32_pair, i32_t, fail_row, Q.empty_authority ()))))
    let b9 = env_bind((b8, ID.BinderId(mid, 9), T.mono_scheme(T.TyFun(i32_pair, i32_t, fail_row, Q.empty_authority ()))))
    env_bind((b9, ID.BinderId(mid, 10), T.mono_scheme(T.ty_fun_pure((T.TyFun(unit_t, i32_t, fail_row, Q.empty_authority ()), arith_ty)))))
}

/// Records the matched value as the source for a generated pattern mismatch.
pub label_match_pattern_mismatch : (CheckState, ByteSpan, ByteSpan) -> CheckState
label_match_pattern_mismatch (st, matched, whole) = {
    let CheckState(mid, sub, nm, nb, wanted, diagnostics, assumes, effects) = st
    CheckState(mid, sub, nm, nb, wanted, match_pattern_diagnostic((diagnostics, matched, whole)), assumes, effects)
}

match_pattern_diagnostic : (List<T.TypeDiagnostic>, ByteSpan, ByteSpan) -> List<T.TypeDiagnostic>
match_pattern_diagnostic (diagnostics, matched, whole) = match diagnostics {
    Cons(T.TypeDiagnostic(reason, span, related, expected, found, help), rest) => match S.equal((reason, "type.mismatch")) {
        false => diagnostics
        true => {
            let ByteSpan(start, stop) = span
            let ByteSpan(lo, hi) = whole
            let primary = match (I.equal((start, lo)), I.equal((stop, hi))) {
                (true, true) => matched
                _ => span
            }
            Cons(T.TypeDiagnostic("pattern.type-mismatch", primary, related, expected, found, help), rest)
        }
    }
    Nil => Nil
}
