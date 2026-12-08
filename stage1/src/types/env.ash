//! Typing environment, checked module exports, builtin typed signatures, and check state (AD-0006).
import @builtin.integer as I
import @std.core.option (Option, None, Some)
import @std.data.list (List, Nil, Cons, append)
import @stage1.source (ByteSpan)
import @stage1.resolve.ids as ID
import @stage1.types.ty as T
import @stage1.types.unify as U
import @stage1.core.core as C

/// Constructor typing record.
pub type CtorInfo = CtorInfo(ID.ConstructorId, ID.NominalId, List<ID.TypeVarRecord>, Option<T.Ty>, T.Ty)

/// Nominal type record (`Bool` = `is_newtype`).
pub type NominalInfo = NominalInfo(ID.NominalId, Bool, List<ID.TypeVarRecord>, List<ID.ConstructorId>)

/// Interface method typing record (interface params, method params, method type).
pub type MethodInfo = MethodInfo(ID.MethodId, ID.InterfaceId, List<ID.TypeVarRecord>, List<ID.TypeVarRecord>, T.Ty)

/// Interface prerequisite (`implies`) record: `(child_iface, parent_iface)`.
pub type ImpliesInfo = ImpliesInfo(ID.InterfaceId, ID.InterfaceId)

/// Implementation typing record with deterministic route ranks from `ImplFact`.
pub type ImplInfo = ImplInfo(ID.ImplId, ID.InterfaceId, List<ID.TypeVarRecord>, List<T.Ty>, List<T.ConstraintTy>, Int, Int, Int)

/// Effect operation typing record.
pub type EffectOpInfo = EffectOpInfo(ID.OperationId, ID.EffectId, List<ID.TypeVarRecord>, T.Ty)

/// Verified typed export metadata published by a checked dependency module (AD-0006, AD-0007).
pub type CheckedModuleExport = CheckedModuleExport(
    ID.ModuleId,
    ID.ModuleSummary,
    List<NominalInfo>,
    List<CtorInfo>,
    List<MethodInfo>,
    List<ImpliesInfo>,
    List<ImplInfo>,
    List<EffectOpInfo>,
    List<(ID.BinderId, T.Scheme)>,
    C.CoreModuleFragment
)

/// Mutable-by-threading elaboration state: module id, subst, next_meta, next_synth_binder, wanted constraints, diagnostics, uses_assume, uses_effects.
pub type CheckState = CheckState(ID.ModuleId, U.Subst, Int, Int, List<T.ConstraintTy>, List<T.TypeDiagnostic>, Bool, Bool)

/// Typing environment for bidirectional elaboration.
pub type TypeEnv = TypeEnv(
    List<(ID.BinderId, T.Scheme)>,
    List<NominalInfo>,
    List<CtorInfo>,
    List<MethodInfo>,
    List<ImpliesInfo>,
    List<ImplInfo>,
    List<EffectOpInfo>,
    List<ID.NominalId>,
    T.EffectRowTy
)

pub init_state : ID.ModuleId -> CheckState
init_state mid = CheckState(mid, U.empty_subst (), 1, 100000, Nil, Nil, false, false)

pub empty_env : Unit -> TypeEnv
empty_env () = TypeEnv(Nil, Nil, Nil, Nil, Nil, Nil, Nil, Nil, T.pure_row ())

// --- CheckState helpers ---

pub state_subst : CheckState -> U.Subst
state_subst (CheckState(_, sub, _, _, _, _, _, _)) = sub

pub state_diags : CheckState -> List<T.TypeDiagnostic>
state_diags (CheckState(_, _, _, _, _, ds, _, _)) = ds

pub state_wanted : CheckState -> List<T.ConstraintTy>
state_wanted (CheckState(_, _, _, _, ws, _, _, _)) = ws

pub state_uses_assume : CheckState -> Bool
state_uses_assume (CheckState(_, _, _, _, _, _, ua, _)) = ua

pub state_uses_effects : CheckState -> Bool
state_uses_effects (CheckState(_, _, _, _, _, _, _, ue)) = ue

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

pub add_wanted : (CheckState, T.ConstraintTy) -> CheckState
add_wanted (st, c) = {
    let CheckState(mid, sub, nm, nb, ws, ds, ua, ue) = st
    CheckState(mid, sub, nm, nb, Cons(c, ws), ds, ua, ue)
}

pub add_wanted_list : (CheckState, List<T.ConstraintTy>) -> CheckState
add_wanted_list (st, cs) = {
    let CheckState(mid, sub, nm, nb, ws, ds, ua, ue) = st
    CheckState(mid, sub, nm, nb, append((cs, ws)), ds, ua, ue)
}

pub mark_assumed : CheckState -> CheckState
mark_assumed st = {
    let CheckState(mid, sub, nm, nb, ws, ds, _, ue) = st
    CheckState(mid, sub, nm, nb, ws, ds, true, ue)
}

pub mark_effectful : CheckState -> CheckState
mark_effectful st = {
    let CheckState(mid, sub, nm, nb, ws, ds, ua, _) = st
    CheckState(mid, sub, nm, nb, ws, ds, ua, true)
}

pub set_next_meta : (CheckState, Int) -> CheckState
set_next_meta (st, nm2) = {
    let CheckState(mid, sub, _, nb, ws, ds, ua, ue) = st
    CheckState(mid, sub, nm2, nb, ws, ds, ua, ue)
}

pub state_next_meta : CheckState -> Int
state_next_meta (CheckState(_, _, nm, _, _, _, _, _)) = nm

// --- Unification wrapper recording structured TypeDiagnostic ---

pub unify_or_diag : (CheckState, T.Ty, T.Ty, ByteSpan, String) -> CheckState
unify_or_diag (st, expected, found, sp, help) = {
    let sub = state_subst(st)
    match U.unify((sub, expected, found)) {
        U.UnifyOk(sub2) => set_subst((st, sub2))
        U.UnifyMismatch(ta, tb) => add_diag((st, T.diag_mismatch(("type.mismatch", sp, ta, tb, help))))
        U.UnifyOccurs(_, tb) => add_diag((st, T.diag_mismatch(("type.occurs-check", sp, expected, tb, "Recursive infinite type is not permitted"))))
        U.UnifyRowMismatch(_, _) => add_diag((st, T.diag_mismatch(("type.effect-row-mismatch", sp, expected, found, "Effect rows are incompatible"))))
    }
}

pub unify_rows_or_diag : (CheckState, T.EffectRowTy, T.EffectRowTy, ByteSpan, String) -> CheckState
unify_rows_or_diag (st, expected, found, sp, help) = {
    let sub = state_subst(st)
    match U.unify_rows((sub, expected, found)) {
        U.UnifyOk(sub2) => set_subst((st, sub2))
        _ => add_diag((st, T.diag_simple(("type.effect-row-mismatch", sp, help))))
    }
}

// --- TypeEnv lookup & extension helpers ---

pub env_bind : (TypeEnv, ID.BinderId, T.Scheme) -> TypeEnv
env_bind (env, bid, sch) = {
    let TypeEnv(bs, ns, cs, ms, imp_pre, imps, ops, scopes, row) = env
    TypeEnv(Cons((bid, sch), bs), ns, cs, ms, imp_pre, imps, ops, scopes, row)
}

pub env_bind_many : (TypeEnv, List<(ID.BinderId, T.Scheme)>) -> TypeEnv
env_bind_many (env, new_bs) = {
    let TypeEnv(bs, ns, cs, ms, imp_pre, imps, ops, scopes, row) = env
    TypeEnv(append((new_bs, bs)), ns, cs, ms, imp_pre, imps, ops, scopes, row)
}

pub env_add_nominal : (TypeEnv, NominalInfo) -> TypeEnv
env_add_nominal (env, ni) = {
    let TypeEnv(bs, ns, cs, ms, imp_pre, imps, ops, scopes, row) = env
    TypeEnv(bs, Cons(ni, ns), cs, ms, imp_pre, imps, ops, scopes, row)
}

pub env_add_ctor : (TypeEnv, CtorInfo) -> TypeEnv
env_add_ctor (env, ci) = {
    let TypeEnv(bs, ns, cs, ms, imp_pre, imps, ops, scopes, row) = env
    TypeEnv(bs, ns, Cons(ci, cs), ms, imp_pre, imps, ops, scopes, row)
}

pub env_add_method : (TypeEnv, MethodInfo) -> TypeEnv
env_add_method (env, mi) = {
    let TypeEnv(bs, ns, cs, ms, imp_pre, imps, ops, scopes, row) = env
    TypeEnv(bs, ns, cs, Cons(mi, ms), imp_pre, imps, ops, scopes, row)
}

pub env_add_impl : (TypeEnv, ImplInfo) -> TypeEnv
env_add_impl (env, ii) = {
    let TypeEnv(bs, ns, cs, ms, imp_pre, imps, ops, scopes, row) = env
    TypeEnv(bs, ns, cs, ms, imp_pre, Cons(ii, imps), ops, scopes, row)
}

pub env_add_eff_op : (TypeEnv, EffectOpInfo) -> TypeEnv
env_add_eff_op (env, oi) = {
    let TypeEnv(bs, ns, cs, ms, imp_pre, imps, ops, scopes, row) = env
    TypeEnv(bs, ns, cs, ms, imp_pre, imps, Cons(oi, ops), scopes, row)
}

pub env_push_scope : (TypeEnv, ID.NominalId) -> TypeEnv
env_push_scope (env, sid) = {
    let TypeEnv(bs, ns, cs, ms, imp_pre, imps, ops, scopes, row) = env
    TypeEnv(bs, ns, cs, ms, imp_pre, imps, ops, Cons(sid, scopes), row)
}

pub env_with_row : (TypeEnv, T.EffectRowTy) -> TypeEnv
env_with_row (env, row) = {
    let TypeEnv(bs, ns, cs, ms, imp_pre, imps, ops, scopes, _) = env
    TypeEnv(bs, ns, cs, ms, imp_pre, imps, ops, scopes, row)
}

pub env_row : TypeEnv -> T.EffectRowTy
env_row (TypeEnv(_, _, _, _, _, _, _, _, row)) = row

pub env_impls : TypeEnv -> List<ImplInfo>
env_impls (TypeEnv(_, _, _, _, _, imps, _, _, _)) = imps

pub env_ctors : TypeEnv -> List<CtorInfo>
env_ctors (TypeEnv(_, _, cs, _, _, _, _, _, _)) = cs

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
lookup_binder (TypeEnv(bs, _, _, _, _, _, _, _, _), bid) = lookup_binder_list((bid, bs))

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
lookup_ctor (TypeEnv(_, _, cs, _, _, _, _, _, _), cid) = lookup_ctor_list((cid, cs))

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
lookup_nominal (TypeEnv(_, ns, _, _, _, _, _, _, _), nid) = lookup_nominal_list((nid, ns))

lookup_method_list : (ID.MethodId, List<MethodInfo>) -> Option<MethodInfo>
lookup_method_list (mid, xs) = match xs {
    Nil => None
    Cons(mi, rest) => {
        let MethodInfo(other, _, _, _, _) = mi
        match ID.method_id_equal((other, mid)) {
            true => Some(mi)
            false => lookup_method_list((mid, rest))
        }
    }
}

pub lookup_method : (TypeEnv, ID.MethodId) -> Option<MethodInfo>
lookup_method (TypeEnv(_, _, _, ms, _, _, _, _, _), mid) = lookup_method_list((mid, ms))

/// Installs verified dependency exports into the typing environment (AD-0006).
pub install_exports : (TypeEnv, List<CheckedModuleExport>) -> TypeEnv
install_exports (env, exports) = match exports {
    Nil => env
    Cons(exp, rest) => {
        let CheckedModuleExport(_, _, ns, cs, ms, imp_pre, imps, ops, bs, _) = exp
        let TypeEnv(ebs, ens, ecs, ems, epre, eimps, eops, scopes, row) = env
        let env2 = TypeEnv(
            append((bs, ebs)),
            append((ns, ens)),
            append((cs, ecs)),
            append((ms, ems)),
            append((imp_pre, epre)),
            append((imps, eimps)),
            append((ops, eops)),
            scopes,
            row
        )
        install_exports((env2, rest))
    }
}

/// Installs compiler-owned `@builtin.integer`, `@builtin.bytes`, and `@builtin.string` typed signatures.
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
    env_bind((b12, ID.BinderId(str_mid, 4), T.mono_scheme(T.ty_fun_pure((str_pair, bool_t)))))
}
