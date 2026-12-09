//! Shared pattern typing, exhaustiveness, and redundancy checking for clauses and matches (AD-0006).
import @builtin.integer as I
import @std.core.option (Option, None, Some)
import @std.core.ord (sub_int)
import @std.data.list (List, Nil, Cons, append, reverse)
import @stage1.source (ByteSpan)
import @stage1.surface.ast as A
import @stage1.resolve.ids as ID
import @stage1.resolve.resolved as R
import @stage1.types.ty as T
import @stage1.types.unify as U
import @stage1.types.env as E
import @stage1.core.core as C

/// Checks a resolved pattern against `expected_ty`, producing a typed `CorePattern` and bound variable schemes.
pub check_pattern : (E.TypeEnv, E.CheckState, R.ResolvedPattern, T.Ty, C.CoreOrigin) -> (C.CorePattern, List<(ID.BinderId, T.Scheme)>, E.CheckState)
check_pattern (env, st, pat, expected_ty, origin) = match pat {
    R.RPatWildcard(sp) => {
        let ty = U.apply_subst_ty((E.state_subst(st), expected_ty))
        (C.CPatWildcard(ty, C.CoreProvenance(sp, origin)), Nil, st)
    }
    R.RPatBool(b, sp) => {
        let st2 = E.unify_or_diag((st, expected_ty, T.ty_bool (), sp, "Bool pattern requires Bool scrutinee"))
        (C.CPatBool(b, T.ty_bool (), C.CoreProvenance(sp, origin)), Nil, st2)
    }
    R.RPatUnit(sp) => {
        let st2 = E.unify_or_diag((st, expected_ty, T.ty_unit (), sp, "Unit pattern requires Unit scrutinee"))
        (C.CPatUnit(T.ty_unit (), C.CoreProvenance(sp, origin)), Nil, st2)
    }
    R.RPatVar(bid, name, sp) => {
        let ty = U.apply_subst_ty((E.state_subst(st), expected_ty))
        (C.CPatVar(bid, name, ty, C.CoreProvenance(sp, origin)), Cons((bid, T.mono_scheme(ty)), Nil), st)
    }
    R.RPatTuple(subpats, sp) => check_tuple_pattern((env, st, subpats, expected_ty, sp, origin))
    R.RPatConstructor(cid, subpats, sp) => check_ctor_pattern((env, st, cid, subpats, expected_ty, sp, origin))
    R.RPatTyped(inner, rty, sp) => {
        let ann_ty = U.resolved_to_ty(rty)
        let st2 = E.unify_or_diag((st, expected_ty, ann_ty, sp, "Pattern type annotation disagrees with expected type"))
        check_pattern((env, st2, inner, ann_ty, origin))
    }
}

fresh_metas_for_pats : (List<R.ResolvedPattern>, E.CheckState, List<T.Ty>) -> (List<T.Ty>, E.CheckState)
fresh_metas_for_pats (ps, st, acc) = match ps {
    Nil => (reverse(acc), st)
    Cons(_, rest) => {
        let (m, st2) = E.fresh_meta(st)
        fresh_metas_for_pats((rest, st2, Cons(m, acc)))
    }
}

check_pattern_list : (E.TypeEnv, E.CheckState, List<R.ResolvedPattern>, List<T.Ty>, C.CoreOrigin, List<C.CorePattern>, List<(ID.BinderId, T.Scheme)>) -> (List<C.CorePattern>, List<(ID.BinderId, T.Scheme)>, E.CheckState)
check_pattern_list (env, st, ps, tys, origin, acc_p, acc_b) = match ps {
    Nil => (reverse(acc_p), acc_b, st)
    Cons(p, pr) => match tys {
        Nil => (reverse(acc_p), acc_b, st)
        Cons(t, tr) => {
            let (cp, bs, st2) = check_pattern((env, st, p, t, origin))
            check_pattern_list((env, st2, pr, tr, origin, Cons(cp, acc_p), append((bs, acc_b))))
        }
    }
}

check_tuple_pattern : (E.TypeEnv, E.CheckState, List<R.ResolvedPattern>, T.Ty, ByteSpan, C.CoreOrigin) -> (C.CorePattern, List<(ID.BinderId, T.Scheme)>, E.CheckState)
check_tuple_pattern (env, st, subpats, expected_ty, sp, origin) = {
    let (elem_metas, st1) = fresh_metas_for_pats((subpats, st, Nil))
    let tuple_ty = T.TyTuple(elem_metas)
    let st2 = E.unify_or_diag((st1, expected_ty, tuple_ty, sp, "Tuple pattern arity or type mismatch"))
    let resolved_elems = U.apply_subst_ty_list((E.state_subst(st2), elem_metas))
    let (cpats, binds, st3) = check_pattern_list((env, st2, subpats, resolved_elems, origin, Nil, Nil))
    let final_ty = U.apply_subst_ty((E.state_subst(st3), tuple_ty))
    (C.CPatTuple(cpats, final_ty, C.CoreProvenance(sp, origin)), binds, st3)
}

check_ctor_pattern : (E.TypeEnv, E.CheckState, ID.ConstructorId, List<R.ResolvedPattern>, T.Ty, ByteSpan, C.CoreOrigin) -> (C.CorePattern, List<(ID.BinderId, T.Scheme)>, E.CheckState)
check_ctor_pattern (env, st, cid, subpats, expected_ty, sp, origin) = match E.lookup_ctor((env, cid)) {
    None => {
        let st2 = E.add_diag((st, T.diag_simple(("type.unknown-constructor", sp, "Constructor signature not found in typing environment"))))
        (C.CPatWildcard(T.TyError, C.CoreProvenance(sp, origin)), Nil, st2)
    }
    Some(ci) => {
        let E.CtorInfo(_, _, tvs, payload_opt, res_ty) = ci
        check_ctor_payload((env, st, cid, tvs, res_ty, payload_opt, subpats, expected_ty, sp, origin))
    }
}

unpack_inst_ctor : (T.Ty, T.Ty, T.Ty) -> (T.Ty, T.Ty)
unpack_inst_ctor (pair_ty, fallback_res, fallback_pay) = match pair_ty {
    T.TyTuple(xs) => match xs {
        Cons(r, rest) => match rest {
            Cons(p, _) => (r, p)
            Nil => (fallback_res, fallback_pay)
        }
        Nil => (fallback_res, fallback_pay)
    }
    _ => (fallback_res, fallback_pay)
}

check_ctor_payload : (E.TypeEnv, E.CheckState, ID.ConstructorId, List<ID.TypeVarRecord>, T.Ty, Option<T.Ty>, List<R.ResolvedPattern>, T.Ty, ByteSpan, C.CoreOrigin) -> (C.CorePattern, List<(ID.BinderId, T.Scheme)>, E.CheckState)
check_ctor_payload (env, st, cid, tvs, res_ty, payload_opt, subpats, expected_ty, sp, origin) = match payload_opt {
    None => {
        let (inst_res, _, nm2) = U.instantiate_scheme((T.Scheme(tvs, Nil, res_ty), E.state_next_meta(st)))
        let st1 = E.set_next_meta((st, nm2))
        let st2 = E.unify_or_diag((st1, expected_ty, inst_res, sp, "Constructor pattern type disagrees with scrutinee"))
        match subpats {
            Nil => {
                let ty = U.apply_subst_ty((E.state_subst(st2), expected_ty))
                (C.CPatConstructor(cid, Nil, ty, C.CoreProvenance(sp, origin)), Nil, st2)
            }
            Cons(_, _) => {
                let st3 = E.add_diag((st2, T.diag_simple(("type.pattern-arity", sp, "Nullary constructor pattern cannot carry arguments"))))
                (C.CPatConstructor(cid, Nil, T.TyError, C.CoreProvenance(sp, origin)), Nil, st3)
            }
        }
    }
    Some(payload_ty) => {
        let pair_ty = T.TyTuple(Cons(res_ty, Cons(payload_ty, Nil)))
        let (inst_pair, _, nm2) = U.instantiate_scheme((T.Scheme(tvs, Nil, pair_ty), E.state_next_meta(st)))
        let (inst_res, inst_payload) = unpack_inst_ctor((inst_pair, res_ty, payload_ty))
        let st1 = E.set_next_meta((st, nm2))
        let st2 = E.unify_or_diag((st1, expected_ty, inst_res, sp, "Constructor pattern type disagrees with scrutinee"))
        let resolved_payload = U.apply_subst_ty((E.state_subst(st2), inst_payload))
        check_ctor_payload_args((env, st2, cid, resolved_payload, subpats, expected_ty, sp, origin))
    }
}

check_ctor_payload_args : (E.TypeEnv, E.CheckState, ID.ConstructorId, T.Ty, List<R.ResolvedPattern>, T.Ty, ByteSpan, C.CoreOrigin) -> (C.CorePattern, List<(ID.BinderId, T.Scheme)>, E.CheckState)
check_ctor_payload_args (env, st, cid, inst_payload, subpats, expected_ty, sp, origin) = match subpats {
    Nil => {
        let st2 = E.add_diag((st, T.diag_simple(("type.pattern-arity", sp, "Constructor pattern requires a payload"))))
        (C.CPatConstructor(cid, Nil, T.TyError, C.CoreProvenance(sp, origin)), Nil, st2)
    }
    Cons(p, rest) => match rest {
        Nil => {
            let (cp, bs, st2) = check_pattern((env, st, p, inst_payload, origin))
            let ty = U.apply_subst_ty((E.state_subst(st2), expected_ty))
            (C.CPatConstructor(cid, Cons(cp, Nil), ty, C.CoreProvenance(sp, origin)), bs, st2)
        }
        Cons(_, _) => match U.apply_subst_ty((E.state_subst(st), inst_payload)) {
            T.TyTuple(elem_tys) => {
                let (cpats, bs, st2) = check_pattern_list((env, st, subpats, elem_tys, origin, Nil, Nil))
                let ty = U.apply_subst_ty((E.state_subst(st2), expected_ty))
                (C.CPatConstructor(cid, cpats, ty, C.CoreProvenance(sp, origin)), bs, st2)
            }
            _ => {
                let st2 = E.add_diag((st, T.diag_simple(("type.pattern-arity", sp, "Too many arguments in constructor pattern"))))
                (C.CPatConstructor(cid, Nil, T.TyError, C.CoreProvenance(sp, origin)), Nil, st2)
            }
        }
    }
}

// --- Shared exhaustiveness and redundancy coverage checking (AD-0006) ---

is_irrefutable : C.CorePattern -> Bool
is_irrefutable pat = match pat {
    C.CPatWildcard(_, _) => true
    C.CPatVar(_, _, _, _) => true
    C.CPatUnit(_, _) => true
    C.CPatTuple(ps, _, _) => all_irrefutable(ps)
    _ => false
}

all_irrefutable : List<C.CorePattern> -> Bool
all_irrefutable ps = match ps {
    Nil => true
    Cons(p, rest) => match is_irrefutable(p) {
        true => all_irrefutable(rest)
        false => false
    }
}

bool_eq : (Bool, Bool) -> Bool
bool_eq (true, true) = true
bool_eq (false, false) = true
bool_eq _ = false

is_wild_or_var : C.CorePattern -> Bool
is_wild_or_var pat = match pat {
    C.CPatWildcard(_, _) => true
    C.CPatVar(_, _, _, _) => true
    _ => false
}

mk_wildcards : (List<T.Ty>, ByteSpan) -> List<C.CorePattern>
mk_wildcards (tys, sp) = match tys {
    Nil => Nil
    Cons(t, rest) => Cons(C.CPatWildcard(t, C.CoreProvenance(sp, C.OriginSynthetic)), mk_wildcards((rest, sp)))
}

zip_tv_subs : (List<ID.TypeVarRecord>, List<T.Ty>) -> List<(ID.TypeVariableId, T.Ty)>
zip_tv_subs (tvs, args) = match tvs {
    Nil => Nil
    Cons(r, tr) => match args {
        Nil => Nil
        Cons(a, ar) => {
            let ID.TypeVarRecord(tv, _, _, _) = r
            Cons((tv, a), zip_tv_subs((tr, ar)))
        }
    }
}

specialize_tuple_one : (C.CorePattern, List<C.CorePattern>, List<T.Ty>, ByteSpan) -> Option<List<C.CorePattern>>
specialize_tuple_one (p0, prest, elem_tys, sp) = match p0 {
    C.CPatTuple(subps, _, _) => Some(append((subps, prest)))
    _ => match is_wild_or_var(p0) {
        true => Some(append((mk_wildcards((elem_tys, sp)), prest)))
        false => None
    }
}

specialize_tuple_rows : (List<List<C.CorePattern>>, List<T.Ty>, ByteSpan) -> List<List<C.CorePattern>>
specialize_tuple_rows (rows, elem_tys, sp) = match rows {
    Nil => Nil
    Cons(row, rest) => {
        let tail = specialize_tuple_rows((rest, elem_tys, sp))
        match row {
            Nil => tail
            Cons(p0, prest) => match specialize_tuple_one((p0, prest, elem_tys, sp)) {
                Some(r) => Cons(r, tail)
                None => tail
            }
        }
    }
}

drop_col0_rows : List<List<C.CorePattern>> -> List<List<C.CorePattern>>
drop_col0_rows rows = match rows {
    Nil => Nil
    Cons(row, rest) => match row {
        Nil => drop_col0_rows(rest)
        Cons(_, prest) => Cons(prest, drop_col0_rows(rest))
    }
}

default_matrix : List<List<C.CorePattern>> -> List<List<C.CorePattern>>
default_matrix rows = match rows {
    Nil => Nil
    Cons(row, rest) => {
        let tail = default_matrix(rest)
        match row {
            Nil => tail
            Cons(p0, prest) => match is_wild_or_var(p0) {
                true => Cons(prest, tail)
                false => tail
            }
        }
    }
}

specialize_bool_one : (Bool, C.CorePattern, List<C.CorePattern>) -> Option<List<C.CorePattern>>
specialize_bool_one (target, p0, prest) = match p0 {
    C.CPatBool(b, _, _) => match bool_eq((target, b)) {
        true => Some(prest)
        false => None
    }
    _ => match is_wild_or_var(p0) {
        true => Some(prest)
        false => None
    }
}

specialize_bool_rows : (Bool, List<List<C.CorePattern>>) -> List<List<C.CorePattern>>
specialize_bool_rows (target, rows) = match rows {
    Nil => Nil
    Cons(row, rest) => {
        let tail = specialize_bool_rows((target, rest))
        match row {
            Nil => tail
            Cons(p0, prest) => match specialize_bool_one((target, p0, prest)) {
                Some(r) => Cons(r, tail)
                None => tail
            }
        }
    }
}

normalize_ctor_subpats : (List<C.CorePattern>, Option<T.Ty>, ByteSpan) -> List<C.CorePattern>
normalize_ctor_subpats (subpats, payload_opt, sp) = match payload_opt {
    None => Nil
    Some(pty) => normalize_ctor_payload_list((subpats, pty, sp))
}

normalize_ctor_payload_list : (List<C.CorePattern>, T.Ty, ByteSpan) -> List<C.CorePattern>
normalize_ctor_payload_list (subpats, pty, sp) = match subpats {
    Nil => Cons(C.CPatWildcard(pty, C.CoreProvenance(sp, C.OriginSynthetic)), Nil)
    Cons(p, rest) => match rest {
        Nil => Cons(p, Nil)
        Cons(_, _) => Cons(C.CPatTuple(subpats, pty, C.CoreProvenance(sp, C.OriginSynthetic)), Nil)
    }
}

specialize_ctor_row : (ID.ConstructorId, Option<T.Ty>, C.CorePattern, List<C.CorePattern>, ByteSpan) -> Option<List<C.CorePattern>>
specialize_ctor_row (cid, payload_opt, p0, prest, sp) = match p0 {
    C.CPatConstructor(other, subpats, _, _) => match ID.constructor_id_equal((cid, other)) {
        true => Some(append((normalize_ctor_subpats((subpats, payload_opt, sp)), prest)))
        false => None
    }
    _ => match is_wild_or_var(p0) {
        true => match payload_opt {
            None => Some(prest)
            Some(pty) => Some(Cons(C.CPatWildcard(pty, C.CoreProvenance(sp, C.OriginSynthetic)), prest))
        }
        false => None
    }
}

specialize_ctor_rows : (ID.ConstructorId, Option<T.Ty>, List<List<C.CorePattern>>, ByteSpan) -> List<List<C.CorePattern>>
specialize_ctor_rows (cid, payload_opt, rows, sp) = match rows {
    Nil => Nil
    Cons(row, rest) => {
        let tail = specialize_ctor_rows((cid, payload_opt, rest, sp))
        match row {
            Nil => tail
            Cons(p0, prest) => match specialize_ctor_row((cid, payload_opt, p0, prest, sp)) {
                Some(r) => Cons(r, tail)
                None => tail
            }
        }
    }
}

ctor_payload_for_args : (E.TypeEnv, ID.ConstructorId, List<T.Ty>) -> Option<T.Ty>
ctor_payload_for_args (env, cid, ty_args) = match E.lookup_ctor((env, cid)) {
    None => None
    Some(ci) => {
        let E.CtorInfo(_, _, tvs, payload_opt, _) = ci
        match payload_opt {
            None => None
            Some(pty) => Some(U.subst_tv_ty((zip_tv_subs((tvs, ty_args)), Nil, pty)))
        }
    }
}

matrix_covers_ctors : (E.TypeEnv, U.Subst, List<ID.ConstructorId>, List<T.Ty>, List<List<C.CorePattern>>, List<T.Ty>, ByteSpan, Int) -> Bool
matrix_covers_ctors (env, sub, cids, ty_args, rows, trest, sp, fuel) = match cids {
    Nil => true
    Cons(cid, rest) => {
        let p_opt = ctor_payload_for_args((env, cid, ty_args))
        let spec_rows = specialize_ctor_rows((cid, p_opt, rows, sp))
        let next_tys = match p_opt {
            None => trest
            Some(pty) => Cons(pty, trest)
        }
        match matrix_covers((env, sub, spec_rows, next_tys, sp, sub_int((fuel, 1)))) {
            true => matrix_covers_ctors((env, sub, rest, ty_args, rows, trest, sp, fuel))
            false => false
        }
    }
}

matrix_covers_prim : (E.TypeEnv, U.Subst, A.PrimitiveType, List<List<C.CorePattern>>, List<T.Ty>, ByteSpan, Int) -> Bool
matrix_covers_prim (env, sub, prim, rows, trest, sp, fuel) = match prim {
    A.PrimUnit => matrix_covers((env, sub, drop_col0_rows(rows), trest, sp, sub_int((fuel, 1))))
    A.PrimBool => match matrix_covers((env, sub, specialize_bool_rows((true, rows)), trest, sp, sub_int((fuel, 1)))) {
        true => matrix_covers((env, sub, specialize_bool_rows((false, rows)), trest, sp, sub_int((fuel, 1))))
        false => false
    }
    _ => matrix_covers((env, sub, default_matrix(rows), trest, sp, sub_int((fuel, 1))))
}

matrix_covers_nominal : (E.TypeEnv, U.Subst, ID.NominalId, List<T.Ty>, List<List<C.CorePattern>>, List<T.Ty>, ByteSpan, Int) -> Bool
matrix_covers_nominal (env, sub, nid, ty_args, rows, trest, sp, fuel) = match E.lookup_nominal((env, nid)) {
    None => matrix_covers((env, sub, default_matrix(rows), trest, sp, sub_int((fuel, 1))))
    Some(ni) => {
        let E.NominalInfo(_, _, _, cids) = ni
        match cids {
            Nil => matrix_covers((env, sub, default_matrix(rows), trest, sp, sub_int((fuel, 1))))
            Cons(_, _) => matrix_covers_ctors((env, sub, cids, ty_args, rows, trest, sp, fuel))
        }
    }
}

matrix_covers : (E.TypeEnv, U.Subst, List<List<C.CorePattern>>, List<T.Ty>, ByteSpan, Int) -> Bool
matrix_covers (env, sub, rows, tys, sp, fuel) = match rows {
    Nil => false
    Cons(_, _) => match tys {
        Nil => true
        Cons(t0, trest) => match I.equal((fuel, 0)) {
            true => true
            false => matrix_covers_head((env, sub, U.apply_subst_ty((sub, t0)), rows, trest, sp, fuel))
        }
    }
}

col0_all_wild : List<List<C.CorePattern>> -> Bool
col0_all_wild rows = match rows {
    Nil => true
    Cons(row, rest) => match row {
        Nil => col0_all_wild(rest)
        Cons(p0, _) => match is_wild_or_var(p0) {
            true => col0_all_wild(rest)
            false => false
        }
    }
}

matrix_covers_head : (E.TypeEnv, U.Subst, T.Ty, List<List<C.CorePattern>>, List<T.Ty>, ByteSpan, Int) -> Bool
matrix_covers_head (env, sub, t0, rows, trest, sp, fuel) = match col0_all_wild(rows) {
    true => matrix_covers((env, sub, drop_col0_rows(rows), trest, sp, sub_int((fuel, 1))))
    false => matrix_covers_split((env, sub, t0, rows, trest, sp, fuel))
}

matrix_covers_split : (E.TypeEnv, U.Subst, T.Ty, List<List<C.CorePattern>>, List<T.Ty>, ByteSpan, Int) -> Bool
matrix_covers_split (env, sub, t0, rows, trest, sp, fuel) = match t0 {
    T.TyError => true
    T.TyTuple(elem_tys) => {
        let exp_rows = specialize_tuple_rows((rows, elem_tys, sp))
        matrix_covers((env, sub, exp_rows, append((elem_tys, trest)), sp, sub_int((fuel, 1))))
    }
    T.TyPrim(p) => matrix_covers_prim((env, sub, p, rows, trest, sp, fuel))
    T.TyNominal(nid, ty_args) => matrix_covers_nominal((env, sub, nid, ty_args, rows, trest, sp, fuel))
    _ => matrix_covers((env, sub, default_matrix(rows), trest, sp, sub_int((fuel, 1))))
}

pats_to_rows : List<C.CorePattern> -> List<List<C.CorePattern>>
pats_to_rows ps = match ps {
    Nil => Nil
    Cons(p, rest) => Cons(Cons(p, Nil), pats_to_rows(rest))
}

check_redundancy : (List<C.CorePattern>, Bool, E.CheckState) -> E.CheckState
check_redundancy (ps, seen_catchall, st) = match ps {
    Nil => st
    Cons(p, rest) => match seen_catchall {
        true => {
            let sp = C.prov_span(C.core_pat_prov(p))
            let st2 = E.add_diag((st, T.diag_simple(("type.redundant-pattern", sp, "Pattern is unreachable because an earlier pattern already matches all remaining cases"))))
            check_redundancy((rest, true, st2))
        }
        false => check_redundancy((rest, is_irrefutable(p), st))
    }
}

check_exhaustive_by_ty : (E.TypeEnv, E.CheckState, List<C.CorePattern>, T.Ty, ByteSpan) -> E.CheckState
check_exhaustive_by_ty (env, st, ps, scrut_ty, sp) = match matrix_covers((env, E.state_subst(st), pats_to_rows(ps), Cons(scrut_ty, Nil), sp, 32)) {
    true => st
    false => E.add_diag((st, T.diag_simple(("type.non-exhaustive", sp, "Pattern match is not exhaustive; add a wildcard or cover all cases"))))
}

/// Shared coverage rule called by both equational clauses and explicit `match` expressions (AD-0006).
pub check_coverage : (E.TypeEnv, E.CheckState, List<C.CorePattern>, T.Ty, ByteSpan) -> E.CheckState
check_coverage (env, st, ps, scrut_ty, sp) = {
    let st1 = check_redundancy((ps, false, st))
    check_exhaustive_by_ty((env, st1, ps, scrut_ty, sp))
}
