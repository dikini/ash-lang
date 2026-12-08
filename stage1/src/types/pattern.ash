//! Shared pattern typing, exhaustiveness, and redundancy checking for clauses and matches (AD-0006).
import @std.core.option (Option, None, Some)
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
        let (inst_res, _, nm2) = U.instantiate_scheme((T.Scheme(tvs, Nil, res_ty), E.state_next_meta(st)))
        let st1 = E.set_next_meta((st, nm2))
        let st2 = E.unify_or_diag((st1, expected_ty, inst_res, sp, "Constructor pattern type disagrees with scrutinee"))
        check_ctor_payload((env, st2, cid, tvs, payload_opt, subpats, expected_ty, sp, origin))
    }
}

check_ctor_payload : (E.TypeEnv, E.CheckState, ID.ConstructorId, List<ID.TypeVarRecord>, Option<T.Ty>, List<R.ResolvedPattern>, T.Ty, ByteSpan, C.CoreOrigin) -> (C.CorePattern, List<(ID.BinderId, T.Scheme)>, E.CheckState)
check_ctor_payload (env, st, cid, tvs, payload_opt, subpats, expected_ty, sp, origin) = match payload_opt {
    None => match subpats {
        Nil => {
            let ty = U.apply_subst_ty((E.state_subst(st), expected_ty))
            (C.CPatConstructor(cid, Nil, ty, C.CoreProvenance(sp, origin)), Nil, st)
        }
        Cons(_, _) => {
            let st2 = E.add_diag((st, T.diag_simple(("type.pattern-arity", sp, "Nullary constructor pattern cannot carry arguments"))))
            (C.CPatConstructor(cid, Nil, T.TyError, C.CoreProvenance(sp, origin)), Nil, st2)
        }
    }
    Some(payload_ty) => {
        let (inst_payload, _, nm2) = U.instantiate_scheme((T.Scheme(tvs, Nil, payload_ty), E.state_next_meta(st)))
        let st1 = E.set_next_meta((st, nm2))
        check_ctor_payload_args((env, st1, cid, inst_payload, subpats, expected_ty, sp, origin))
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

has_irrefutable : List<C.CorePattern> -> Bool
has_irrefutable ps = match ps {
    Nil => false
    Cons(p, rest) => match is_irrefutable(p) {
        true => true
        false => has_irrefutable(rest)
    }
}

bool_eq : (Bool, Bool) -> Bool
bool_eq (true, true) = true
bool_eq (false, false) = true
bool_eq _ = false

has_bool_pat : (Bool, List<C.CorePattern>) -> Bool
has_bool_pat (target, ps) = match ps {
    Nil => false
    Cons(p, rest) => match p {
        C.CPatBool(b, _, _) => match bool_eq((target, b)) {
            true => true
            false => has_bool_pat((target, rest))
        }
        _ => has_bool_pat((target, rest))
    }
}

has_ctor_pat : (ID.ConstructorId, List<C.CorePattern>) -> Bool
has_ctor_pat (cid, ps) = match ps {
    Nil => false
    Cons(p, rest) => match p {
        C.CPatConstructor(other, _, _, _) => match ID.constructor_id_equal((cid, other)) {
            true => true
            false => has_ctor_pat((cid, rest))
        }
        _ => has_ctor_pat((cid, rest))
    }
}

all_ctors_covered : (List<ID.ConstructorId>, List<C.CorePattern>) -> Bool
all_ctors_covered (cids, ps) = match cids {
    Nil => true
    Cons(cid, rest) => match has_ctor_pat((cid, ps)) {
        true => all_ctors_covered((rest, ps))
        false => false
    }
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
check_exhaustive_by_ty (env, st, ps, scrut_ty, sp) = match has_irrefutable(ps) {
    true => st
    false => match U.apply_subst_ty((E.state_subst(st), scrut_ty)) {
        T.TyPrim(p) => check_exhaustive_prim((st, ps, p, sp))
        T.TyNominal(nid, _) => check_exhaustive_nominal((env, st, ps, nid, sp))
        T.TyError => st
        _ => E.add_diag((st, T.diag_simple(("type.non-exhaustive", sp, "Pattern match is not exhaustive; add a wildcard or cover all cases"))))
    }
}

check_exhaustive_prim : (E.CheckState, List<C.CorePattern>, A.PrimitiveType, ByteSpan) -> E.CheckState
check_exhaustive_prim (st, ps, prim, sp) = match prim {
    A.PrimBool => match has_bool_pat((true, ps)) {
        true => match has_bool_pat((false, ps)) {
            true => st
            false => E.add_diag((st, T.diag_simple(("type.non-exhaustive", sp, "Bool pattern match does not cover `false`"))))
        }
        false => E.add_diag((st, T.diag_simple(("type.non-exhaustive", sp, "Bool pattern match does not cover `true`"))))
    }
    A.PrimUnit => E.add_diag((st, T.diag_simple(("type.non-exhaustive", sp, "Unit pattern match has no covering case"))))
    _ => E.add_diag((st, T.diag_simple(("type.non-exhaustive", sp, "Primitive pattern match requires a wildcard fallback"))))
}

check_exhaustive_nominal : (E.TypeEnv, E.CheckState, List<C.CorePattern>, ID.NominalId, ByteSpan) -> E.CheckState
check_exhaustive_nominal (env, st, ps, nid, sp) = match E.lookup_nominal((env, nid)) {
    None => E.add_diag((st, T.diag_simple(("type.non-exhaustive", sp, "Nominal pattern match requires a wildcard fallback"))))
    Some(ni) => {
        let E.NominalInfo(_, _, _, cids) = ni
        match cids {
            Nil => E.add_diag((st, T.diag_simple(("type.non-exhaustive", sp, "Opaque or abstract nominal match requires a wildcard fallback"))))
            Cons(_, _) => match all_ctors_covered((cids, ps)) {
                true => st
                false => E.add_diag((st, T.diag_simple(("type.non-exhaustive", sp, "Pattern match does not cover all constructors of the nominal type"))))
            }
        }
    }
}

/// Shared coverage rule called by both equational clauses and explicit `match` expressions (AD-0006).
pub check_coverage : (E.TypeEnv, E.CheckState, List<C.CorePattern>, T.Ty, ByteSpan) -> E.CheckState
check_coverage (env, st, ps, scrut_ty, sp) = {
    let st1 = check_redundancy((ps, false, st))
    check_exhaustive_by_ty((env, st1, ps, scrut_ty, sp))
}
