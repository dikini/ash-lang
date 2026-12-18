//! Shared pattern typing, exhaustiveness, and redundancy checking for clauses and matches (AD-0006).
import @builtin.integer as I
import @std.core.option (Option, None, Some)
import @std.core.ord (Ordering, Gt, compare_int)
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

type Coverage =
    Covered(Int)
    | Uncovered(Int)
    | CoverageLimit

type CoverageContext = CoverageContext(E.TypeEnv, U.Subst, ByteSpan)

charge_rows : (List<List<C.CorePattern>>, Int) -> Option<Int>
charge_rows (rows, used) = {
    let next = count_rows((rows, I.add((used, 1))))
    match compare_int((next, 1000000)) {
        Gt => None
        _ => Some(next)
    }
}

count_rows : (List<List<C.CorePattern>>, Int) -> Int
count_rows (rows, acc) = match rows {
    Nil => acc
    Cons(_, rest) => count_rows((rest, I.add((acc, 1))))
}

matrix_covers : (CoverageContext, List<List<C.CorePattern>>, List<T.Ty>, List<C.CorePattern>, Int) -> Coverage
matrix_covers (ctx, rows, tys, query, fuel) = match rows {
    Nil => Uncovered(fuel)
    Cons(_, _) => match tys {
        Nil => Covered(fuel)
        Cons(ty, trest) => match query {
            Nil => CoverageLimit
            Cons(pat, prest) => inspect_column((ctx, rows, ty, trest, pat, prest, fuel))
        }
    }
}

inspect_column : (CoverageContext, List<List<C.CorePattern>>, T.Ty, List<T.Ty>, C.CorePattern, List<C.CorePattern>, Int) -> Coverage
inspect_column (ctx, rows, ty, trest, pat, prest, fuel) = match charge_rows((rows, fuel)) {
    None => CoverageLimit
    Some(next) => matrix_covers_head((ctx, rows, ty, trest, pat, prest, next))
}

matrix_covers_head : (CoverageContext, List<List<C.CorePattern>>, T.Ty, List<T.Ty>, C.CorePattern, List<C.CorePattern>, Int) -> Coverage
matrix_covers_head (ctx, rows, ty, trest, pat, prest, fuel) = match col0_all_wild(rows) {
    true => matrix_covers((ctx, drop_col0_rows(rows), trest, prest, fuel))
    false => {
        let CoverageContext(_, sub, _) = ctx
        matrix_covers_split((ctx, rows, U.apply_subst_ty((sub, ty)), trest, pat, prest, fuel))
    }
}

matrix_covers_split : (CoverageContext, List<List<C.CorePattern>>, T.Ty, List<T.Ty>, C.CorePattern, List<C.CorePattern>, Int) -> Coverage
matrix_covers_split (ctx, rows, ty, trest, pat, prest, fuel) = {
    let CoverageContext(_, _, sp) = ctx
    match ty {
        T.TyError => Uncovered(fuel)
        T.TyTuple(items) => match specialize_tuple_one((pat, prest, items, sp)) {
            None => Covered(fuel)
            Some(query) => matrix_covers((ctx, specialize_tuple_rows((rows, items, sp)), append((items, trest)), query, fuel))
        }
        T.TyPrim(A.PrimUnit) => matrix_covers((ctx, drop_col0_rows(rows), trest, prest, fuel))
        T.TyPrim(A.PrimBool) => matrix_covers_bool_col((ctx, rows, trest, pat, prest, fuel))
        T.TyNominal(nid, args) => matrix_covers_nominal_col((ctx, nid, args, rows, trest, pat, prest, fuel))
        _ => matrix_covers((ctx, default_matrix(rows), trest, prest, fuel))
    }
}

matrix_covers_bool_col : (CoverageContext, List<List<C.CorePattern>>, List<T.Ty>, C.CorePattern, List<C.CorePattern>, Int) -> Coverage
matrix_covers_bool_col (ctx, rows, trest, pat, prest, fuel) = match pat {
    C.CPatBool(b, _, _) => matrix_covers_bool((ctx, b, rows, trest, pat, prest, fuel))
    _ => match matrix_covers_bool((ctx, true, rows, trest, pat, prest, fuel)) {
        Covered(next) => matrix_covers_bool((ctx, false, rows, trest, pat, prest, next))
        result => result
    }
}

matrix_covers_nominal_col : (CoverageContext, ID.NominalId, List<T.Ty>, List<List<C.CorePattern>>, List<T.Ty>, C.CorePattern, List<C.CorePattern>, Int) -> Coverage
matrix_covers_nominal_col (ctx, nid, args, rows, trest, pat, prest, fuel) = {
    let CoverageContext(env, _, _) = ctx
    match pat {
        C.CPatConstructor(cid, _, _, _) => match I.equal((fuel, 1000000)) {
            true => CoverageLimit
            false => check_single_ctor((ctx, cid, args, rows, trest, pat, prest, I.add((fuel, 1))))
        }
        _ => match E.lookup_nominal((env, nid)) {
            Some(E.NominalInfo(_, _, _, Cons(cid, rest))) => matrix_covers_ctors((ctx, Cons(cid, rest), args, rows, trest, pat, prest, fuel))
            _ => matrix_covers((ctx, default_matrix(rows), trest, prest, fuel))
        }
    }
}

check_single_ctor : (CoverageContext, ID.ConstructorId, List<T.Ty>, List<List<C.CorePattern>>, List<T.Ty>, C.CorePattern, List<C.CorePattern>, Int) -> Coverage
check_single_ctor (ctx, cid, args, rows, trest, pat, prest, fuel) = {
    let CoverageContext(env, _, sp) = ctx
    let payload = ctor_payload_for_args((env, cid, args))
    match specialize_ctor_row((cid, payload, pat, prest, sp)) {
        None => Covered(fuel)
        Some(query) => {
            let tys = match payload {
                None => trest
                Some(pty) => Cons(pty, trest)
            }
            matrix_covers((ctx, specialize_ctor_rows((cid, payload, rows, sp)), tys, query, fuel))
        }
    }
}

matrix_covers_bool : (CoverageContext, Bool, List<List<C.CorePattern>>, List<T.Ty>, C.CorePattern, List<C.CorePattern>, Int) -> Coverage
matrix_covers_bool (ctx, b, rows, trest, pat, prest, fuel) = match specialize_bool_one((b, pat, prest)) {
    None => Covered(fuel)
    Some(query) => matrix_covers((ctx, specialize_bool_rows((b, rows)), trest, query, fuel))
}

matrix_covers_ctors : (CoverageContext, List<ID.ConstructorId>, List<T.Ty>, List<List<C.CorePattern>>, List<T.Ty>, C.CorePattern, List<C.CorePattern>, Int) -> Coverage
matrix_covers_ctors (ctx, cids, args, rows, trest, pat, prest, fuel) = match cids {
    Nil => Covered(fuel)
    Cons(cid, rest) => match I.equal((fuel, 1000000)) {
        true => CoverageLimit
        false => check_ctor_column((ctx, cid, rest, args, rows, trest, pat, prest, I.add((fuel, 1))))
    }
}

check_ctor_column : (CoverageContext, ID.ConstructorId, List<ID.ConstructorId>, List<T.Ty>, List<List<C.CorePattern>>, List<T.Ty>, C.CorePattern, List<C.CorePattern>, Int) -> Coverage
check_ctor_column (ctx, cid, rest, args, rows, trest, pat, prest, fuel) = {
    let CoverageContext(env, _, sp) = ctx
    let payload = ctor_payload_for_args((env, cid, args))
    let relation = match specialize_ctor_row((cid, payload, pat, prest, sp)) {
        None => Covered(fuel)
        Some(query) => {
            let tys = match payload {
                None => trest
                Some(pty) => Cons(pty, trest)
            }
            matrix_covers((ctx, specialize_ctor_rows((cid, payload, rows, sp)), tys, query, fuel))
        }
    }
    match relation {
        Covered(next) => matrix_covers_ctors((ctx, rest, args, rows, trest, pat, prest, next))
        result => result
    }
}

coverage_limit : (E.CheckState, ByteSpan) -> E.CheckState
coverage_limit (st, sp) = E.add_diag((st, T.diag_simple(("internal.resource.coverage", sp, "Pattern coverage work limit exhausted"))))

/// Previous rows and remaining work for one source clause group.
pub type CoverageRows = CoverageRows(List<List<C.CorePattern>>, Int)

pub start_coverage : Unit -> CoverageRows
start_coverage () = CoverageRows(Nil, 0)

/// Checks a typed pattern's usefulness before checking its body.
pub add_coverage : (E.TypeEnv, E.CheckState, CoverageRows, C.CorePattern, T.Ty, ByteSpan) -> (E.CheckState, CoverageRows)
add_coverage (env, st, coverage, pat, ty, sp) = match E.state_diags(st) {
    Cons(_, _) => (st, coverage)
    Nil => add_useful_row((CoverageContext(env, E.state_subst(st), sp), st, coverage, Cons(pat, Nil), ty))
}

add_useful_row : (CoverageContext, E.CheckState, CoverageRows, List<C.CorePattern>, T.Ty) -> (E.CheckState, CoverageRows)
add_useful_row (ctx, st, coverage, row, ty) = {
    let CoverageRows(rows, fuel) = coverage
    let CoverageContext(_, _, sp) = ctx
    match matrix_covers((ctx, rows, Cons(ty, Nil), row, fuel)) {
        Covered(_) => {
            let checked = E.add_diag((st, T.diag_simple(("coverage.redundant-case", sp, "Earlier arms already cover this pattern"))))
            (checked, CoverageRows(rows, fuel))
        }
        Uncovered(next) => (st, CoverageRows(Cons(row, rows), next))
        CoverageLimit => (coverage_limit((st, sp)), CoverageRows(rows, 1000000))
    }
}

/// Checks completeness after the ordered source rows have been checked.
pub finish_coverage : (E.TypeEnv, E.CheckState, CoverageRows, T.Ty, ByteSpan) -> E.CheckState
finish_coverage (env, st, coverage, ty, sp) = match E.state_diags(st) {
    Cons(_, _) => st
    Nil => check_exhaustive_rows((CoverageContext(env, E.state_subst(st), sp), st, coverage, ty))
}

check_exhaustive_rows : (CoverageContext, E.CheckState, CoverageRows, T.Ty) -> E.CheckState
check_exhaustive_rows (ctx, st, coverage, ty) = {
    let CoverageRows(rows, fuel) = coverage
    let CoverageContext(_, _, sp) = ctx
    let tys = Cons(ty, Nil)
    match matrix_covers((ctx, rows, tys, mk_wildcards((tys, sp)), fuel)) {
        Covered(_) => st
        Uncovered(_) => E.add_diag((st, T.diag_simple(("coverage.non-exhaustive", sp, "Patterns do not cover the entire input"))))
        CoverageLimit => coverage_limit((st, sp))
    }
}

/// Checks already-typed match arms as one clause group.
pub check_coverage : (E.TypeEnv, E.CheckState, List<C.CoreMatchArm>, T.Ty, ByteSpan) -> E.CheckState
check_coverage (env, st, arms, ty, sp) = {
    let (checked, rows) = check_rows((env, st, arms, ty, start_coverage ()))
    finish_coverage((env, checked, rows, ty, sp))
}

check_rows : (E.TypeEnv, E.CheckState, List<C.CoreMatchArm>, T.Ty, CoverageRows) -> (E.CheckState, CoverageRows)
check_rows (env, st, arms, ty, rows) = match arms {
    Nil => (st, rows)
    Cons(arm, rest) => {
        let C.CoreMatchArm(pat, _, prov) = arm
        let (checked, next) = add_coverage((env, st, rows, pat, ty, C.prov_span(prov)))
        check_rows((env, checked, rest, ty, next))
    }
}

/// Checks that a local binding's pattern covers the complete initializer type.
pub check_binding_coverage : (E.TypeEnv, E.CheckState, C.CorePattern, T.Ty, ByteSpan) -> E.CheckState
check_binding_coverage (env, st, pat, ty, sp) = match E.state_diags(st) {
    Cons(_, _) => st
    Nil => {
        let ctx = CoverageContext(env, E.state_subst(st), sp)
        let tys = Cons(ty, Nil)
        let rows = Cons(Cons(pat, Nil), Nil)
        match matrix_covers((ctx, rows, tys, mk_wildcards((tys, sp)), 0)) {
            Covered(_) => st
            Uncovered(_) => E.add_diag((st, T.diag_simple(("pattern.refutable-binding", sp, "A let pattern must cover its entire initializer type"))))
            CoverageLimit => coverage_limit((st, sp))
        }
    }
}
