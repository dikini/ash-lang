//! Isolated semantic type rules: kinding, structural equality, unification, exposure, and schemes (AD-0006).
import @builtin.integer as I
import @builtin.string as S
import @std.core.option (Option, None, Some)
import @std.data.list (List, Nil, Cons, append, reverse)
import @stage1.source (ByteSpan)
import @stage1.surface.ast as A
import @stage1.resolve.ids as ID
import @stage1.resolve.resolved as R
import @stage1.types.ty as T

/// Substitution map for local type and effect-row metavariables.
pub type Subst = Subst(List<(Int, T.Ty)>, List<(Int, T.EffectRowTy)>)

pub empty_subst : Unit -> Subst
empty_subst () = Subst(Nil, Nil)

lookup_ty_meta : (Int, List<(Int, T.Ty)>) -> Option<T.Ty>
lookup_ty_meta (id, xs) = match xs {
    Nil => None
    Cons(pair, rest) => {
        let (k, v) = pair
        match I.equal((k, id)) {
            true => Some(v)
            false => lookup_ty_meta((id, rest))
        }
    }
}

lookup_row_meta : (Int, List<(Int, T.EffectRowTy)>) -> Option<T.EffectRowTy>
lookup_row_meta (id, xs) = match xs {
    Nil => None
    Cons(pair, rest) => {
        let (k, v) = pair
        match I.equal((k, id)) {
            true => Some(v)
            false => lookup_row_meta((id, rest))
        }
    }
}

bind_ty_meta : (Subst, Int, T.Ty) -> Subst
bind_ty_meta (sub, id, ty) = {
    let Subst(ts, rs) = sub
    Subst(Cons((id, ty), ts), rs)
}

bind_row_meta : (Subst, Int, T.EffectRowTy) -> Subst
bind_row_meta (sub, id, row) = {
    let Subst(ts, rs) = sub
    Subst(ts, Cons((id, row), rs))
}

/// Constructs a normalized type-constructor application, beta-reducing partial nominal heads.
pub make_ty_app : (T.Ty, List<T.Ty>) -> T.Ty
make_ty_app (head, args) = match args {
    Nil => head
    Cons(_, _) => match head {
        T.TyNominal(nid, prefix) => T.TyNominal(nid, append((prefix, args)))
        T.TyApp(inner, prefix) => T.TyApp(inner, append((prefix, args)))
        _ => T.TyApp(head, args)
    }
}

// --- Substitution application ---

pub apply_subst_ty : (Subst, T.Ty) -> T.Ty
apply_subst_ty (sub, ty) = match ty {
    T.TyPrim(p) => T.TyPrim(p)
    T.TyNominal(nid, args) => T.TyNominal(nid, apply_subst_ty_list((sub, args)))
    T.TyApp(f, args) => make_ty_app((apply_subst_ty((sub, f)), apply_subst_ty_list((sub, args))))
    T.TyVar(tv) => T.TyVar(tv)
    T.TyMeta(id) => {
        let Subst(ts, _) = sub
        match lookup_ty_meta((id, ts)) {
            None => T.TyMeta(id)
            Some(bound) => apply_subst_ty((sub, bound))
        }
    }
    T.TyTuple(elems) => T.TyTuple(apply_subst_ty_list((sub, elems)))
    T.TyFun(dom, cod, eff) => T.TyFun(apply_subst_ty((sub, dom)), apply_subst_ty((sub, cod)), apply_subst_row((sub, eff)))
    T.TySupport(bounds, inner) => T.TySupport(bounds, apply_subst_ty((sub, inner)))
    T.TyTrace(t) => T.TyTrace(t)
    T.TyError => T.TyError
}

pub apply_subst_ty_list : (Subst, List<T.Ty>) -> List<T.Ty>
apply_subst_ty_list (sub, xs) = match xs {
    Nil => Nil
    Cons(x, rest) => Cons(apply_subst_ty((sub, x)), apply_subst_ty_list((sub, rest)))
}

apply_subst_eff_inst : (Subst, T.EffectInstanceTy) -> T.EffectInstanceTy
apply_subst_eff_inst (sub, inst) = {
    let T.EffectInstanceTy(eid, args) = inst
    T.EffectInstanceTy(eid, apply_subst_ty_list((sub, args)))
}

apply_subst_eff_list : (Subst, List<T.EffectInstanceTy>) -> List<T.EffectInstanceTy>
apply_subst_eff_list (sub, xs) = match xs {
    Nil => Nil
    Cons(x, rest) => Cons(apply_subst_eff_inst((sub, x)), apply_subst_eff_list((sub, rest)))
}

pub apply_subst_row : (Subst, T.EffectRowTy) -> T.EffectRowTy
apply_subst_row (sub, row) = {
    let T.EffectRowTy(insts, tail) = row
    let insts2 = apply_subst_eff_list((sub, insts))
    match tail {
        None => T.EffectRowTy(insts2, None)
        Some(t) => apply_subst_tail((sub, insts2, t))
    }
}

apply_subst_tail : (Subst, List<T.EffectInstanceTy>, T.EffectTailTy) -> T.EffectRowTy
apply_subst_tail (sub, insts2, t) = match t {
    T.TailRigid(tv) => T.EffectRowTy(insts2, Some(T.TailRigid(tv)))
    T.TailMeta(id) => {
        let Subst(_, rs) = sub
        match lookup_row_meta((id, rs)) {
            None => T.EffectRowTy(insts2, Some(T.TailMeta(id)))
            Some(bound_row) => {
                let T.EffectRowTy(binsts, btail) = apply_subst_row((sub, bound_row))
                T.EffectRowTy(append((insts2, binsts)), btail)
            }
        }
    }
}

pub apply_subst_constraint : (Subst, T.ConstraintTy) -> T.ConstraintTy
apply_subst_constraint (sub, c) = {
    let T.ConstraintTy(iid, args, sp) = c
    T.ConstraintTy(iid, apply_subst_ty_list((sub, args)), sp)
}

// --- Occurs check ---

pub occurs_in_ty : (Int, T.Ty) -> Bool
occurs_in_ty (id, ty) = match ty {
    T.TyPrim(_) => false
    T.TyNominal(_, args) => occurs_in_ty_list((id, args))
    T.TyApp(f, args) => match occurs_in_ty((id, f)) {
        true => true
        false => occurs_in_ty_list((id, args))
    }
    T.TyVar(_) => false
    T.TyMeta(other) => I.equal((id, other))
    T.TyTuple(elems) => occurs_in_ty_list((id, elems))
    T.TyFun(dom, cod, eff) => match occurs_in_ty((id, dom)) {
        true => true
        false => match occurs_in_ty((id, cod)) {
            true => true
            false => occurs_in_row((id, eff))
        }
    }
    T.TySupport(_, inner) => occurs_in_ty((id, inner))
    T.TyTrace(_) => false
    T.TyError => false
}

occurs_in_ty_list : (Int, List<T.Ty>) -> Bool
occurs_in_ty_list (id, xs) = match xs {
    Nil => false
    Cons(x, rest) => match occurs_in_ty((id, x)) {
        true => true
        false => occurs_in_ty_list((id, rest))
    }
}

occurs_in_row : (Int, T.EffectRowTy) -> Bool
occurs_in_row (id, row) = {
    let T.EffectRowTy(insts, _) = row
    occurs_in_eff_list((id, insts))
}

occurs_in_eff_list : (Int, List<T.EffectInstanceTy>) -> Bool
occurs_in_eff_list (id, xs) = match xs {
    Nil => false
    Cons(inst, rest) => {
        let T.EffectInstanceTy(_, args) = inst
        match occurs_in_ty_list((id, args)) {
            true => true
            false => occurs_in_eff_list((id, rest))
        }
    }
}

// --- Structural semantic type equality (AD-0006) ---

support_bound_equal : (T.SupportBoundTy, T.SupportBoundTy) -> Bool
support_bound_equal (a, b) = match a {
    T.SupportScopeTy(na) => match b {
        T.SupportScopeTy(nb) => ID.nominal_id_equal((na, nb))
        T.SupportProjTy(_) => false
    }
    T.SupportProjTy(va) => match b {
        T.SupportProjTy(vb) => ID.type_var_id_equal((va, vb))
        T.SupportScopeTy(_) => false
    }
}

support_list_equal : (List<T.SupportBoundTy>, List<T.SupportBoundTy>) -> Bool
support_list_equal (xs, ys) = match xs {
    Nil => match ys {
        Nil => true
        Cons(_, _) => false
    }
    Cons(x, xr) => match ys {
        Nil => false
        Cons(y, yr) => match support_bound_equal((x, y)) {
            true => support_list_equal((xr, yr))
            false => false
        }
    }
}

tail_ty_equal : (T.EffectTailTy, T.EffectTailTy) -> Bool
tail_ty_equal (a, b) = match a {
    T.TailRigid(va) => match b {
        T.TailRigid(vb) => ID.type_var_id_equal((va, vb))
        T.TailMeta(_) => false
    }
    T.TailMeta(ma) => match b {
        T.TailMeta(mb) => I.equal((ma, mb))
        T.TailRigid(_) => false
    }
}

tail_equal : (Option<T.EffectTailTy>, Option<T.EffectTailTy>) -> Bool
tail_equal (a, b) = match a {
    None => match b {
        None => true
        Some(_) => false
    }
    Some(ta) => match b {
        None => false
        Some(tb) => tail_ty_equal((ta, tb))
    }
}

eff_inst_equal : (T.EffectInstanceTy, T.EffectInstanceTy) -> Bool
eff_inst_equal (a, b) = {
    let T.EffectInstanceTy(ea, aa) = a
    let T.EffectInstanceTy(eb, ab) = b
    match ID.effect_id_equal((ea, eb)) {
        true => ty_list_equal((aa, ab))
        false => false
    }
}

eff_inst_in : (T.EffectInstanceTy, List<T.EffectInstanceTy>) -> Bool
eff_inst_in (inst, xs) = match xs {
    Nil => false
    Cons(x, rest) => match eff_inst_equal((inst, x)) {
        true => true
        false => eff_inst_in((inst, rest))
    }
}

eff_subset : (List<T.EffectInstanceTy>, List<T.EffectInstanceTy>) -> Bool
eff_subset (xs, ys) = match xs {
    Nil => true
    Cons(x, rest) => match eff_inst_in((x, ys)) {
        true => eff_subset((rest, ys))
        false => false
    }
}

pub row_equal : (T.EffectRowTy, T.EffectRowTy) -> Bool
row_equal (a, b) = {
    let T.EffectRowTy(ia, ta) = a
    let T.EffectRowTy(ib, tb) = b
    match tail_equal((ta, tb)) {
        false => false
        true => match eff_subset((ia, ib)) {
            true => eff_subset((ib, ia))
            false => false
        }
    }
}

pub ty_list_equal : (List<T.Ty>, List<T.Ty>) -> Bool
ty_list_equal (xs, ys) = match xs {
    Nil => match ys {
        Nil => true
        Cons(_, _) => false
    }
    Cons(x, xr) => match ys {
        Nil => false
        Cons(y, yr) => match ty_equal((x, y)) {
            true => ty_list_equal((xr, yr))
            false => false
        }
    }
}

and_bool : (Bool, Bool) -> Bool
and_bool (true, true) = true
and_bool _ = false

or_bool : (Bool, Bool) -> Bool
or_bool (false, false) = false
or_bool _ = true

pub ty_equal : (T.Ty, T.Ty) -> Bool
ty_equal (a, b) = match a {
    T.TyPrim(pa) => ty_eq_prim((pa, b))
    T.TyNominal(na, aa) => ty_eq_nominal((na, aa, b))
    T.TyApp(fa, aa) => ty_eq_app((fa, aa, b))
    T.TyVar(va) => ty_eq_var((va, b))
    T.TyMeta(ma) => ty_eq_meta((ma, b))
    T.TyTuple(ea) => ty_eq_tuple((ea, b))
    T.TyFun(da, ca, ra) => ty_eq_fun((da, ca, ra, b))
    T.TySupport(sa, ia) => ty_eq_support((sa, ia, b))
    T.TyTrace(ta) => ty_eq_trace((ta, b))
    T.TyError => ty_eq_error(b)
}

ty_eq_prim : (A.PrimitiveType, T.Ty) -> Bool
ty_eq_prim (pa, b) = match b {
    T.TyPrim(pb) => T.prim_equal((pa, pb))
    _ => false
}

ty_eq_nominal : (ID.NominalId, List<T.Ty>, T.Ty) -> Bool
ty_eq_nominal (na, aa, b) = match b {
    T.TyNominal(nb, ab) => and_bool((ID.nominal_id_equal((na, nb)), ty_list_equal((aa, ab))))
    _ => false
}

ty_eq_app : (T.Ty, List<T.Ty>, T.Ty) -> Bool
ty_eq_app (fa, aa, b) = match b {
    T.TyApp(fb, ab) => and_bool((ty_equal((fa, fb)), ty_list_equal((aa, ab))))
    _ => false
}

ty_eq_var : (ID.TypeVariableId, T.Ty) -> Bool
ty_eq_var (va, b) = match b {
    T.TyVar(vb) => ID.type_var_id_equal((va, vb))
    _ => false
}

ty_eq_meta : (Int, T.Ty) -> Bool
ty_eq_meta (ma, b) = match b {
    T.TyMeta(mb) => I.equal((ma, mb))
    _ => false
}

ty_eq_tuple : (List<T.Ty>, T.Ty) -> Bool
ty_eq_tuple (ea, b) = match b {
    T.TyTuple(eb) => ty_list_equal((ea, eb))
    _ => false
}

ty_eq_fun : (T.Ty, T.Ty, T.EffectRowTy, T.Ty) -> Bool
ty_eq_fun (da, ca, ra, b) = match b {
    T.TyFun(db, cb, rb) => and_bool((and_bool((ty_equal((da, db)), ty_equal((ca, cb)))), row_equal((ra, rb))))
    _ => false
}

ty_eq_support : (List<T.SupportBoundTy>, T.Ty, T.Ty) -> Bool
ty_eq_support (sa, ia, b) = match b {
    T.TySupport(sb, ib) => and_bool((support_list_equal((sa, sb)), ty_equal((ia, ib))))
    _ => false
}

ty_eq_trace : (String, T.Ty) -> Bool
ty_eq_trace (ta, b) = match b {
    T.TyTrace(tb) => S.equal((ta, tb))
    _ => false
}

ty_eq_error : T.Ty -> Bool
ty_eq_error b = match b {
    T.TyError => true
    _ => false
}

// --- Unification and effect-row normalization ---

pub type UnifyResult =
    UnifyOk(Subst)
    | UnifyMismatch(T.Ty, T.Ty)
    | UnifyOccurs(Int, T.Ty)
    | UnifyRowMismatch(T.EffectRowTy, T.EffectRowTy)

unify_meta : (Subst, Int, T.Ty) -> UnifyResult
unify_meta (sub, id, other) = match other {
    T.TyMeta(oid) => match I.equal((id, oid)) {
        true => UnifyOk(sub)
        false => UnifyOk(bind_ty_meta((sub, id, other)))
    }
    _ => match occurs_in_ty((id, other)) {
        true => UnifyOccurs(id, other)
        false => UnifyOk(bind_ty_meta((sub, id, other)))
    }
}

pub unify_list : (Subst, List<T.Ty>, List<T.Ty>, T.Ty, T.Ty) -> UnifyResult
unify_list (sub, xs, ys, orig_a, orig_b) = match xs {
    Nil => match ys {
        Nil => UnifyOk(sub)
        Cons(_, _) => UnifyMismatch(orig_a, orig_b)
    }
    Cons(x, xr) => match ys {
        Nil => UnifyMismatch(orig_a, orig_b)
        Cons(y, yr) => match unify((sub, x, y)) {
            UnifyOk(sub2) => unify_list((sub2, xr, yr, orig_a, orig_b))
            err => err
        }
    }
}

find_matching_eff : (ID.EffectId, List<T.EffectInstanceTy>, List<T.EffectInstanceTy>) -> Option<(T.EffectInstanceTy, List<T.EffectInstanceTy>)>
find_matching_eff (eid, xs, acc) = match xs {
    Nil => None
    Cons(inst, rest) => {
        let T.EffectInstanceTy(other_id, _) = inst
        match ID.effect_id_equal((eid, other_id)) {
            true => Some((inst, append((reverse(acc), rest))))
            false => find_matching_eff((eid, rest, Cons(inst, acc)))
        }
    }
}

match_eff_lists : (Subst, List<T.EffectInstanceTy>, List<T.EffectInstanceTy>, List<T.EffectInstanceTy>, T.EffectRowTy, T.EffectRowTy) -> (UnifyResult, List<T.EffectInstanceTy>, List<T.EffectInstanceTy>)
match_eff_lists (sub, xs, ys, rem_x, orig_a, orig_b) = match xs {
    Nil => (UnifyOk(sub), reverse(rem_x), ys)
    Cons(inst, rest) => {
        let T.EffectInstanceTy(eid, args_a) = inst
        match find_matching_eff((eid, ys, Nil)) {
            None => match_eff_lists((sub, rest, ys, Cons(inst, rem_x), orig_a, orig_b))
            Some(found) => {
                let (inst_b, ys_rest) = found
                let T.EffectInstanceTy(_, args_b) = inst_b
                match unify_list((sub, args_a, args_b, T.TyError, T.TyError)) {
                    UnifyOk(sub2) => match_eff_lists((sub2, rest, ys_rest, rem_x, orig_a, orig_b))
                    _ => (UnifyRowMismatch(orig_a, orig_b), Nil, Nil)
                }
            }
        }
    }
}

pub unify_rows : (Subst, T.EffectRowTy, T.EffectRowTy) -> UnifyResult
unify_rows (sub, row_a, row_b) = {
    let ra = apply_subst_row((sub, row_a))
    let rb = apply_subst_row((sub, row_b))
    let T.EffectRowTy(ia, ta) = ra
    let T.EffectRowTy(ib, tb) = rb
    let (res, rem_a, rem_b) = match_eff_lists((sub, ia, ib, Nil, ra, rb))
    match res {
        UnifyOk(sub2) => unify_row_residuals((sub2, rem_a, ta, rem_b, tb, ra, rb))
        err => err
    }
}

unify_row_residuals : (Subst, List<T.EffectInstanceTy>, Option<T.EffectTailTy>, List<T.EffectInstanceTy>, Option<T.EffectTailTy>, T.EffectRowTy, T.EffectRowTy) -> UnifyResult
unify_row_residuals (sub, rem_a, ta, rem_b, tb, orig_a, orig_b) = match rem_a {
    Nil => match rem_b {
        Nil => unify_tails((sub, ta, tb, orig_a, orig_b))
        Cons(_, _) => bind_tail_residual((sub, ta, rem_b, tb, orig_a, orig_b))
    }
    Cons(_, _) => match rem_b {
        Nil => bind_tail_residual((sub, tb, rem_a, ta, orig_a, orig_b))
        Cons(_, _) => UnifyRowMismatch(orig_a, orig_b)
    }
}

bind_tail_residual : (Subst, Option<T.EffectTailTy>, List<T.EffectInstanceTy>, Option<T.EffectTailTy>, T.EffectRowTy, T.EffectRowTy) -> UnifyResult
bind_tail_residual (sub, target_tail, rem_insts, rem_tail, orig_a, orig_b) = match target_tail {
    None => UnifyRowMismatch(orig_a, orig_b)
    Some(t) => match t {
        T.TailMeta(id) => UnifyOk(bind_row_meta((sub, id, T.EffectRowTy(rem_insts, rem_tail))))
        T.TailRigid(_) => UnifyRowMismatch(orig_a, orig_b)
    }
}

unify_tails : (Subst, Option<T.EffectTailTy>, Option<T.EffectTailTy>, T.EffectRowTy, T.EffectRowTy) -> UnifyResult
unify_tails (sub, ta, tb, orig_a, orig_b) = match ta {
    None => unify_tail_none((sub, tb, orig_a, orig_b))
    Some(a) => unify_tail_some((sub, a, tb, orig_a, orig_b))
}

unify_tail_none : (Subst, Option<T.EffectTailTy>, T.EffectRowTy, T.EffectRowTy) -> UnifyResult
unify_tail_none (sub, tb, orig_a, orig_b) = match tb {
    None => UnifyOk(sub)
    Some(b) => match b {
        T.TailMeta(id) => UnifyOk(bind_row_meta((sub, id, T.pure_row ())))
        T.TailRigid(_) => UnifyRowMismatch(orig_a, orig_b)
    }
}

unify_tail_some : (Subst, T.EffectTailTy, Option<T.EffectTailTy>, T.EffectRowTy, T.EffectRowTy) -> UnifyResult
unify_tail_some (sub, a, tb, orig_a, orig_b) = match a {
    T.TailMeta(id) => unify_tail_meta((sub, id, tb))
    T.TailRigid(va) => unify_tail_rigid((sub, va, tb, orig_a, orig_b))
}

unify_tail_meta : (Subst, Int, Option<T.EffectTailTy>) -> UnifyResult
unify_tail_meta (sub, id, tb) = match tb {
    None => UnifyOk(bind_row_meta((sub, id, T.pure_row ())))
    Some(b) => match b {
        T.TailMeta(oid) => match I.equal((id, oid)) {
            true => UnifyOk(sub)
            false => UnifyOk(bind_row_meta((sub, id, T.EffectRowTy(Nil, Some(T.TailMeta(oid))))))
        }
        T.TailRigid(vb) => UnifyOk(bind_row_meta((sub, id, T.EffectRowTy(Nil, Some(T.TailRigid(vb))))))
    }
}

unify_tail_rigid : (Subst, ID.TypeVariableId, Option<T.EffectTailTy>, T.EffectRowTy, T.EffectRowTy) -> UnifyResult
unify_tail_rigid (sub, va, tb, orig_a, orig_b) = match tb {
    None => UnifyRowMismatch(orig_a, orig_b)
    Some(b) => match b {
        T.TailRigid(vb) => match ID.type_var_id_equal((va, vb)) {
            true => UnifyOk(sub)
            false => UnifyRowMismatch(orig_a, orig_b)
        }
        T.TailMeta(id) => UnifyOk(bind_row_meta((sub, id, T.EffectRowTy(Nil, Some(T.TailRigid(va))))))
    }
}

pub unify : (Subst, T.Ty, T.Ty) -> UnifyResult
unify (sub, a, b) = {
    let ta = apply_subst_ty((sub, a))
    let tb = apply_subst_ty((sub, b))
    match ta {
        T.TyError => UnifyOk(sub)
        T.TyMeta(id) => unify_meta((sub, id, tb))
        _ => match tb {
            T.TyError => UnifyOk(sub)
            T.TyMeta(id) => unify_meta((sub, id, ta))
            _ => unify_concrete((sub, ta, tb))
        }
    }
}

unify_concrete : (Subst, T.Ty, T.Ty) -> UnifyResult
unify_concrete (sub, ta, tb) = match ta {
    T.TyPrim(pa) => unify_prim((sub, pa, ta, tb))
    T.TyNominal(na, aa) => unify_nominal((sub, na, aa, ta, tb))
    T.TyApp(fa, aa) => unify_app((sub, fa, aa, ta, tb))
    T.TyVar(va) => unify_var((sub, va, ta, tb))
    T.TyTuple(ea) => unify_tuple((sub, ea, ta, tb))
    T.TyFun(da, ca, ra) => unify_fun_rhs((sub, da, ca, ra, ta, tb))
    T.TySupport(sa, ia) => unify_support((sub, sa, ia, ta, tb))
    T.TyTrace(xa) => unify_trace((sub, xa, ta, tb))
    _ => UnifyMismatch(ta, tb)
}

peel_suffix : (List<T.Ty>, List<T.Ty>, List<T.Ty>) -> Option<(List<T.Ty>, List<T.Ty>)>
peel_suffix (rfull, pat, acc) = match pat {
    Nil => Some((reverse(rfull), acc))
    Cons(_, prest) => match rfull {
        Nil => None
        Cons(x, rrest) => peel_suffix((rrest, prest, Cons(x, acc)))
    }
}

split_suffix_by_shape : (List<T.Ty>, List<T.Ty>) -> Option<(List<T.Ty>, List<T.Ty>)>
split_suffix_by_shape (full, pat) = peel_suffix((reverse(full), pat, Nil))

unify_app_with_nominal : (Subst, T.Ty, List<T.Ty>, ID.NominalId, List<T.Ty>, T.Ty, T.Ty) -> UnifyResult
unify_app_with_nominal (sub, fa, aa, nb, ab, ta, tb) = match split_suffix_by_shape((ab, aa)) {
    None => UnifyMismatch(ta, tb)
    Some(pair) => {
        let (prefix, suffix) = pair
        match unify((sub, fa, T.TyNominal(nb, prefix))) {
            UnifyOk(sub1) => unify_list((sub1, aa, suffix, ta, tb))
            err => err
        }
    }
}

unify_app : (Subst, T.Ty, List<T.Ty>, T.Ty, T.Ty) -> UnifyResult
unify_app (sub, fa, aa, ta, tb) = match tb {
    T.TyApp(fb, ab) => match unify((sub, fa, fb)) {
        UnifyOk(sub1) => unify_list((sub1, aa, ab, ta, tb))
        err => err
    }
    T.TyNominal(nb, ab) => unify_app_with_nominal((sub, fa, aa, nb, ab, ta, tb))
    _ => UnifyMismatch(ta, tb)
}

unify_prim : (Subst, A.PrimitiveType, T.Ty, T.Ty) -> UnifyResult
unify_prim (sub, pa, ta, tb) = match tb {
    T.TyPrim(pb) => match T.prim_equal((pa, pb)) {
        true => UnifyOk(sub)
        false => UnifyMismatch(ta, tb)
    }
    _ => UnifyMismatch(ta, tb)
}

unify_nominal : (Subst, ID.NominalId, List<T.Ty>, T.Ty, T.Ty) -> UnifyResult
unify_nominal (sub, na, aa, ta, tb) = match tb {
    T.TyNominal(nb, ab) => match ID.nominal_id_equal((na, nb)) {
        true => unify_list((sub, aa, ab, ta, tb))
        false => UnifyMismatch(ta, tb)
    }
    T.TyApp(fb, ab) => unify_app_with_nominal((sub, fb, ab, na, aa, ta, tb))
    _ => UnifyMismatch(ta, tb)
}

unify_var : (Subst, ID.TypeVariableId, T.Ty, T.Ty) -> UnifyResult
unify_var (sub, va, ta, tb) = match tb {
    T.TyVar(vb) => match ID.type_var_id_equal((va, vb)) {
        true => UnifyOk(sub)
        false => UnifyMismatch(ta, tb)
    }
    _ => UnifyMismatch(ta, tb)
}

unify_tuple : (Subst, List<T.Ty>, T.Ty, T.Ty) -> UnifyResult
unify_tuple (sub, ea, ta, tb) = match tb {
    T.TyTuple(eb) => unify_list((sub, ea, eb, ta, tb))
    _ => UnifyMismatch(ta, tb)
}

unify_fun_rhs : (Subst, T.Ty, T.Ty, T.EffectRowTy, T.Ty, T.Ty) -> UnifyResult
unify_fun_rhs (sub, da, ca, ra, ta, tb) = match tb {
    T.TyFun(db, cb, rb) => unify_fun((sub, da, ca, ra, db, cb, rb))
    _ => UnifyMismatch(ta, tb)
}

unify_support : (Subst, List<T.SupportBoundTy>, T.Ty, T.Ty, T.Ty) -> UnifyResult
unify_support (sub, sa, ia, ta, tb) = match tb {
    T.TySupport(sb, ib) => match support_list_equal((sa, sb)) {
        true => unify((sub, ia, ib))
        false => UnifyMismatch(ta, tb)
    }
    _ => UnifyMismatch(ta, tb)
}

unify_trace : (Subst, String, T.Ty, T.Ty) -> UnifyResult
unify_trace (sub, xa, ta, tb) = match tb {
    T.TyTrace(xb) => match S.equal((xa, xb)) {
        true => UnifyOk(sub)
        false => UnifyMismatch(ta, tb)
    }
    _ => UnifyMismatch(ta, tb)
}

unify_fun : (Subst, T.Ty, T.Ty, T.EffectRowTy, T.Ty, T.Ty, T.EffectRowTy) -> UnifyResult
unify_fun (sub, da, ca, ra, db, cb, rb) = match unify((sub, da, db)) {
    UnifyOk(sub1) => match unify((sub1, ca, cb)) {
        UnifyOk(sub2) => unify_rows((sub2, ra, rb))
        err => err
    }
    err => err
}

// --- Function exposure rule (AD-0006) ---

pub expose_function : (Subst, T.Ty) -> Option<(T.Ty, T.Ty, T.EffectRowTy)>
expose_function (sub, ty) = match apply_subst_ty((sub, ty)) {
    T.TyFun(dom, cod, eff) => Some((dom, cod, eff))
    T.TySupport(_, inner) => expose_function((sub, inner))
    _ => None
}

// --- Scheme instantiation & rank-1 generalization ---

lookup_tv_sub : (ID.TypeVariableId, List<(ID.TypeVariableId, T.Ty)>) -> Option<T.Ty>
lookup_tv_sub (tv, xs) = match xs {
    Nil => None
    Cons(pair, rest) => {
        let (k, v) = pair
        match ID.type_var_id_equal((k, tv)) {
            true => Some(v)
            false => lookup_tv_sub((tv, rest))
        }
    }
}

lookup_row_tv_sub : (ID.TypeVariableId, List<(ID.TypeVariableId, T.EffectTailTy)>) -> Option<T.EffectTailTy>
lookup_row_tv_sub (tv, xs) = match xs {
    Nil => None
    Cons(pair, rest) => {
        let (k, v) = pair
        match ID.type_var_id_equal((k, tv)) {
            true => Some(v)
            false => lookup_row_tv_sub((tv, rest))
        }
    }
}

pub subst_tv_ty : (List<(ID.TypeVariableId, T.Ty)>, List<(ID.TypeVariableId, T.EffectTailTy)>, T.Ty) -> T.Ty
subst_tv_ty (tsub, rsub, ty) = match ty {
    T.TyPrim(p) => T.TyPrim(p)
    T.TyNominal(nid, args) => T.TyNominal(nid, subst_tv_ty_list((tsub, rsub, args)))
    T.TyApp(f, args) => make_ty_app((subst_tv_ty((tsub, rsub, f)), subst_tv_ty_list((tsub, rsub, args))))
    T.TyVar(tv) => match lookup_tv_sub((tv, tsub)) {
        None => T.TyVar(tv)
        Some(rep) => rep
    }
    T.TyMeta(id) => T.TyMeta(id)
    T.TyTuple(elems) => T.TyTuple(subst_tv_ty_list((tsub, rsub, elems)))
    T.TyFun(dom, cod, eff) => T.TyFun(subst_tv_ty((tsub, rsub, dom)), subst_tv_ty((tsub, rsub, cod)), subst_tv_row((tsub, rsub, eff)))
    T.TySupport(bounds, inner) => T.TySupport(bounds, subst_tv_ty((tsub, rsub, inner)))
    T.TyTrace(t) => T.TyTrace(t)
    T.TyError => T.TyError
}

pub subst_tv_ty_list : (List<(ID.TypeVariableId, T.Ty)>, List<(ID.TypeVariableId, T.EffectTailTy)>, List<T.Ty>) -> List<T.Ty>
subst_tv_ty_list (tsub, rsub, xs) = match xs {
    Nil => Nil
    Cons(x, rest) => Cons(subst_tv_ty((tsub, rsub, x)), subst_tv_ty_list((tsub, rsub, rest)))
}

subst_tv_eff_list : (List<(ID.TypeVariableId, T.Ty)>, List<(ID.TypeVariableId, T.EffectTailTy)>, List<T.EffectInstanceTy>) -> List<T.EffectInstanceTy>
subst_tv_eff_list (tsub, rsub, xs) = match xs {
    Nil => Nil
    Cons(inst, rest) => {
        let T.EffectInstanceTy(eid, args) = inst
        Cons(T.EffectInstanceTy(eid, subst_tv_ty_list((tsub, rsub, args))), subst_tv_eff_list((tsub, rsub, rest)))
    }
}

subst_tv_row : (List<(ID.TypeVariableId, T.Ty)>, List<(ID.TypeVariableId, T.EffectTailTy)>, T.EffectRowTy) -> T.EffectRowTy
subst_tv_row (tsub, rsub, row) = {
    let T.EffectRowTy(insts, tail) = row
    let insts2 = subst_tv_eff_list((tsub, rsub, insts))
    let tail2 = match tail {
        None => None
        Some(t) => Some(subst_tv_tail((rsub, t)))
    }
    T.EffectRowTy(insts2, tail2)
}

subst_tv_tail : (List<(ID.TypeVariableId, T.EffectTailTy)>, T.EffectTailTy) -> T.EffectTailTy
subst_tv_tail (rsub, t) = match t {
    T.TailMeta(id) => T.TailMeta(id)
    T.TailRigid(tv) => match lookup_row_tv_sub((tv, rsub)) {
        None => T.TailRigid(tv)
        Some(rep) => rep
    }
}

pub subst_tv_constraints : (List<(ID.TypeVariableId, T.Ty)>, List<(ID.TypeVariableId, T.EffectTailTy)>, List<T.ConstraintTy>) -> List<T.ConstraintTy>
subst_tv_constraints (tsub, rsub, cs) = match cs {
    Nil => Nil
    Cons(c, rest) => {
        let T.ConstraintTy(iid, args, sp) = c
        Cons(T.ConstraintTy(iid, subst_tv_ty_list((tsub, rsub, args)), sp), subst_tv_constraints((tsub, rsub, rest)))
    }
}

pub build_inst_maps : (List<ID.TypeVarRecord>, Int, List<(ID.TypeVariableId, T.Ty)>, List<(ID.TypeVariableId, T.EffectTailTy)>) -> (List<(ID.TypeVariableId, T.Ty)>, List<(ID.TypeVariableId, T.EffectTailTy)>, Int)
build_inst_maps (tvs, next_m, tsub, rsub) = match tvs {
    Nil => (tsub, rsub, next_m)
    Cons(tvrec, rest) => {
        let ID.TypeVarRecord(tv, _, kind, _) = tvrec
        match kind {
            ID.RKindEffectRow => build_inst_maps((rest, I.add((next_m, 1)), tsub, Cons((tv, T.TailMeta(next_m)), rsub)))
            _ => build_inst_maps((rest, I.add((next_m, 1)), Cons((tv, T.TyMeta(next_m)), tsub), rsub))
        }
    }
}

pub instantiate_scheme : (T.Scheme, Int) -> (T.Ty, List<T.ConstraintTy>, Int)
instantiate_scheme (sch, next_m) = {
    let T.Scheme(tvs, cs, body) = sch
    let (tsub, rsub, next_m2) = build_inst_maps((tvs, next_m, Nil, Nil))
    let body2 = subst_tv_ty((tsub, rsub, body))
    let cs2 = subst_tv_constraints((tsub, rsub, cs))
    (body2, cs2, next_m2)
}

// --- Conversion from ResolvedType to semantic Ty ---

pub resolved_to_ty : R.ResolvedType -> T.Ty
resolved_to_ty rty = match rty {
    R.RTypeHead(href, _) => resolved_head_to_ty((href, Nil))
    R.RTypeApp(f, arg, _) => {
        let (head_opt, args) = collect_app_args((f, Cons(resolved_to_ty(arg), Nil)))
        match head_opt {
            None => T.TyError
            Some(href) => resolved_head_to_ty((href, args))
        }
    }
    R.RTypeTuple(elems, _) => T.TyTuple(resolved_list_to_ty(elems))
    R.RTypeFunction(dom, cod, eff_opt, _) => {
        let eff = match eff_opt {
            None => T.pure_row ()
            Some(r) => resolved_row_to_ty(r)
        }
        T.TyFun(resolved_to_ty(dom), resolved_to_ty(cod), eff)
    }
    R.RTypeQualified(_, body, _) => resolved_to_ty(body)
    R.RTypeSupport(bounds, body, _) => T.TySupport(resolved_bounds_to_ty(bounds), resolved_to_ty(body))
    R.RTypeTrace(t, _) => T.TyTrace(t)
}

resolved_head_to_ty : (R.ResolvedTypeRef, List<T.Ty>) -> T.Ty
resolved_head_to_ty (href, args) = match href {
    R.RefPrimitive(p, _) => T.TyPrim(p)
    R.RefNominal(nid, _) => T.TyNominal(nid, args)
    R.RefTypeVar(tv, _) => make_ty_app((T.TyVar(tv), args))
}

collect_app_args : (R.ResolvedType, List<T.Ty>) -> (Option<R.ResolvedTypeRef>, List<T.Ty>)
collect_app_args (rty, acc) = match rty {
    R.RTypeHead(href, _) => (Some(href), acc)
    R.RTypeApp(f, arg, _) => collect_app_args((f, Cons(resolved_to_ty(arg), acc)))
    _ => (None, acc)
}

pub resolved_list_to_ty : List<R.ResolvedType> -> List<T.Ty>
resolved_list_to_ty xs = match xs {
    Nil => Nil
    Cons(x, rest) => Cons(resolved_to_ty(x), resolved_list_to_ty(rest))
}

resolved_eff_inst_to_ty : List<R.ResolvedEffectInstance> -> List<T.EffectInstanceTy>
resolved_eff_inst_to_ty xs = match xs {
    Nil => Nil
    Cons(inst, rest) => {
        let R.ResolvedEffectInstance(eid, args, _) = inst
        Cons(T.EffectInstanceTy(eid, resolved_list_to_ty(args)), resolved_eff_inst_to_ty(rest))
    }
}

pub resolved_row_to_ty : R.ResolvedEffectRow -> T.EffectRowTy
resolved_row_to_ty (R.ResolvedEffectRow(insts, tail_opt, _)) = {
    let tail = match tail_opt {
        None => None
        Some(tv) => Some(T.TailRigid(tv))
    }
    T.EffectRowTy(resolved_eff_inst_to_ty(insts), tail)
}

resolved_bound_to_ty : R.ResolvedSupportBound -> T.SupportBoundTy
resolved_bound_to_ty b = match b {
    R.RSupportScope(nid, _) => T.SupportScopeTy(nid)
    R.RSupportProjection(tv, _) => T.SupportProjTy(tv)
}

resolved_bounds_to_ty : List<R.ResolvedSupportBound> -> List<T.SupportBoundTy>
resolved_bounds_to_ty xs = match xs {
    Nil => Nil
    Cons(x, rest) => Cons(resolved_bound_to_ty(x), resolved_bounds_to_ty(rest))
}

pub resolved_iface_to_constraint : R.ResolvedInterfaceApp -> T.ConstraintTy
resolved_iface_to_constraint (R.ResolvedInterfaceApp(iid, args, sp)) = T.ConstraintTy(iid, resolved_list_to_ty(args), sp)

pub resolved_ifaces_to_constraints : List<R.ResolvedInterfaceApp> -> List<T.ConstraintTy>
resolved_ifaces_to_constraints xs = match xs {
    Nil => Nil
    Cons(x, rest) => Cons(resolved_iface_to_constraint(x), resolved_ifaces_to_constraints(rest))
}

/// Extracts top-level qualified interface constraints and underlying body type from a `ResolvedType`.
pub split_resolved_qualified : R.ResolvedType -> (List<T.ConstraintTy>, T.Ty)
split_resolved_qualified rty = match rty {
    R.RTypeQualified(cs, body, _) => (resolved_ifaces_to_constraints(cs), resolved_to_ty(body))
    _ => (Nil, resolved_to_ty(rty))
}
