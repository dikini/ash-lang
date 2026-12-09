//! Seeded pure-Ash property tests for higher-kinded TyApp normalization, unification round-trip, and implies expansion idempotence.
import @builtin.integer as I
import @std.core.ord (Ordering, Lt, compare_int, sub_int)
import @std.data.list (List, Nil, Cons, append)
import @stage1.source (ByteSpan)
import @stage1.resolve.ids as ID
import @stage1.types.ty as T
import @stage1.types.unify as U
import @stage1.types.env as E
import @stage1.types.solve as SV

both : (Bool, Bool) -> Bool
both (true, true) = true
both _ = false

rem_97 : Int -> Int
rem_97 n = match compare_int((n, 97)) {
    Lt => n
    _ => rem_97(sub_int((n, 97)))
}

next_seed : Int -> Int
next_seed s = rem_97(I.add((I.mul((s, 17)), 13)))

rem_k : (Int, Int) -> Int
rem_k (n, k) = match compare_int((n, k)) {
    Lt => n
    _ => rem_k((sub_int((n, k)), k))
}

gen_atom_ty : Int -> T.Ty
gen_atom_ty k = {
    let r = rem_k((k, 4))
    match I.equal((r, 0)) {
        true => T.ty_int ()
        false => match I.equal((r, 1)) {
            true => T.ty_bool ()
            false => match I.equal((r, 2)) {
                true => T.ty_string ()
                false => T.TyVar(ID.TypeVariableId(ID.ModuleId(1), I.add((rem_k((k, 5)), 1))))
            }
        }
    }
}

gen_head_ty : Int -> T.Ty
gen_head_ty k = {
    let mid = ID.ModuleId(1)
    let r = rem_k((k, 3))
    match I.equal((r, 0)) {
        true => T.TyNominal(ID.NominalId(mid, 1, false), Nil)
        false => match I.equal((r, 1)) {
            true => T.TyNominal(ID.NominalId(mid, 2, false), Cons(gen_atom_ty(k), Nil))
            false => T.TyVar(ID.TypeVariableId(mid, 9))
        }
    }
}

check_one_hkt_trial : (T.Ty, T.Ty, T.Ty) -> Bool
check_one_hkt_trial (head, t1, t2) = {
    let a1 = Cons(t1, Nil)
    let a2 = Cons(t2, Nil)
    let lhs_assoc = U.make_ty_app((U.make_ty_app((head, a1)), a2))
    let rhs_assoc = U.make_ty_app((head, append((a1, a2))))
    let ok_assoc = U.ty_equal((lhs_assoc, rhs_assoc))
    let nid = ID.NominalId(ID.ModuleId(1), 7, false)
    let target = T.TyNominal(nid, Cons(t1, Cons(t2, Nil)))
    let pat = T.TyApp(T.TyMeta(10), Cons(T.TyMeta(11), Nil))
    let ok_unify = match U.unify((U.empty_subst (), pat, target)) {
        U.UnifyOk(sub) => {
            let solved_f = U.apply_subst_ty((sub, T.TyMeta(10)))
            let solved_a = U.apply_subst_ty((sub, T.TyMeta(11)))
            let rebuilt = U.make_ty_app((solved_f, Cons(solved_a, Nil)))
            U.ty_equal((rebuilt, target))
        }
        _ => false
    }
    both((ok_assoc, ok_unify))
}

check_hkt_roundtrip : (Int, Int) -> Bool
check_hkt_roundtrip (seed, n) = match compare_int((n, 0)) {
    Lt => true
    _ => match I.equal((n, 0)) {
        true => true
        false => {
            let s1 = next_seed(seed)
            let s2 = next_seed(s1)
            let s3 = next_seed(s2)
            match check_one_hkt_trial((gen_head_ty(s3), gen_atom_ty(s1), gen_atom_ty(s2))) {
                true => check_hkt_roundtrip((s3, sub_int((n, 1))))
                false => false
            }
        }
    }
}

constraint_list_eq : (List<T.ConstraintTy>, List<T.ConstraintTy>) -> Bool
constraint_list_eq (xs, ys) = match xs {
    Nil => match ys {
        Nil => true
        Cons(_, _) => false
    }
    Cons(x, xr) => match ys {
        Nil => false
        Cons(y, yr) => {
            let T.ConstraintTy(xi, xa, _) = x
            let T.ConstraintTy(yi, ya, _) = y
            match both((ID.interface_id_equal((xi, yi)), U.ty_list_equal((xa, ya)))) {
                true => constraint_list_eq((xr, yr))
                false => false
            }
        }
    }
}

check_expand_idempotent : Unit -> Bool
check_expand_idempotent () = {
    let mid = ID.ModuleId(1)
    let tv_a = ID.TypeVariableId(mid, 1)
    let tvr_a = ID.TypeVarRecord(tv_a, "A", ID.RKindType, ByteSpan(0, 0))
    let i_eq = ID.InterfaceId(mid, 1)
    let i_ord = ID.InterfaceId(mid, 2)
    let i_mon = ID.InterfaceId(mid, 3)
    let env0 = E.empty_env ()
    let env1 = E.env_add_interface_rule((env0, E.ImpliesInfo(i_ord, Cons(tvr_a, Nil), T.ConstraintTy(i_eq, Cons(T.TyVar(tv_a), Nil), ByteSpan(0, 0)))))
    let env2 = E.env_add_interface_rule((env1, E.ImpliesInfo(i_mon, Cons(tvr_a, Nil), T.ConstraintTy(i_ord, Cons(T.TyVar(tv_a), Nil), ByteSpan(0, 0)))))
    let cs = Cons(T.ConstraintTy(i_mon, Cons(T.ty_int (), Nil), ByteSpan(0, 0)), Nil)
    let e1 = SV.expand_constraints((env2, U.empty_subst (), cs))
    let e2 = SV.expand_constraints((env2, U.empty_subst (), e1))
    constraint_list_eq((e1, e2))
}

main : Unit -> Bool
main () = both((check_hkt_roundtrip((42, 25)), check_expand_idempotent ()))
