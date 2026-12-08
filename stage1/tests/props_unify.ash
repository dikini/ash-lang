//! Seeded pure-Ash property tests for structural type equality, unification soundness, idempotence, and row permutation invariance.
import @builtin.integer as I
import @std.core.option (None, Some)
import @std.core.ord (Ordering, Lt, compare_int, sub_int)
import @std.data.list (List, Nil, Cons, reverse)
import @stage1.surface.ast as A
import @stage1.resolve.ids as ID
import @stage1.types.ty as T
import @stage1.types.unify as U

both : (Bool, Bool) -> Bool
both (true, true) = true
both _ = false

bool_eq : (Bool, Bool) -> Bool
bool_eq (true, true) = true
bool_eq (false, false) = true
bool_eq _ = false

// Small deterministic PRNG in [0, 96]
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

gen_prim : Int -> T.Ty
gen_prim k = {
    let r = rem_k((k, 5))
    match I.equal((r, 0)) {
        true => T.ty_int ()
        false => match I.equal((r, 1)) {
            true => T.ty_bool ()
            false => gen_prim_hi(r)
        }
    }
}

gen_prim_hi : Int -> T.Ty
gen_prim_hi r = match I.equal((r, 2)) {
    true => T.ty_unit ()
    false => match I.equal((r, 3)) {
        true => T.ty_string ()
        false => T.ty_bytes ()
    }
}

gen_ty : (Int, Int) -> (T.Ty, Int)
gen_ty (seed, depth) = {
    let s1 = next_seed(seed)
    match I.equal((depth, 0)) {
        true => gen_leaf(s1)
        false => gen_ty_branch((s1, sub_int((depth, 1)), rem_k((s1, 6))))
    }
}

gen_ty_branch : (Int, Int, Int) -> (T.Ty, Int)
gen_ty_branch (s1, d1, tag) = match I.equal((tag, 0)) {
    true => gen_leaf(s1)
    false => match I.equal((tag, 1)) {
        true => (T.TyMeta(I.add((rem_k((s1, 4)), 1))), next_seed(s1))
        false => gen_ty_branch_hi((s1, d1, tag))
    }
}

gen_ty_branch_hi : (Int, Int, Int) -> (T.Ty, Int)
gen_ty_branch_hi (s1, d1, tag) = match I.equal((tag, 2)) {
    true => {
        let (t1, s2) = gen_ty((s1, d1))
        let (t2, s3) = gen_ty((s2, d1))
        (T.TyTuple(Cons(t1, Cons(t2, Nil))), s3)
    }
    false => match I.equal((tag, 3)) {
        true => {
            let (t1, s2) = gen_ty((s1, d1))
            let (t2, s3) = gen_ty((s2, d1))
            (T.TyFun(t1, t2, T.pure_row ()), s3)
        }
        false => gen_ty_branch_top((s1, d1, tag))
    }
}

gen_ty_branch_top : (Int, Int, Int) -> (T.Ty, Int)
gen_ty_branch_top (s1, d1, tag) = match I.equal((tag, 4)) {
    true => {
        let (t1, s2) = gen_ty((s1, d1))
        let nid = ID.NominalId(ID.ModuleId(1), I.add((rem_k((s1, 2)), 1)), false)
        (T.TyNominal(nid, Cons(t1, Nil)), s2)
    }
    false => {
        let (t1, s2) = gen_ty((s1, d1))
        let (t2, s3) = gen_ty((s2, d1))
        let eff = gen_row(s3)
        (T.TyFun(t1, t2, eff), next_seed(s3))
    }
}

gen_leaf : Int -> (T.Ty, Int)
gen_leaf s = {
    let r = rem_k((s, 3))
    match I.equal((r, 0)) {
        true => (gen_prim(s), next_seed(s))
        false => match I.equal((r, 1)) {
            true => (T.TyMeta(I.add((rem_k((s, 4)), 1))), next_seed(s))
            false => (T.TyVar(ID.TypeVariableId(ID.ModuleId(1), I.add((rem_k((s, 2)), 1)))), next_seed(s))
        }
    }
}

gen_row : Int -> T.EffectRowTy
gen_row s = {
    let e1 = T.EffectInstanceTy(ID.EffectId(ID.ModuleId(1), 1), Cons(gen_prim(s), Nil))
    let e2 = T.EffectInstanceTy(ID.EffectId(ID.ModuleId(1), 2), Nil)
    let r = rem_k((s, 3))
    match I.equal((r, 0)) {
        true => T.pure_row ()
        false => match I.equal((r, 1)) {
            true => T.EffectRowTy(Cons(e1, Cons(e2, Nil)), None)
            false => T.EffectRowTy(Cons(e2, Cons(e1, Nil)), Some(T.TailMeta(10)))
        }
    }
}

check_pair_props : (T.Ty, T.Ty) -> Bool
check_pair_props (a, b) = {
    let refl = both((U.ty_equal((a, a)), U.ty_equal((b, b))))
    let sym = bool_eq((U.ty_equal((a, b)), U.ty_equal((b, a))))
    let uni_ok = match U.unify((U.empty_subst (), a, b)) {
        U.UnifyOk(sub) => {
            let za = U.apply_subst_ty((sub, a))
            let zb = U.apply_subst_ty((sub, b))
            let sound = U.ty_equal((za, zb))
            let idem = U.ty_equal((U.apply_subst_ty((sub, za)), za))
            both((sound, idem))
        }
        _ => true
    }
    both((both((refl, sym)), uni_ok))
}

check_row_props : Int -> Bool
check_row_props s = {
    let r = gen_row(s)
    let T.EffectRowTy(insts, tail) = r
    let r_rev = T.EffectRowTy(reverse(insts), tail)
    let perm_eq = U.row_equal((r, r_rev))
    let uni_ok = match U.unify_rows((U.empty_subst (), r, r_rev)) {
        U.UnifyOk(sub) => U.row_equal((U.apply_subst_row((sub, r)), U.apply_subst_row((sub, r_rev))))
        _ => false
    }
    both((perm_eq, uni_ok))
}

run_trials : (Int, Int) -> Bool
run_trials (remaining, seed) = match I.equal((remaining, 0)) {
    true => true
    false => {
        let (a, s1) = gen_ty((seed, 2))
        let (b, s2) = gen_ty((s1, 2))
        let ok_ty = check_pair_props((a, b))
        let ok_row = check_row_props(s2)
        match both((ok_ty, ok_row)) {
            true => run_trials((sub_int((remaining, 1)), next_seed(s2)))
            false => false
        }
    }
}

main : Unit -> Bool
main () = run_trials((24, 42))
