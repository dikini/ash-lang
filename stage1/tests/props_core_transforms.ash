//! Seeded pure-Ash property tests for Core validation preservation and transform idempotence (AD-0007).
import @builtin.integer as I
import @std.core.ord (Ordering, Lt, compare_int, sub_int)
import @std.data.list (List, Nil, Cons)
import @stage1.source (ByteSpan)
import @stage1.resolve.ids as ID
import @stage1.types.ty as T
import @stage1.core.core as C
import @stage1.core.validate as V
import @stage1.core.transform as TR
import @stage1.expand.transformer_core as TC

both : (Bool, Bool) -> Bool
both (true, true) = true
both _ = false

rem_97 : Int -> Int
rem_97 n = match compare_int((n, 97)) {
    Lt => n
    _ => rem_97(sub_int((n, 97)))
}

next_seed : Int -> Int
next_seed s = rem_97(I.add((I.mul((s, 19)), 7)))

rem_k : (Int, Int) -> Int
rem_k (n, k) = match compare_int((n, k)) {
    Lt => n
    _ => rem_k((sub_int((n, k)), k))
}

is_valid : V.ValidationOutcome -> Bool
is_valid (V.Validated(_)) = true
is_valid (V.ValidationFailed(_)) = false

/// Generates a well-typed `Int` Core expression using `let x = e in x`, `(fn x -> x) e`, and nested `let`s.
gen_int_expr : (ID.ModuleId, Int, Int, Int) -> (C.CoreExpr, Int, Int)
gen_int_expr (mid, seed, depth, next_bid) = {
    let prov = C.CoreProvenance(ByteSpan(0, 4), C.OriginExpr)
    let int_t = T.ty_int ()
    let s1 = next_seed(seed)
    match I.equal((depth, 0)) {
        true => (C.CExprVal(C.CValInt("1", int_t, prov)), s1, next_bid)
        false => gen_int_branch((mid, s1, sub_int((depth, 1)), next_bid, rem_k((s1, 3))))
    }
}

gen_int_branch : (ID.ModuleId, Int, Int, Int, Int) -> (C.CoreExpr, Int, Int)
gen_int_branch (mid, s1, d1, next_bid, tag) = {
    let prov = C.CoreProvenance(ByteSpan(0, 4), C.OriginExpr)
    let int_t = T.ty_int ()
    let bid = ID.BinderId(mid, next_bid)
    let nb1 = I.add((next_bid, 1))
    match I.equal((tag, 0)) {
        true => {
            let (rhs, s2, nb2) = gen_int_expr((mid, s1, d1, nb1))
            let e = C.CExprLet(C.CPatVar(bid, "x", int_t, prov), rhs, C.CExprVal(C.CValVar(bid, int_t, prov)), int_t, prov)
            (e, s2, nb2)
        }
        false => match I.equal((tag, 1)) {
            true => {
                let (arg, s2, nb2) = gen_int_expr((mid, s1, d1, nb1))
                let lam_ty = T.ty_fun_pure((int_t, int_t))
                let id_lam = C.CExprVal(C.CValLambda(bid, "x", int_t, C.CExprVal(C.CValVar(bid, int_t, prov)), lam_ty, prov))
                (C.CExprApp(id_lam, arg, int_t, prov), s2, nb2)
            }
            false => {
                let (rhs, s2, nb2) = gen_int_expr((mid, s1, d1, nb1))
                let (body, s3, nb3) = gen_int_expr((mid, s2, d1, nb2))
                (C.CExprLet(C.CPatVar(bid, "y", int_t, prov), rhs, body, int_t, prov), s3, nb3)
            }
        }
    }
}

check_case : Int -> (Bool, Int)
check_case seed = {
    let mid = ID.ModuleId(1)
    let prov = C.CoreProvenance(ByteSpan(0, 4), C.OriginEquationalClause)
    let (body, s1, _) = gen_int_expr((mid, seed, 2, 10))
    let g = C.CoreGlobal(ID.BinderId(mid, 1), "main", T.mono_scheme(T.ty_int ()), body, false, prov)
    let prog = C.CoreProgram(C.DialectPure, Nil, Cons(g, Nil), false, Nil, Nil, C.empty_index_metadata ())
    let ok0 = is_valid(V.validate_program((prog, true)))
    let ok1 = is_valid(V.validate_program((TR.map_core_identity(prog), true)))
    let simp1 = TR.simplify_core_identities(prog)
    let ok2 = is_valid(V.validate_program((simp1, true)))
    let ok3 = is_valid(V.validate_program((TR.simplify_core_identities(simp1), true)))
    (both((both((ok0, ok1)), both((ok2, ok3)))), s1)
}


selected_binders : C.CoreProgram -> List<ID.BinderId>
selected_binders program = {
    let C.CoreProgram(_, _, globals, _, _, _, _) = program
    global_binders(globals)
}

global_binders : List<C.CoreGlobal> -> List<ID.BinderId>
global_binders globals = match globals {
    Nil => Nil
    Cons(global, rest) => {
        let C.GlobalFields(binder, _, _, _, _, _) = C.global_fields(global)
        Cons(binder, global_binders(rest))
    }
}

binders_equal : (List<ID.BinderId>, List<ID.BinderId>) -> Bool
binders_equal (Nil, Nil) = true
binders_equal (Cons(first, rest), Cons(other, more)) = both((ID.binder_id_equal((first, other)), binders_equal((rest, more))))
binders_equal _ = false

check_closure : Int -> Bool
check_closure seed = {
    let prov = C.CoreProvenance(ByteSpan(0, 4), C.OriginExpr)
    let ty = T.ty_int ()
    let scheme = T.mono_scheme(ty)
    let caller = ID.ModuleId(1)
    let provider = ID.ModuleId(2)
    let root = ID.BinderId(caller, seed)
    let helper = ID.BinderId(provider, seed)
    let leaf = ID.BinderId(provider, I.add((seed, 1)))
    let unused = C.CoreGlobal(ID.BinderId(caller, I.add((seed, 1))), "unused", scheme, C.CExprAssume(ty, prov), true, prov)
    let leaf_def = C.CoreGlobal(leaf, "leaf", scheme, C.CExprVal(C.CValInt("42", ty, prov)), false, prov)
    let helper_def = C.CoreGlobal(helper, "helper", scheme, C.CExprVal(C.CValVar(leaf, ty, prov)), false, prov)
    let root_def = C.CoreGlobal(root, "root", scheme, C.CExprVal(C.CValVar(helper, ty, prov)), false, prov)
    let globals = Cons(leaf_def, Cons(helper_def, Cons(unused, Cons(root_def, Nil))))
    let full = C.CoreProgram(C.DialectPure, Nil, globals, true, Nil, Nil, C.empty_index_metadata ())
    let expected = Cons(leaf, Cons(helper, Cons(root, Nil)))
    let selected = TC.select((full, root))
    let selected_twice = TC.select((selected, root))
    let ok = is_valid(V.validate_program((selected, true)))
    let ordered = binders_equal((expected, selected_binders(selected)))
    let stable = binders_equal((expected, selected_binders(selected_twice)))
    both((ok, both((ordered, stable))))
}

pub run_trials : (Int, Int) -> Bool
run_trials (remaining, seed) = match I.equal((remaining, 0)) {
    true => true
    false => {
        let (ok, s1) = check_case(seed)
        match both((ok, check_closure(s1))) {
            true => run_trials((sub_int((remaining, 1)), next_seed(s1)))
            false => false
        }
    }
}

pub advance_trials : (Int, Int) -> Int
advance_trials (remaining, seed) = match I.equal((remaining, 0)) {
    true => seed
    false => {
        let (_, s1, _) = gen_int_expr((ID.ModuleId(1), seed, 2, 10))
        advance_trials((sub_int((remaining, 1)), next_seed(s1)))
    }
}

main : Unit -> Bool
main () = run_trials((4, 17))
