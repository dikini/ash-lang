//! Seeded pure-Ash property tests for evaluation determinism and simplify_core_identities preservation (AD-0007, AD-0008).
import @builtin.integer as I
import @std.core.ord (Ordering, Lt, compare_int, sub_int)
import @std.data.list (List, Nil, Cons)
import @stage1.source (ByteSpan)
import @stage1.surface.ast as A
import @stage1.resolve.ids as ID
import @stage1.types.ty as T
import @stage1.core.core as C
import @stage1.core.validate as Val
import @stage1.core.transform as TR
import @stage1.eval.value as EV
import @stage1.eval.frame as EF
import @stage1.eval.machine as M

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

gen_int_expr : (ID.ModuleId, Int, Int, Int) -> (C.CoreExpr, Int, Int)
gen_int_expr (mid, seed, depth, next_bid) = {
    let prov = C.CoreProvenance(ByteSpan(0, 4), C.OriginExpr)
    let int_t = T.ty_int ()
    let s1 = next_seed(seed)
    match I.equal((depth, 0)) {
        true => {
            let lit = match I.equal((rem_k((s1, 2)), 0)) {
                true => "3"
                false => "5"
            }
            (C.CExprVal(C.CValInt(lit, int_t, prov)), s1, next_bid)
        }
        false => gen_int_branch((mid, s1, sub_int((depth, 1)), next_bid, rem_k((s1, 4))))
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
            (C.CExprLet(C.CPatVar(bid, "x", int_t, prov), rhs, C.CExprVal(C.CValVar(bid, int_t, prov)), int_t, prov), s2, nb2)
        }
        false => match I.equal((tag, 1)) {
            true => {
                let (arg, s2, nb2) = gen_int_expr((mid, s1, d1, nb1))
                let lam_ty = T.ty_fun_pure((int_t, int_t))
                let id_lam = C.CExprVal(C.CValLambda(bid, "x", int_t, C.CExprVal(C.CValVar(bid, int_t, prov)), lam_ty, prov))
                (C.CExprApp(id_lam, arg, int_t, prov), s2, nb2)
            }
            false => {
                let (lhs, s2, nb2) = gen_int_expr((mid, s1, d1, nb1))
                let (rhs, s3, nb3) = gen_int_expr((mid, s2, d1, nb2))
                (C.CExprInfix(A.OpAdd, lhs, rhs, int_t, prov), s3, nb3)
            }
        }
    }
}

eval_prog_val : C.CoreProgram -> M.MainEvalOutcome
eval_prog_val prog = match Val.validate_program((prog, true)) {
    Val.ValidationFailed(_) => M.MainMissing
    Val.Validated(vc) => M.eval_main((vc, 2000))
}

same_eval_int : (M.MainEvalOutcome, M.MainEvalOutcome) -> Bool
same_eval_int (a, b) = match a {
    M.MainEvalOk(va, _, _, _) => match b {
        M.MainEvalOk(vb, _, _, _) => EV.value_equal((va, vb))
        _ => false
    }
    _ => false
}

check_case : Int -> (Bool, Int)
check_case seed = {
    let mid = ID.ModuleId(1)
    let prov = C.CoreProvenance(ByteSpan(0, 4), C.OriginEquationalClause)
    let (body, s1, _) = gen_int_expr((mid, seed, 2, 10))
    let g = C.CoreGlobal(ID.BinderId(mid, 1), "main", T.mono_scheme(T.ty_int ()), body, false, prov)
    let prog = C.CoreProgram(C.DialectPure, Nil, Cons(g, Nil), false, Nil, Nil, C.empty_index_metadata ())
    let simp = TR.simplify_core_identities(prog)
    let r0 = eval_prog_val(prog)
    let r1 = eval_prog_val(prog)
    let r2 = eval_prog_val(simp)
    let det = same_eval_int((r0, r1))
    let pres = same_eval_int((r0, r2))
    (both((det, pres)), s1)
}

pub run_trials : (Int, Int) -> Bool
run_trials (remaining, seed) = match I.equal((remaining, 0)) {
    true => true
    false => {
        let (ok, s1) = check_case(seed)
        match ok {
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
main () = {
    let law_ok = both((EV.outcome_tag_equal((EV.TagOk, EV.TagOk)), EF.mode_equal((EF.flip_mode(EF.flip_mode(EF.ModeEval)), EF.ModeEval))))
    both((law_ok, run_trials((3, 23))))
}
