//! Pure evaluator tests for first-order closures, let rec, match, scope<S>, and <value> : <Type> formatting.
import @builtin.integer as I
import @builtin.string as S
import @std.core.option (Option, None, Some)
import @std.data.list (List, Nil, Cons)
import @stage1.source (ByteSpan)
import @stage1.surface.ast as A
import @stage1.resolve.ids as ID
import @stage1.types.ty as T
import @stage1.core.core as C
import @stage1.core.validate as Val
import @stage1.eval.value as EV
import @stage1.eval.machine as M
import @stage1.eval.format as FM

both : (Bool, Bool) -> Bool
both (true, true) = true
both _ = false

test_closure_and_scope : Unit -> Bool
test_closure_and_scope () = {
    let mid = ID.ModuleId(1)
    let prov = C.CoreProvenance(ByteSpan(0, 1), C.OriginExpr)
    let int_t = T.ty_int ()
    let fun_t = T.ty_fun_pure((int_t, int_t))
    let k_bid = ID.BinderId(mid, 10)
    let x_bid = ID.BinderId(mid, 11)
    let f_bid = ID.BinderId(mid, 12)
    let lam = C.CExprVal(C.CValLambda(x_bid, "x", int_t, C.CExprInfix(A.OpAdd, C.CExprVal(C.CValVar(x_bid, int_t, prov)), C.CExprVal(C.CValVar(k_bid, int_t, prov)), int_t, prov), fun_t, prov))
    let call = C.CExprScope(ID.NominalId(mid, 1, true), C.CExprApp(C.CExprVal(C.CValVar(f_bid, fun_t, prov)), C.CExprVal(C.CValInt("32", int_t, prov)), int_t, prov), int_t, prov)
    let inner = C.CExprLet(C.CPatVar(f_bid, "f", fun_t, prov), lam, call, int_t, prov)
    let body = C.CExprLet(C.CPatVar(k_bid, "k", int_t, prov), C.CExprVal(C.CValInt("10", int_t, prov)), inner, int_t, prov)
    let g = C.CoreGlobal(ID.BinderId(mid, 1), "main", T.mono_scheme(int_t), body, false, prov)
    let prog = C.CoreProgram(C.DialectPure, Nil, Cons(g, Nil), false, Nil, Nil, C.empty_index_metadata ())
    match Val.validate_program((prog, true)) {
        Val.ValidationFailed(_) => false
        Val.Validated(vc) => match M.eval_main((vc, 500)) {
            M.MainEvalOk(rv, ty, _, _) => S.equal((FM.format_result((FM.empty_name_table (), rv, ty)), "42 : Int"))
            _ => false
        }
    }
}

test_let_rec_and_newtype_format : Unit -> Bool
test_let_rec_and_newtype_format () = {
    let mid = ID.ModuleId(1)
    let prov = C.CoreProvenance(ByteSpan(0, 1), C.OriginExpr)
    let int_t = T.ty_int ()
    let bool_t = T.ty_bool ()
    let fun_t = T.ty_fun_pure((int_t, int_t))
    let f_bid = ID.BinderId(mid, 20)
    let n_bid = ID.BinderId(mid, 21)
    let cond = C.CExprInfix(A.OpEq, C.CExprVal(C.CValVar(n_bid, int_t, prov)), C.CExprVal(C.CValInt("0", int_t, prov)), bool_t, prov)
    let rec_call = C.CExprApp(C.CExprVal(C.CValVar(f_bid, fun_t, prov)), C.CExprVal(C.CValInt("0", int_t, prov)), int_t, prov)
    let body_match = C.CExprMatch(
        cond,
        Cons(
        C.CoreMatchArm(C.CPatBool(true, bool_t, prov), C.CExprVal(C.CValInt("7", int_t, prov)), prov),
        Cons(C.CoreMatchArm(C.CPatBool(false, bool_t, prov), rec_call, prov), Nil)
        ),
        int_t,
        prov
    )
    let lam = C.CExprVal(C.CValLambda(n_bid, "n", int_t, body_match, fun_t, prov))
    let rec_def = C.CoreRecDef(f_bid, "f", fun_t, lam, prov)
    let letrec = C.CExprLetRec(Cons(rec_def, Nil), C.CExprApp(C.CExprVal(C.CValVar(f_bid, fun_t, prov)), C.CExprVal(C.CValInt("1", int_t, prov)), int_t, prov), int_t, prov)
    let g = C.CoreGlobal(ID.BinderId(mid, 1), "main", T.mono_scheme(int_t), letrec, false, prov)
    let prog = C.CoreProgram(C.DialectPure, Nil, Cons(g, Nil), false, Nil, Nil, C.empty_index_metadata ())
    let ok_rec = match Val.validate_program((prog, true)) {
        Val.ValidationFailed(_) => false
        Val.Validated(vc) => match M.eval_main((vc, 500)) {
            M.MainEvalOk(EV.VInt(v), _, _, _) => I.equal((v, 7))
            _ => false
        }
    }
    let uid_nid = ID.NominalId(mid, 5, false)
    let uid_cid = ID.ConstructorId(uid_nid, 0)
    let pair_cid = ID.ConstructorId(uid_nid, 1)
    let nt = FM.NameTable(Cons((uid_nid, "UserId", true), Nil), Cons((uid_cid, "UserId", true), Cons((pair_cid, "Pair", false), Nil)))
    let ok_fmt = both((
        S.equal((FM.format_result((nt, EV.VConstructor(uid_cid, Some(EV.VInt(42))), T.TyNominal(uid_nid, Nil))), "42 : UserId")),
        S.equal((FM.format_value((nt, EV.VConstructor(pair_cid, Some(EV.VTuple(Cons(EV.VInt(1), Cons(EV.VInt(2), Nil))))))), "Pair(1, 2)"))
    ))
    both((ok_rec, ok_fmt))
}

test_global_const_and_large_div : Unit -> Bool
test_global_const_and_large_div () = {
    let mid = ID.ModuleId(1)
    let prov = C.CoreProvenance(ByteSpan(0, 1), C.OriginExpr)
    let int_t = T.ty_int ()
    let fun_t = T.ty_fun_pure((int_t, int_t))
    let k_bid = ID.BinderId(mid, 30)
    let f_bid = ID.BinderId(mid, 31)
    let x_bid = ID.BinderId(mid, 32)
    let g_k = C.CoreGlobal(k_bid, "k", T.mono_scheme(int_t), C.CExprInfix(A.OpDiv, C.CExprVal(C.CValInt("1000000000", int_t, prov)), C.CExprVal(C.CValInt("7", int_t, prov)), int_t, prov), false, prov)
    let g_f = C.CoreGlobal(f_bid, "add_k", T.mono_scheme(fun_t), C.CExprVal(C.CValLambda(x_bid, "x", int_t, C.CExprInfix(A.OpAdd, C.CExprVal(C.CValVar(x_bid, int_t, prov)), C.CExprVal(C.CValVar(k_bid, int_t, prov)), int_t, prov), fun_t, prov)), false, prov)
    let g_m = C.CoreGlobal(ID.BinderId(mid, 1), "main", T.mono_scheme(int_t), C.CExprApp(C.CExprVal(C.CValVar(f_bid, fun_t, prov)), C.CExprVal(C.CValInt("1", int_t, prov)), int_t, prov), false, prov)
    let prog = C.CoreProgram(C.DialectPure, Nil, Cons(g_k, Cons(g_f, Cons(g_m, Nil))), false, Nil, Nil, C.empty_index_metadata ())
    let ok_eval = match Val.validate_program((prog, true)) {
        Val.ValidationFailed(_) => false
        Val.Validated(vc) => match M.eval_main((vc, 500)) {
            M.MainEvalOk(EV.VInt(v), _, _, _) => I.equal((v, 142857143))
            _ => false
        }
    }
    let ok_str = S.equal((FM.format_value((FM.empty_name_table (), EV.VString("a\"b\nc"))), "\"a\\\"b\\nc\""))
    let ho_ty = T.ty_fun_pure((T.ty_fun_pure((int_t, int_t)), int_t))
    let ok_ho = S.equal((FM.format_ty((FM.empty_name_table (), ho_ty)), "(Int -> Int) -> Int"))
    both((ok_eval, both((ok_str, ok_ho))))
}

test_canonical_observation : Unit -> Bool
test_canonical_observation () = {
    let nt = FM.empty_name_table ()
    let text = "a\0\né héllo 世界😀"
    let bytes = S.to_utf8("a\0\n")
    let v = EV.VTuple(Cons(EV.VString(text), Cons(EV.VBytes(bytes), Nil)))
    S.equal((FM.format_value((nt, v)), "(\"a\\0\\ne\\u{301} héllo 世界😀\", [97, 0, 10])"))
}

closure_activation : (EV.RuntimeValue, ID.NominalId) -> Option<Int>
closure_activation (value, sid) = match value {
    EV.VClosure(_, _, _, env) => EV.scope_activation((env, sid))
    _ => None
}

distinct_activations : (Option<Int>, Option<Int>, Option<Int>) -> Bool
distinct_activations (Some(first), Some(second), None) = match I.equal((first, second)) {
    true => false
    false => true
}
distinct_activations _ = false

check_captured_values : (EV.RuntimeValue, ID.NominalId) -> Bool
check_captured_values (value, sid) = match value {
    EV.VTuple(Cons(first, Cons(second, Cons(outside, Nil)))) => distinct_activations((closure_activation((first, sid)), closure_activation((second, sid)), closure_activation((outside, sid))))
    _ => false
}

check_scope_snapshots : (M.MainEvalOutcome, ID.NominalId) -> Bool
check_scope_snapshots (outcome, sid) = match outcome {
    M.MainEvalOk(value, _, _, _) => check_captured_values((value, sid))
    _ => false
}

test_scope_reentry : Unit -> Bool
test_scope_reentry () = {
    let mid = ID.ModuleId(1)
    let prov = C.CoreProvenance(ByteSpan(0, 1), C.OriginExpr)
    let sid = ID.NominalId(mid, 1, true)
    let unit_t = T.ty_unit ()
    let int_t = T.ty_int ()
    let closure_t = T.ty_fun_pure((unit_t, int_t))
    let maker_t = T.ty_fun_pure((unit_t, closure_t))
    let maker_bid = ID.BinderId(mid, 10)
    let inner = C.CExprVal(C.CValLambda(ID.BinderId(mid, 11), "inner", unit_t, C.CExprVal(C.CValInt("42", int_t, prov)), closure_t, prov))
    let maker_body = C.CExprScope(sid, inner, closure_t, prov)
    let maker = C.CExprVal(C.CValLambda(ID.BinderId(mid, 12), "arg", unit_t, maker_body, maker_t, prov))
    let g_maker = C.CoreGlobal(maker_bid, "make", T.mono_scheme(maker_t), maker, false, prov)
    let call = C.CExprApp(C.CExprVal(C.CValVar(maker_bid, maker_t, prov)), C.CExprVal(C.CValUnit(unit_t, prov)), closure_t, prov)
    let outside = C.CExprVal(C.CValLambda(ID.BinderId(mid, 13), "outside", unit_t, C.CExprVal(C.CValInt("42", int_t, prov)), closure_t, prov))
    let result_ty = T.TyTuple(Cons(closure_t, Cons(closure_t, Cons(closure_t, Nil))))
    let result = C.CExprTuple(Cons(call, Cons(call, Cons(outside, Nil))), result_ty, prov)
    let g_main = C.CoreGlobal(ID.BinderId(mid, 1), "main", T.mono_scheme(result_ty), result, false, prov)
    let prog = C.CoreProgram(C.DialectPure, Nil, Cons(g_maker, Cons(g_main, Nil)), false, Nil, Nil, C.empty_index_metadata ())
    match Val.validate_program((prog, true)) {
        Val.ValidationFailed(_) => false
        Val.Validated(vc) => check_scope_snapshots((M.eval_main((vc, 500)), sid))
    }
}

main : Unit -> Bool
main () = both((test_scope_reentry (), both((test_canonical_observation (), both((test_closure_and_scope (), both((test_let_rec_and_newtype_format (), test_global_const_and_large_div ()))))))))
