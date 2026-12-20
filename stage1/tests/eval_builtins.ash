//! Pure evaluator tests for @builtin.{integer,bytes,string} primitives over ValidatedCore.
import @builtin.integer as I
import @std.data.list (List, Nil, Cons)
import @stage1.source (ByteSpan)
import @stage1.resolve.ids as ID
import @stage1.types.ty as T
import @stage1.core.core as C
import @stage1.core.validate as Val
import @stage1.eval.value as EV
import @stage1.eval.machine as M

both : (Bool, Bool) -> Bool
both (true, true) = true
both _ = false

mk_prog : C.CoreExpr -> C.CoreProgram
mk_prog body = {
    let prov = C.CoreProvenance(ByteSpan(0, 1), C.OriginEquationalClause)
    let g = C.CoreGlobal(ID.BinderId(ID.ModuleId(1), 1), "main", T.mono_scheme(C.core_expr_ty(body)), body, false, prov)
    C.CoreProgram(C.DialectPure, Nil, Cons(g, Nil), false, Nil, Nil, C.empty_index_metadata ())
}

test_int_and_string_bytes : Unit -> Bool
test_int_and_string_bytes () = {
    let prov = C.CoreProvenance(ByteSpan(0, 1), C.OriginExpr)
    let int_t = T.ty_int ()
    let bool_t = T.ty_bool ()
    let str_t = T.ty_string ()
    let bytes_t = T.ty_bytes ()
    let int_pair = T.TyTuple(Cons(int_t, Cons(int_t, Nil)))
    let to_utf8 = C.CExprVal(C.CValVar(ID.BinderId(ID.ModuleId(102), 1), T.ty_fun_pure((str_t, bytes_t)), prov))
    let b_len = C.CExprVal(C.CValVar(ID.BinderId(ID.ModuleId(101), 2), T.ty_fun_pure((bytes_t, int_t)), prov))
    let i_add = C.CExprVal(C.CValVar(ID.BinderId(ID.ModuleId(100), 2), T.ty_fun_pure((int_pair, int_t)), prov))
    let i_eq = C.CExprVal(C.CValVar(ID.BinderId(ID.ModuleId(100), 4), T.ty_fun_pure((int_pair, bool_t)), prov))
    let bs = C.CExprApp(to_utf8, C.CExprVal(C.CValString("hi", str_t, prov)), bytes_t, prov)
    let n = C.CExprApp(b_len, bs, int_t, prov)
    let sum = C.CExprApp(i_add, C.CExprTuple(Cons(n, Cons(C.CExprVal(C.CValInt("40", int_t, prov)), Nil)), int_pair, prov), int_t, prov)
    let eq_expr = C.CExprApp(i_eq, C.CExprTuple(Cons(sum, Cons(C.CExprVal(C.CValInt("42", int_t, prov)), Nil)), int_pair, prov), bool_t, prov)
    match Val.validate_program((mk_prog(eq_expr), true)) {
        Val.ValidationFailed(_) => false
        Val.Validated(vc) => match M.eval_main((vc, 500)) {
            M.MainEvalOk(EV.VBool(b), _, _, _) => b
            _ => false
        }
    }
}

test_split_base256 : Unit -> Bool
test_split_base256 () = {
    let prov = C.CoreProvenance(ByteSpan(0, 1), C.OriginExpr)
    let int_t = T.ty_int ()
    let split_nid = ID.NominalId(ID.ModuleId(100), 1, false)
    let split_ty = T.TyNominal(split_nid, Nil)
    let split_fn = C.CExprVal(C.CValVar(ID.BinderId(ID.ModuleId(100), 1), T.ty_fun_pure((int_t, split_ty)), prov))
    let call = C.CExprApp(split_fn, C.CExprVal(C.CValInt("260", int_t, prov)), split_ty, prov)
    let q_bid = ID.BinderId(ID.ModuleId(1), 10)
    let r_bid = ID.BinderId(ID.ModuleId(1), 11)
    let parts_pat = C.CPatConstructor(
        ID.ConstructorId(split_nid, 0),
        Cons(C.CPatTuple(Cons(C.CPatVar(q_bid, "q", int_t, prov), Cons(C.CPatVar(r_bid, "r", int_t, prov), Nil)), T.TyTuple(Cons(int_t, Cons(int_t, Nil))), prov), Nil),
        split_ty,
        prov
    )
    let neg_pat = C.CPatConstructor(ID.ConstructorId(split_nid, 1), Nil, split_ty, prov)
    let body = C.CExprMatch(
        call,
        Cons(
        C.CoreMatchArm(parts_pat, C.CExprVal(C.CValVar(r_bid, int_t, prov)), prov),
        Cons(C.CoreMatchArm(neg_pat, C.CExprVal(C.CValInt("0", int_t, prov)), prov), Nil)
        ),
        int_t,
        prov
    )
    match Val.validate_program((mk_prog(body), true)) {
        Val.ValidationFailed(_) => false
        Val.Validated(vc) => match M.eval_main((vc, 500)) {
            M.MainEvalOk(EV.VInt(r), _, _, _) => I.equal((r, 4))
            _ => false
        }
    }
}

main : Unit -> Bool
main () = both((test_int_and_string_bytes (), test_split_base256 ()))
