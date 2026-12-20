//! Pure evaluator tests for @builtin.machine I32 scalars, checked/unchecked arithmetic, nested i32_handle, and laws.
import @builtin.integer as I
import @builtin.string as S
import @std.core.option (Option, None, Some)
import @std.data.list (List, Nil, Cons)
import @stage1.source (ByteSpan)
import @stage1.resolve.ids as ID
import @stage1.types.ty as T
import @stage1.types.qual as Q
import @stage1.core.core as C
import @stage1.core.validate as Val
import @stage1.eval.value as EV
import @stage1.eval.builtins as BI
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

test_nested_i32_handle : Unit -> Bool
test_nested_i32_handle () = {
    let prov = C.CoreProvenance(ByteSpan(0, 1), C.OriginExpr)
    let int_t = T.ty_int ()
    let unit_t = T.ty_unit ()
    let mm = ID.ModuleId(104)
    let i32_t = T.TyNominal(ID.NominalId(mm, 5, false), Nil)
    let i32_pair = T.TyTuple(Cons(i32_t, Cons(i32_t, Nil)))
    let conv_nid = ID.NominalId(mm, 16, false)
    let conv_ty = T.TyNominal(conv_nid, Nil)
    let arith_nid = ID.NominalId(mm, 17, false)
    let arith_ty = T.TyNominal(arith_nid, Nil)
    let fail_row = T.EffectRowTy(Cons(T.EffectInstanceTy(ID.EffectId(mm, 1), Nil), Nil), None)
    let thunk_ty = T.TyFun(unit_t, i32_t, fail_row, Q.empty_authority ())
    let from_int = C.CExprVal(C.CValVar(ID.BinderId(mm, 1), T.ty_fun_pure((int_t, conv_ty)), prov))
    let to_int = C.CExprVal(C.CValVar(ID.BinderId(mm, 2), T.ty_fun_pure((i32_t, int_t)), prov))
    let c_add = C.CExprVal(C.CValVar(ID.BinderId(mm, 7), T.TyFun(i32_pair, i32_t, fail_row, Q.empty_authority ()), prov))
    let handle_fn = C.CExprVal(C.CValVar(ID.BinderId(mm, 10), T.ty_fun_pure((thunk_ty, arith_ty)), prov))
    let max_bid = ID.BinderId(ID.ModuleId(1), 10)
    let two_bid = ID.BinderId(ID.ModuleId(1), 11)
    let u1_bid = ID.BinderId(ID.ModuleId(1), 12)
    let u2_bid = ID.BinderId(ID.ModuleId(1), 13)
    let v_bid = ID.BinderId(ID.ModuleId(1), 14)
    let inner_thunk = C.CExprVal(
        C.CValLambda(
        u1_bid,
        "_",
        unit_t,
        C.CExprApp(c_add, C.CExprTuple(Cons(C.CExprVal(C.CValVar(max_bid, i32_t, prov)), Cons(C.CExprVal(C.CValVar(two_bid, i32_t, prov)), Nil)), i32_pair, prov), i32_t, prov),
        thunk_ty,
        prov
        )
    )
    let inner_call = C.CExprApp(handle_fn, inner_thunk, arith_ty, prov)
    let fallback_add = C.CExprApp(c_add, C.CExprTuple(Cons(C.CExprVal(C.CValVar(two_bid, i32_t, prov)), Cons(C.CExprVal(C.CValVar(two_bid, i32_t, prov)), Nil)), i32_pair, prov), i32_t, prov)
    let outer_body = C.CExprMatch(
        inner_call,
        Cons(
        C.CoreMatchArm(C.CPatConstructor(ID.ConstructorId(arith_nid, 2), Nil, arith_ty, prov), fallback_add, prov),
        Cons(C.CoreMatchArm(C.CPatWildcard(arith_ty, prov), C.CExprVal(C.CValVar(two_bid, i32_t, prov)), prov), Nil)
        ),
        i32_t,
        prov
    )
    let outer_thunk = C.CExprVal(C.CValLambda(u2_bid, "_", unit_t, outer_body, thunk_ty, prov))
    let outer_res = C.CExprApp(handle_fn, outer_thunk, arith_ty, prov)
    let extract_int = C.CExprMatch(
        outer_res,
        Cons(
        C.CoreMatchArm(C.CPatConstructor(ID.ConstructorId(arith_nid, 0), Cons(C.CPatVar(v_bid, "v", i32_t, prov), Nil), arith_ty, prov), C.CExprApp(to_int, C.CExprVal(C.CValVar(v_bid, i32_t, prov)), int_t, prov), prov),
        Cons(C.CoreMatchArm(C.CPatWildcard(arith_ty, prov), C.CExprVal(C.CValInt("0", int_t, prov)), prov), Nil)
        ),
        int_t,
        prov
    )
    let conv_two = C.CExprApp(from_int, C.CExprVal(C.CValInt("2", int_t, prov)), conv_ty, prov)
    let bind_two = C.CExprMatch(
        conv_two,
        Cons(
        C.CoreMatchArm(C.CPatConstructor(ID.ConstructorId(conv_nid, 0), Cons(C.CPatVar(two_bid, "t", i32_t, prov), Nil), conv_ty, prov), extract_int, prov),
        Cons(C.CoreMatchArm(C.CPatWildcard(conv_ty, prov), C.CExprVal(C.CValInt("0", int_t, prov)), prov), Nil)
        ),
        int_t,
        prov
    )
    let conv_max = C.CExprApp(from_int, C.CExprVal(C.CValInt("2147483647", int_t, prov)), conv_ty, prov)
    let full = C.CExprMatch(
        conv_max,
        Cons(
        C.CoreMatchArm(C.CPatConstructor(ID.ConstructorId(conv_nid, 0), Cons(C.CPatVar(max_bid, "m", i32_t, prov), Nil), conv_ty, prov), bind_two, prov),
        Cons(C.CoreMatchArm(C.CPatWildcard(conv_ty, prov), C.CExprVal(C.CValInt("0", int_t, prov)), prov), Nil)
        ),
        int_t,
        prov
    )
    match Val.validate_program((mk_prog(full), true)) {
        Val.ValidationFailed(_) => false
        Val.Validated(vc) => match M.eval_main((vc, 500)) {
            M.MainEvalOk(EV.VInt(v), _, _, _) => I.equal((v, 4))
            _ => false
        }
    }
}

test_unhandled_overflow_and_laws : Unit -> Bool
test_unhandled_overflow_and_laws () = {
    let sp = ByteSpan(0, 1)
    let max_v = EV.VMachineI32(2147483647)
    let one_v = EV.VMachineI32(1)
    let ok_ov = match BI.apply_builtin((EV.BMachineI32CheckedAdd, EV.VTuple(Cons(max_v, Cons(one_v, Nil))), sp)) {
        BI.PrimI32Overflow(_) => true
        _ => false
    }
    let ok_sub = match BI.apply_builtin((EV.BMachineI32Sub, EV.VTuple(Cons(EV.VMachineI32(10), Cons(EV.VMachineI32(3), Nil))), sp)) {
        BI.PrimOk(EV.VConstructor(cid, Some(EV.VMachineI32(v)))) => both((ID.constructor_id_equal((cid, ID.ConstructorId(ID.NominalId(ID.ModuleId(104), 17, false), 0))), I.equal((v, 7))))
        _ => false
    }
    let ok_eq = match BI.apply_builtin((EV.BMachineI32Eq, EV.VTuple(Cons(one_v, Cons(one_v, Nil))), sp)) {
        BI.PrimOk(EV.VMachineI32(v)) => I.equal((v, 1))
        _ => false
    }
    let ok_law = S.equal((match EV.range_class_to_status(BI.classify_i32_range(2147483648)) {
        EV.ArithOverflow => "ov"
        EV.ArithOk => "ok"
        }, "ov"))
    both((both((ok_ov, ok_sub)), both((ok_eq, ok_law))))
}

main : Unit -> Bool
main () = both((test_nested_i32_handle (), test_unhandled_overflow_and_laws ()))
