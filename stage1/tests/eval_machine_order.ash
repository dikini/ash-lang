//! Explicit evaluator machine tests: left-to-right order, deep frame growth, and work-budget exhaustion (AD-0004, AD-0008).
import @builtin.integer as I
import @builtin.string as S
import @std.core.ord (Ordering, Gt, compare_int, sub_int)
import @std.data.list (List, Nil, Cons)
import @stage1.source (ByteSpan)
import @stage1.surface.ast as A
import @stage1.resolve.ids as ID
import @stage1.types.ty as T
import @stage1.core.core as C
import @stage1.core.validate as Val
import @stage1.eval.value as EV
import @stage1.eval.machine as M

both : (Bool, Bool) -> Bool
both (true, true) = true
both _ = false

build_deep_add : Int -> C.CoreExpr
build_deep_add depth = {
    let prov = C.CoreProvenance(ByteSpan(0, 1), C.OriginExpr)
    let int_t = T.ty_int ()
    let one = C.CExprVal(C.CValInt("1", int_t, prov))
    match I.equal((depth, 0)) {
        true => one
        false => C.CExprInfix(A.OpAdd, build_deep_add(sub_int((depth, 1))), one, int_t, prov)
    }
}

mk_single_prog : C.CoreExpr -> C.CoreProgram
mk_single_prog body = {
    let prov = C.CoreProvenance(ByteSpan(0, 1), C.OriginEquationalClause)
    let g = C.CoreGlobal(ID.BinderId(ID.ModuleId(1), 1), "main", T.mono_scheme(C.core_expr_ty(body)), body, false, prov)
    C.CoreProgram(C.DialectPure, Nil, Cons(g, Nil), false, Nil, Nil, C.empty_index_metadata ())
}

test_deep_frames : Unit -> Bool
test_deep_frames () = {
    let deep = build_deep_add(45)
    match Val.validate_program((mk_single_prog(deep), true)) {
        Val.ValidationFailed(_) => false
        Val.Validated(vc) => match M.eval_main((vc, 5000)) {
            M.MainEvalOk(EV.VInt(sum), _, _, max_d) => {
                let ok_sum = I.equal((sum, 46))
                let ok_depth = match compare_int((max_d, 40)) {
                    Gt => true
                    _ => false
                }
                both((ok_sum, ok_depth))
            }
            _ => false
        }
    }
}

test_budget_exhausted : Unit -> Bool
test_budget_exhausted () = {
    let deep = build_deep_add(40)
    match Val.validate_program((mk_single_prog(deep), true)) {
        Val.ValidationFailed(_) => false
        Val.Validated(vc) => match M.eval_main((vc, 10)) {
            M.MainEvalFailed(EV.RuntimeFailure(code, _, _), _, _) => S.equal((code, "runtime.work-budget-exhausted"))
            _ => false
        }
    }
}

test_left_to_right_order : Unit -> Bool
test_left_to_right_order () = {
    let prov = C.CoreProvenance(ByteSpan(0, 1), C.OriginExpr)
    let int_t = T.ty_int ()
    let div0 = C.CExprInfix(A.OpDiv, C.CExprVal(C.CValInt("1", int_t, prov)), C.CExprVal(C.CValInt("0", int_t, prov)), int_t, prov)
    let hole_rhs = C.CExprHole("rhs_should_not_run", int_t, prov)
    let expr = C.CExprInfix(A.OpAdd, div0, hole_rhs, int_t, prov)
    match Val.validate_program((mk_single_prog(expr), true)) {
        Val.ValidationFailed(_) => false
        Val.Validated(vc) => match M.eval_main((vc, 500)) {
            M.MainEvalFailed(EV.RuntimeFailure(code, _, _), _, _) => S.equal((code, "runtime.division-by-zero"))
            _ => false
        }
    }
}

main : Unit -> Bool
main () = both((test_deep_frames (), both((test_budget_exhausted (), test_left_to_right_order ()))))
