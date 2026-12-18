//! Regression test: interface-backed resumable/abortive `perform`, `handle`, and fixed effectful callables (TASK-0104).
import @builtin.integer as I
import @std.core.option (Option, None, Some)
import @std.data.list (List, Nil, Cons)
import @stage1.source (ByteSpan)
import @stage1.surface.ast as A
import @stage1.module.header (CanonicalModulePath, EntryModule)
import @stage1.resolve.ids as ID
import @stage1.resolve.resolved as R
import @stage1.types.module_check as MC
import @stage1.core.link as LK
import @stage1.core.validate as CV
import @stage1.eval.value as EV
import @stage1.eval.machine as M

sp : Unit -> ByteSpan
sp () = ByteSpan(0, 1)

eval_checked_int : (MC.CheckOutcome, Int) -> Bool
eval_checked_int (MC.CheckFailed(_), _) = false
eval_checked_int (MC.Checked(cm), expected) = match LK.link_and_validate((MC.extract_fragments(Cons(cm, Nil)), true)) {
    CV.ValidationFailed(_) => false
    CV.Validated(vc) => match M.eval_main((vc, 5000)) {
        M.MainEvalOk(EV.VInt(v), _, _, _) => I.equal((v, expected))
        _ => false
    }
}

/// Tests resumable `perform`, fixed effectful callable + local alias, and abortive `perform`.
test_resumable_and_fixed : Unit -> Bool
test_resumable_and_fixed () = {
    let mid = ID.ModuleId(1)
    let int_t = R.RTypeHead(R.RefPrimitive(A.PrimInt, sp ()), sp ())
    let unit_t = R.RTypeHead(R.RefPrimitive(A.PrimUnit, sp ()), sp ())
    // interface IAdd<H, A> { ask : (H, Int, Int -> A) -> A }
    let iid = ID.InterfaceId(mid, 1)
    let meth_ask = ID.MethodId(iid, 1)
    let tv_h = ID.TypeVariableId(mid, 1)
    let tv_a = ID.TypeVariableId(mid, 2)
    let tvr_h = ID.TypeVarRecord(tv_h, "H", ID.RKindType, sp ())
    let tvr_a = ID.TypeVarRecord(tv_a, "A", ID.RKindType, sp ())
    let th = R.RTypeHead(R.RefTypeVar(tv_h, sp ()), sp ())
    let ta = R.RTypeHead(R.RefTypeVar(tv_a, sp ()), sp ())
    let ask_ty = R.RTypeFunction(R.RTypeTuple(Cons(th, Cons(int_t, Cons(R.RTypeFunction(int_t, ta, None, sp ()), Nil))), sp ()), ta, None, sp ())
    let d_iface = R.RDeclInterface(A.Private, iid, "IAdd", Cons(tvr_h, Cons(tvr_a, Nil)), None, Nil, Cons(R.ResolvedMethod(meth_ask, "ask", Nil, ask_ty, sp ()), Nil), sp ())
    // effect Ask handler<H2, A2> uses IAdd<H2, A2>
    let eid = ID.EffectId(mid, 1)
    let tv_h2 = ID.TypeVariableId(mid, 3)
    let tv_a2 = ID.TypeVariableId(mid, 4)
    let tvr_h2 = ID.TypeVarRecord(tv_h2, "H2", ID.RKindType, sp ())
    let tvr_a2 = ID.TypeVarRecord(tv_a2, "A2", ID.RKindType, sp ())
    let hspec = R.ResolvedEffectHandlerSpec(tvr_h2, tvr_a2, R.ResolvedInterfaceApp(iid, Cons(R.RTypeHead(R.RefTypeVar(tv_h2, sp ()), sp ()), Cons(R.RTypeHead(R.RefTypeVar(tv_a2, sp ()), sp ()), Nil)), sp ()), sp ())
    let d_eff = R.RDeclEffect(A.Private, eid, "Ask", Nil, Some(hspec), sp ())
    // impl IAdd<Int, Int> { ask (h, x, k) = k (h + x) * 10 + x }
    let imp_id = ID.ImplId(mid, 1)
    let imp_bid = ID.BinderId(mid, 1)
    let pb_h = ID.BinderId(mid, 2)
    let pb_x = ID.BinderId(mid, 3)
    let pb_k = ID.BinderId(mid, 4)
    let resumed = R.RExprApp(R.RExprRef(R.RefBinder(pb_k, R.LocalOrigin, sp ())), R.RExprInfix(A.OpAdd, R.RExprRef(R.RefBinder(pb_h, R.LocalOrigin, sp ())), R.RExprRef(R.RefBinder(pb_x, R.LocalOrigin, sp ())), sp ()), sp ())
    let imp_body = R.RExprInfix(A.OpAdd, R.RExprInfix(A.OpMul, resumed, R.RExprInt("10", sp ()), sp ()), R.RExprRef(R.RefBinder(pb_x, R.LocalOrigin, sp ())), sp ())
    let imp_pat = R.RPatTuple(Cons(R.RPatVar(pb_h, "h", sp ()), Cons(R.RPatVar(pb_x, "x", sp ()), Cons(R.RPatVar(pb_k, "k", sp ()), Nil))), sp ())
    let imp_eq = R.ResolvedEquation(Cons(imp_pat, Nil), imp_body, sp ())
    let d_impl = R.RDeclImpl(A.Private, imp_id, Nil, R.ResolvedInterfaceApp(iid, Cons(int_t, Cons(int_t, Nil)), sp ()), Nil, Cons(R.ResolvedImplMethod(ID.ImplMethodId(imp_id, meth_ask), meth_ask, imp_bid, Cons(imp_eq, Nil), sp ()), Nil), Nil, sp ())
    // run k body = body (10, k)
    let run_bid = ID.BinderId(mid, 5)
    let rb_body = ID.BinderId(mid, 6)
    let rb_k = ID.BinderId(mid, 7)
    let run_body = R.RExprApp(R.RExprRef(R.RefBinder(rb_body, R.LocalOrigin, sp ())), R.RExprTuple(Cons(R.RExprInt("10", sp ()), Cons(R.RExprRef(R.RefBinder(rb_k, R.LocalOrigin, sp ())), Nil)), sp ()), sp ())
    let finish_ty = R.RTypeFunction(int_t, int_t, None, sp ())
    let body_param = R.RTypeTuple(Cons(int_t, Cons(finish_ty, Nil)), sp ())
    let callback_ty = R.RTypeFunction(body_param, int_t, None, sp ())
    let run_ty = R.RTypeFunction(finish_ty, R.RTypeFunction(callback_ty, int_t, None, sp ()), None, sp ())
    let run_pats = Cons(R.RPatVar(rb_k, "k", sp ()), Cons(R.RPatVar(rb_body, "body", sp ()), Nil))
    let d_run = R.RDeclGlobal(A.Private, A.EquationalPresentation, run_bid, "run", Nil, run_ty, Nil, None, R.ResolvedContract(None, None), Cons(R.ResolvedEquation(run_pats, run_body, sp ()), Nil), sp ())
    // prog n = (perform Ask.ask (n)) + (perform Ask.ask (n + 1))
    let prog_bid = ID.BinderId(mid, 8)
    let pb_n = ID.BinderId(mid, 9)
    let n = R.RExprRef(R.RefBinder(pb_n, R.LocalOrigin, sp ()))
    let ask_inst = R.ResolvedEffectInstance(eid, Nil, sp ())
    let req1 = R.RExprEffectRequest(ask_inst, "ask", Some(n), ByteSpan(10, 15))
    let req2 = R.RExprEffectRequest(ask_inst, "ask", Some(R.RExprInfix(A.OpAdd, n, R.RExprInt("1", sp ()), sp ())), ByteSpan(20, 25))
    let prog_body = R.RExprInfix(A.OpAdd, req1, req2, sp ())
    let fixed_c = R.ResolvedFixedEffectContract(Cons(R.ResolvedFixedEffectSlot(ask_inst, int_t, sp ()), Nil), int_t)
    let prog_ty = R.RTypeFunction(int_t, int_t, Some(R.ResolvedEffectRow(Cons(ask_inst, Nil), None, sp ())), sp ())
    let d_prog = R.RDeclGlobal(A.Private, A.EquationalPresentation, prog_bid, "prog", Nil, prog_ty, Nil, Some(fixed_c), R.ResolvedContract(None, None), Cons(R.ResolvedEquation(Cons(R.RPatVar(pb_n, "n", sp ()), Nil), prog_body, sp ()), Nil), sp ())
    // The marker digits are 6 then 5 as the two requests unwind.
    let main_bid = ID.BinderId(mid, 12)
    let lb_f = ID.BinderId(mid, 13)
    let call_f = R.RExprApp(R.RExprRef(R.RefBinder(lb_f, R.LocalOrigin, ByteSpan(30, 31))), R.RExprInt("5", sp ()), ByteSpan(30, 35))
    let pred = R.ResolvedEffectMatch(iid, "ask", Some(int_t), sp ())
    let h_expr = R.RExprEffectHandler(Nil, Cons(pred, Nil), true, R.RExprRef(R.RefBinder(run_bid, R.LocalOrigin, sp ())), call_f, ByteSpan(40, 50))
    let main_body = R.RExprBlock(Cons(R.RBlockLet(R.RPatVar(lb_f, "f", sp ()), None, R.RExprRef(R.RefBinder(prog_bid, R.LocalOrigin, sp ())), sp ()), Nil), h_expr, sp ())
    let d_main = R.RDeclGlobal(A.Private, A.EquationalPresentation, main_bid, "main", Nil, R.RTypeFunction(unit_t, int_t, None, sp ()), Nil, None, R.ResolvedContract(None, None), Cons(R.ResolvedEquation(Cons(R.RPatUnit(sp ()), Nil), main_body, sp ()), Nil), sp ())
    let decls = Cons(d_iface, Cons(d_eff, Cons(d_impl, Cons(d_run, Cons(d_prog, Cons(d_main, Nil))))))
    let eff_impls = Cons(ID.ImplFact(imp_id, iid, Nil, 0, 0, 1), Nil)
    let rm = R.ResolvedModule(mid, decls, eff_impls, Nil, Cons(tvr_h, Cons(tvr_a, Cons(tvr_h2, Cons(tvr_a2, Nil)))), sp ())
    eval_checked_int((MC.check_resolved_module((EntryModule("t.ash"), rm, Nil)), 3165))
}

/// Tests abortive `perform` skipping the remaining continuation.
test_abortive_effect : Unit -> Bool
test_abortive_effect () = {
    let mid = ID.ModuleId(1)
    let int_t = R.RTypeHead(R.RefPrimitive(A.PrimInt, sp ()), sp ())
    let unit_t = R.RTypeHead(R.RefPrimitive(A.PrimUnit, sp ()), sp ())
    let iid = ID.InterfaceId(mid, 1)
    let meth_fail = ID.MethodId(iid, 1)
    let tv_h = ID.TypeVariableId(mid, 1)
    let tv_a = ID.TypeVariableId(mid, 2)
    let tvr_h = ID.TypeVarRecord(tv_h, "H", ID.RKindType, sp ())
    let tvr_a = ID.TypeVarRecord(tv_a, "A", ID.RKindType, sp ())
    let th = R.RTypeHead(R.RefTypeVar(tv_h, sp ()), sp ())
    let ta = R.RTypeHead(R.RefTypeVar(tv_a, sp ()), sp ())
    let fail_ty = R.RTypeFunction(R.RTypeTuple(Cons(th, Cons(int_t, Nil)), sp ()), ta, None, sp ())
    let d_iface = R.RDeclInterface(A.Private, iid, "IFail", Cons(tvr_h, Cons(tvr_a, Nil)), None, Nil, Cons(R.ResolvedMethod(meth_fail, "fail", Nil, fail_ty, sp ()), Nil), sp ())
    let eid = ID.EffectId(mid, 1)
    let tv_h2 = ID.TypeVariableId(mid, 3)
    let tv_a2 = ID.TypeVariableId(mid, 4)
    let tvr_h2 = ID.TypeVarRecord(tv_h2, "H2", ID.RKindType, sp ())
    let tvr_a2 = ID.TypeVarRecord(tv_a2, "A2", ID.RKindType, sp ())
    let hspec = R.ResolvedEffectHandlerSpec(tvr_h2, tvr_a2, R.ResolvedInterfaceApp(iid, Cons(R.RTypeHead(R.RefTypeVar(tv_h2, sp ()), sp ()), Cons(R.RTypeHead(R.RefTypeVar(tv_a2, sp ()), sp ()), Nil)), sp ()), sp ())
    let d_eff = R.RDeclEffect(A.Private, eid, "Fail", Nil, Some(hspec), sp ())
    let imp_id = ID.ImplId(mid, 1)
    let imp_bid = ID.BinderId(mid, 1)
    let pb_x = ID.BinderId(mid, 2)
    let imp_pat = R.RPatTuple(Cons(R.RPatWildcard(sp ()), Cons(R.RPatVar(pb_x, "x", sp ()), Nil)), sp ())
    let imp_eq = R.ResolvedEquation(Cons(imp_pat, Nil), R.RExprRef(R.RefBinder(pb_x, R.LocalOrigin, sp ())), sp ())
    let d_impl = R.RDeclImpl(A.Private, imp_id, Nil, R.ResolvedInterfaceApp(iid, Cons(unit_t, Cons(int_t, Nil)), sp ()), Nil, Cons(R.ResolvedImplMethod(ID.ImplMethodId(imp_id, meth_fail), meth_fail, imp_bid, Cons(imp_eq, Nil), sp ()), Nil), Nil, sp ())
    let run_bid = ID.BinderId(mid, 3)
    let rb_body = ID.BinderId(mid, 4)
    let rb_x = ID.BinderId(mid, 5)
    let id_lam = R.RExprLambda(Cons(R.RPatVar(rb_x, "x", sp ()), Nil), None, R.RExprRef(R.RefBinder(rb_x, R.LocalOrigin, sp ())), sp ())
    let run_body = R.RExprApp(R.RExprRef(R.RefBinder(rb_body, R.LocalOrigin, sp ())), R.RExprTuple(Cons(R.RExprUnit(sp ()), Cons(id_lam, Nil)), sp ()), sp ())
    let run_ty = R.RTypeFunction(R.RTypeFunction(R.RTypeTuple(Cons(unit_t, Cons(R.RTypeFunction(int_t, int_t, None, sp ()), Nil)), sp ()), int_t, None, sp ()), int_t, None, sp ())
    let d_run = R.RDeclGlobal(A.Private, A.EquationalPresentation, run_bid, "run", Nil, run_ty, Nil, None, R.ResolvedContract(None, None), Cons(R.ResolvedEquation(Cons(R.RPatVar(rb_body, "body", sp ()), Nil), run_body, sp ()), Nil), sp ())
    // main () = handle (Fail) using (run) { let x = perform Fail.fail (99); x + 1 } => 99 (continuation skipped!)
    let main_bid = ID.BinderId(mid, 6)
    let lb_x = ID.BinderId(mid, 7)
    let fail_inst = R.ResolvedEffectInstance(eid, Nil, sp ())
    let req = R.RExprEffectRequest(fail_inst, "fail", Some(R.RExprInt("99", sp ())), ByteSpan(10, 20))
    let body = R.RExprBlock(Cons(R.RBlockLet(R.RPatVar(lb_x, "x", sp ()), None, req, sp ()), Nil), R.RExprInfix(A.OpAdd, R.RExprRef(R.RefBinder(lb_x, R.LocalOrigin, sp ())), R.RExprInt("1", sp ()), sp ()), sp ())
    let h_expr = R.RExprEffectHandler(Cons(fail_inst, Nil), Nil, false, R.RExprRef(R.RefBinder(run_bid, R.LocalOrigin, sp ())), body, ByteSpan(30, 40))
    let d_main = R.RDeclGlobal(A.Private, A.EquationalPresentation, main_bid, "main", Nil, R.RTypeFunction(unit_t, int_t, None, sp ()), Nil, None, R.ResolvedContract(None, None), Cons(R.ResolvedEquation(Cons(R.RPatUnit(sp ()), Nil), h_expr, sp ()), Nil), sp ())
    let decls = Cons(d_iface, Cons(d_eff, Cons(d_impl, Cons(d_run, Cons(d_main, Nil)))))
    let eff_impls = Cons(ID.ImplFact(imp_id, iid, Nil, 0, 0, 1), Nil)
    let rm = R.ResolvedModule(mid, decls, eff_impls, Nil, Cons(tvr_h, Cons(tvr_a, Cons(tvr_h2, Cons(tvr_a2, Nil)))), sp ())
    eval_checked_int((MC.check_resolved_module((EntryModule("t.ash"), rm, Nil)), 99))
}

main : Unit -> Bool
main () = match test_resumable_and_fixed () {
    false => false
    true => test_abortive_effect ()
}
