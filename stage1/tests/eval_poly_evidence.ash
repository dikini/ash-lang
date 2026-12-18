//! End-to-end pure evaluator test for polymorphic interface evidence lowering and `implies` prerequisites.
import @builtin.integer as I
import @std.core.option (None, Some)
import @std.data.list (Nil, Cons)
import @stage1.source (ByteSpan)
import @stage1.surface.ast as A
import @stage1.module.header (EntryModule)
import @stage1.resolve.ids as ID
import @stage1.resolve.resolved as R
import @stage1.types.module_check as MC
import @stage1.core.validate as V
import @stage1.core.link as L
import @stage1.eval.value as EV
import @stage1.eval.machine as M

sp : Unit -> ByteSpan
sp () = ByteSpan(0, 1)

eval_checked : MC.CheckOutcome -> Bool
eval_checked (MC.CheckFailed(_)) = false
eval_checked (MC.Checked(cm)) = match L.link_and_validate((MC.extract_fragments(Cons(cm, Nil)), true)) {
    V.ValidationFailed(_) => false
    V.Validated(vc) => match M.eval_main((vc, 5000)) {
        M.MainEvalOk(EV.VInt(v), _, _, _) => I.equal((v, 42))
        _ => false
    }
}

main : Unit -> Bool
main () = {
    let mid = ID.ModuleId(1)
    let int_t = R.RTypeHead(R.RefPrimitive(A.PrimInt, sp ()), sp ())
    let unit_t = R.RTypeHead(R.RefPrimitive(A.PrimUnit, sp ()), sp ())
    let tv_s = ID.TypeVariableId(mid, 1)
    let tvr_s = ID.TypeVarRecord(tv_s, "T", ID.RKindType, sp ())
    let tv_m = ID.TypeVariableId(mid, 2)
    let tvr_m = ID.TypeVarRecord(tv_m, "T", ID.RKindType, sp ())
    let tv_f = ID.TypeVariableId(mid, 3)
    let tvr_f = ID.TypeVarRecord(tv_f, "T", ID.RKindType, sp ())
    let t_s = R.RTypeHead(R.RefTypeVar(tv_s, sp ()), sp ())
    let t_m = R.RTypeHead(R.RefTypeVar(tv_m, sp ()), sp ())
    let t_f = R.RTypeHead(R.RefTypeVar(tv_f, sp ()), sp ())
    let iid_s = ID.InterfaceId(mid, 1)
    let mid_c = ID.MethodId(iid_s, 0)
    let iid_m = ID.InterfaceId(mid, 2)
    let mid_z = ID.MethodId(iid_m, 0)
    let imp_s = ID.ImplId(mid, 1)
    let imp_m = ID.ImplId(mid, 2)
    let hbid_c = ID.BinderId(mid, 10)
    let hbid_z = ID.BinderId(mid, 11)
    let f_bid = ID.BinderId(mid, 12)
    let main_bid = ID.BinderId(mid, 13)
    let p_a = ID.BinderId(mid, 20)
    let p_b = ID.BinderId(mid, 21)
    let f_a = ID.BinderId(mid, 22)
    let f_b = ID.BinderId(mid, 23)
    let d_s = R.RDeclInterface(A.Private, iid_s, "S", Cons(tvr_s, Nil), None, Nil, Cons(R.ResolvedMethod(mid_c, "c", Nil, R.RTypeFunction(R.RTypeTuple(Cons(t_s, Cons(t_s, Nil)), sp ()), t_s, None, sp ()), sp ()), Nil), sp ())
    let d_m = R.RDeclInterface(A.Private, iid_m, "M", Cons(tvr_m, Nil), None, Cons(R.ResolvedInterfaceApp(iid_s, Cons(t_m, Nil), sp ()), Nil), Cons(R.ResolvedMethod(mid_z, "z", Nil, R.RTypeFunction(unit_t, t_m, None, sp ()), sp ()), Nil), sp ())
    let eq_c = R.ResolvedEquation(Cons(R.RPatTuple(Cons(R.RPatVar(p_a, "a", sp ()), Cons(R.RPatVar(p_b, "b", sp ()), Nil)), sp ()), Nil), R.RExprInfix(A.OpAdd, R.RExprRef(R.RefBinder(p_a, R.LocalOrigin, sp ())), R.RExprRef(R.RefBinder(p_b, R.LocalOrigin, sp ())), sp ()), sp ())
    let eq_z = R.ResolvedEquation(Cons(R.RPatUnit(sp ()), Nil), R.RExprInt("0", sp ()), sp ())
    let d_is = R.RDeclImpl(A.Private, imp_s, Nil, R.ResolvedInterfaceApp(iid_s, Cons(int_t, Nil), sp ()), Nil, Cons(R.ResolvedImplMethod(ID.ImplMethodId(imp_s, mid_c), mid_c, hbid_c, Cons(eq_c, Nil), sp ()), Nil), Nil, sp ())
    let d_im = R.RDeclImpl(A.Private, imp_m, Nil, R.ResolvedInterfaceApp(iid_m, Cons(int_t, Nil), sp ()), Nil, Cons(R.ResolvedImplMethod(ID.ImplMethodId(imp_m, mid_z), mid_z, hbid_z, Cons(eq_z, Nil), sp ()), Nil), Nil, sp ())
    let z_call = R.RExprApp(R.RExprRef(R.RefMethod(mid_z, R.LocalOrigin, ByteSpan(1, 2))), R.RExprUnit(sp ()), sp ())
    let c1 = R.RExprApp(R.RExprRef(R.RefMethod(mid_c, R.LocalOrigin, ByteSpan(3, 4))), R.RExprTuple(Cons(z_call, Cons(R.RExprRef(R.RefBinder(f_a, R.LocalOrigin, sp ())), Nil)), sp ()), sp ())
    let c2 = R.RExprApp(R.RExprRef(R.RefMethod(mid_c, R.LocalOrigin, ByteSpan(5, 6))), R.RExprTuple(Cons(c1, Cons(R.RExprRef(R.RefBinder(f_b, R.LocalOrigin, sp ())), Nil)), sp ()), sp ())
    let eq_f = R.ResolvedEquation(Cons(R.RPatTuple(Cons(R.RPatVar(f_a, "a", sp ()), Cons(R.RPatVar(f_b, "b", sp ()), Nil)), sp ()), Nil), c2, sp ())
    let req_f = R.ResolvedRequirement(ID.RequirementId(1, 1), R.ResolvedInterfaceApp(iid_m, Cons(t_f, Nil), sp ()), sp ())
    let d_f = R.RDeclGlobal(A.Private, A.EquationalPresentation, f_bid, "f", Cons(tvr_f, Nil), R.RTypeFunction(R.RTypeTuple(Cons(t_f, Cons(t_f, Nil)), sp ()), t_f, None, sp ()), Cons(req_f, Nil), None, R.ResolvedContract(None, None), Cons(eq_f, Nil), sp ())
    let eq_main = R.ResolvedEquation(Cons(R.RPatUnit(sp ()), Nil), R.RExprApp(R.RExprRef(R.RefBinder(f_bid, R.LocalOrigin, ByteSpan(7, 8))), R.RExprTuple(Cons(R.RExprInt("20", sp ()), Cons(R.RExprInt("22", sp ()), Nil)), sp ()), sp ()), sp ())
    let d_main = R.RDeclGlobal(A.Private, A.EquationalPresentation, main_bid, "main", Nil, R.RTypeFunction(unit_t, int_t, None, sp ()), Nil, None, R.ResolvedContract(None, None), Cons(eq_main, Nil), sp ())
    let decls = Cons(d_s, Cons(d_m, Cons(d_is, Cons(d_im, Cons(d_f, Cons(d_main, Nil))))))
    let eff_impls = Cons(ID.ImplFact(imp_s, iid_s, Nil, 0, 0, 1), Cons(ID.ImplFact(imp_m, iid_m, Nil, 0, 0, 2), Nil))
    let rm = R.ResolvedModule(mid, decls, eff_impls, Nil, Cons(tvr_s, Cons(tvr_m, Cons(tvr_f, Nil))), sp ())
    eval_checked(MC.check_resolved_module((EntryModule("t.ash"), rm, Nil)))
}
