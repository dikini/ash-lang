//! Pure tests for independent Core validation, malformed-Core rejection, and validated transforms (AD-0007).
import @builtin.string as S
import @std.core.option (None, Some)
import @std.core.ord (sub_int)
import @std.data.list (List, Nil, Cons)
import @stage1.source (ByteSpan)
import @stage1.resolve.ids as ID
import @stage1.types.ty as T
import @stage1.core.core as C
import @stage1.core.validate as V
import @stage1.core.transform as TR

both : (Bool, Bool) -> Bool
both (true, true) = true
both _ = false

all_true : List<Bool> -> Bool
all_true xs = match xs {
    Nil => true
    Cons(x, rest) => both((x, all_true(rest)))
}

has_err_code : (V.ValidationOutcome, String) -> Bool
has_err_code (out, code) = match out {
    V.Validated(_) => false
    V.ValidationFailed(errs) => list_has_code((errs, code))
}

list_has_code : (List<V.CoreValidationError>, String) -> Bool
list_has_code (errs, code) = match errs {
    Nil => false
    Cons(e, rest) => {
        let V.CoreValidationError(c, _, _) = e
        match S.equal((c, code)) {
            true => true
            false => list_has_code((rest, code))
        }
    }
}

is_valid : V.ValidationOutcome -> Bool
is_valid (V.Validated(_)) = true
is_valid (V.ValidationFailed(_)) = false

test_evidence_admission : Unit -> Bool
test_evidence_admission () = {
    let owner = ID.ModuleId(2)
    let iface = ID.InterfaceId(owner, 1)
    let mid = ID.MethodId(iface, 1)
    let impl_method = ID.ImplMethodId(ID.ImplId(owner, 1), mid)
    let wrong_impl_method = ID.ImplMethodId(ID.ImplId(owner, 2), mid)
    let bid = ID.BinderId(owner, 1)
    let wrong_bid = ID.BinderId(owner, 2)
    let local_bid = ID.BinderId(owner, 3)
    let consumer_bid = ID.BinderId(owner, 4)
    let ev_bid = ID.BinderId(owner, 5)
    let sp = ByteSpan(0, 1)
    let prov = C.CoreProvenance(sp, C.OriginExpr)
    let tv = ID.TypeVariableId(owner, 1)
    let ev_tv = ID.TypeVariableId(owner, sub_int((0, 2)))
    let tv_record = ID.TypeVarRecord(tv, "X", ID.RKindType, sp)
    let ev_record = ID.TypeVarRecord(ev_tv, "X", ID.RKindType, sp)
    let bad_record = ID.TypeVarRecord(ev_tv, "X", ID.RKindEffectRow, sp)
    let int_t = T.ty_int ()
    let actual_body_ty = T.ty_fun_pure((T.TyVar(tv), int_t))
    let adapter_body_ty = T.ty_fun_pure((T.TyVar(ev_tv), int_t))
    let ev_ty = T.TyEvidence(mid, Cons(int_t, Nil), Cons(ev_record, Nil), adapter_body_ty)
    let wrong_kind_ty = T.TyEvidence(mid, Cons(int_t, Nil), Cons(bad_record, Nil), adapter_body_ty)
    let wrong_head_ty = T.TyEvidence(mid, Cons(T.ty_bool (), Nil), Cons(ev_record, Nil), adapter_body_ty)
    let result = C.CExprVal(C.CValInt("42", int_t, prov))
    let body = C.CExprVal(C.CValLambda(local_bid, "ignored", T.TyVar(tv), result, actual_body_ty, prov))
    let sch = T.Scheme(Cons(tv_record, Nil), Nil, actual_body_ty)
    let method_global = C.CoreImplementationMethod(impl_method, C.CoreGlobal(bid, "_impl_method", sch, body, false, prov))
    let other_global = C.CoreImplementationMethod(wrong_impl_method, C.CoreGlobal(wrong_bid, "_impl_method", sch, body, false, prov))
    let consumer_ty = T.ty_fun_pure((ev_ty, int_t))
    let consumer = C.CExprVal(C.CValLambda(ev_bid, "$ev", ev_ty, result, consumer_ty, prov))
    let consumer_global = C.CoreGlobal(consumer_bid, "consume", T.mono_scheme(consumer_ty), consumer, false, prov)
    let globals = Cons(method_global, Cons(other_global, Cons(consumer_global, Nil)))
    let target = C.CExprVal(C.CValVar(consumer_bid, consumer_ty, prov))
    let proper_ref = C.CExprVal(C.CValVar(bid, adapter_body_ty, prov))
    let wrong_ref = C.CExprVal(C.CValVar(wrong_bid, adapter_body_ty, prov))
    let good = evidence_application((globals, target, impl_method, proper_ref, ev_ty, prov))
    let wrong_producer = evidence_application((globals, target, impl_method, wrong_ref, ev_ty, prov))
    let wrong_kind = evidence_application((globals, target, impl_method, proper_ref, wrong_kind_ty, prov))
    let wrong_head = evidence_application((globals, target, impl_method, proper_ref, wrong_head_ty, prov))
    let valid = is_valid(good)
    let rejects_producer = has_err_code((wrong_producer, "core.evidence-producer"))
    let rejects_kind = has_err_code((wrong_kind, "core.application-type"))
    let rejects_head = has_err_code((wrong_head, "core.application-type"))
    let adapter = C.CExprEvidence(impl_method, proper_ref, ev_ty, prov)
    let escaped_bid = ID.BinderId(owner, 99)
    let escaped = C.CoreGlobal(escaped_bid, "escape", T.mono_scheme(ev_ty), adapter, false, prov)
    let tuple_ty = T.TyTuple(Cons(ev_ty, Cons(int_t, Nil)))
    let tuple = C.CExprTuple(Cons(adapter, Cons(result, Nil)), tuple_ty, prov)
    let packed = C.CoreGlobal(escaped_bid, "pack", T.mono_scheme(tuple_ty), tuple, false, prov)
    let returned_ty = T.ty_fun_pure((int_t, ev_ty))
    let returned = C.CExprVal(C.CValLambda(local_bid, "n", int_t, adapter, returned_ty, prov))
    let returning = C.CoreGlobal(escaped_bid, "returning", T.mono_scheme(returned_ty), returned, false, prov)
    let fake_ty = T.ty_fun_pure((T.TyVar(tv), int_t))
    let fake_body = C.CExprVal(C.CValLambda(local_bid, "ignored", T.TyVar(tv), result, fake_ty, prov))
    let fake_global = C.CoreGlobal(escaped_bid, "fake", T.Scheme(Cons(tv_record, Nil), Nil, fake_ty), fake_body, false, prov)
    let fake_ref = C.CExprVal(C.CValVar(escaped_bid, consumer_ty, prov))
    let fake_call = C.CExprApp(fake_ref, adapter, int_t, prov)
    let forged = C.CoreGlobal(ID.BinderId(owner, 98), "forged", T.mono_scheme(int_t), fake_call, false, prov)
    let rejects_escaped = rejects_evidence_position((globals, escaped))
    let rejects_packed = rejects_evidence_position((globals, packed))
    let rejects_returned = rejects_evidence_position((globals, returning))
    let rejects_forged = rejects_evidence_position((Cons(fake_global, globals), forged))
    all_true(Cons(valid, Cons(rejects_producer, Cons(rejects_kind, Cons(rejects_head,
        Cons(rejects_escaped, Cons(rejects_packed, Cons(rejects_returned, Cons(rejects_forged, Nil)))))))))
}

rejects_evidence_position : (List<C.CoreGlobal>, C.CoreGlobal) -> Bool
rejects_evidence_position (globals, g) = {
    let program = C.CoreProgram(C.DialectPure, Nil, Cons(g, globals), false, Nil, Nil, C.empty_index_metadata ())
    has_err_code((V.validate_program((program, true)), "core.evidence-position"))
}

evidence_application : (List<C.CoreGlobal>, C.CoreExpr, ID.ImplMethodId, C.CoreExpr, T.Ty, C.CoreProvenance) -> V.ValidationOutcome
evidence_application (globals, target, impl_method, producer, ty, prov) = {
    let adapter = C.CExprEvidence(impl_method, producer, ty, prov)
    let call = C.CExprApp(target, adapter, T.ty_int (), prov)
    let main = C.CoreGlobal(ID.BinderId(ID.ModuleId(2), 99), "main", T.mono_scheme(T.ty_int ()), call, false, prov)
    V.validate_program((C.CoreProgram(C.DialectPure, Nil, Cons(main, globals), false, Nil, Nil, C.empty_index_metadata ()), true))
}

main : Unit -> Bool
main () = {
    let mid = ID.ModuleId(1)
    let bid_main = ID.BinderId(mid, 1)
    let bid_x = ID.BinderId(mid, 2)
    let bid_unbound = ID.BinderId(mid, 99)
    let sp = ByteSpan(0, 4)
    let prov = C.CoreProvenance(sp, C.OriginExpr)
    let int_t = T.ty_int ()
    let bool_t = T.ty_bool ()

    // 1. Valid pure program with trivial `let x = 42 in x`
    let lit42 = C.CExprVal(C.CValInt("42", int_t, prov))
    let let_id = C.CExprLet(C.CPatVar(bid_x, "x", int_t, prov), lit42, C.CExprVal(C.CValVar(bid_x, int_t, prov)), int_t, prov)
    let g_ok = C.CoreGlobal(bid_main, "main", T.mono_scheme(int_t), let_id, false, prov)
    let prog_ok = C.CoreProgram(C.DialectPure, Nil, Cons(g_ok, Nil), false, Nil, Nil, C.empty_index_metadata ())
    let ok_valid = is_valid(V.validate_program((prog_ok, true)))

    // 2. Identity traversal & local simplification preserve validation
    let prog_id = TR.map_core_identity(prog_ok)
    let prog_simp = TR.simplify_core_identities(prog_ok)
    let ok_transforms = both((is_valid(V.validate_program((prog_id, true))), is_valid(V.validate_program((prog_simp, true)))))

    // 3. Unbound binder rejected
    let bad_scope_g = C.CoreGlobal(bid_main, "main", T.mono_scheme(int_t), C.CExprVal(C.CValVar(bid_unbound, int_t, prov)), false, prov)
    let ok_unbound = has_err_code((V.validate_program((C.CoreProgram(C.DialectPure, Nil, Cons(bad_scope_g, Nil), false, Nil, Nil, C.empty_index_metadata ()), true)), "core.unbound-binder"))

    // 4. Node type mismatch rejected
    let bad_ty_g = C.CoreGlobal(bid_main, "main", T.mono_scheme(int_t), C.CExprVal(C.CValInt("1", bool_t, prov)), false, prov)
    let ok_ty = has_err_code((V.validate_program((C.CoreProgram(C.DialectPure, Nil, Cons(bad_ty_g, Nil), false, Nil, Nil, C.empty_index_metadata ()), true)), "core.type-mismatch"))

    // 5. Application of non-function rejected
    let bad_app = C.CExprApp(lit42, lit42, int_t, prov)
    let bad_app_g = C.CoreGlobal(bid_main, "main", T.mono_scheme(int_t), bad_app, false, prov)
    let ok_app = has_err_code((V.validate_program((C.CoreProgram(C.DialectPure, Nil, Cons(bad_app_g, Nil), false, Nil, Nil, C.empty_index_metadata ()), true)), "core.application-type"))

    // 6. Effect op inside DialectPure rejected, accepted inside DialectEffectful
    let eff_op = C.CExprOp(C.OpEffectRequest(ID.EffectId(mid, 1), Nil, ID.OperationId(ID.EffectId(mid, 1), 0), None), int_t, prov)
    let eff_g = C.CoreGlobal(bid_main, "main", T.mono_scheme(int_t), eff_op, false, prov)
    let ok_dialect_rej = has_err_code((V.validate_program((C.CoreProgram(C.DialectPure, Nil, Cons(eff_g, Nil), false, Nil, Nil, C.empty_index_metadata ()), true)), "core.dialect-violation"))
    let ok_dialect_ok = is_valid(V.validate_program((C.CoreProgram(C.DialectEffectful, Nil, Cons(eff_g, Nil), false, Nil, Nil, C.empty_index_metadata ()), true)))

    // 7. Invalid provenance span (end < start) rejected
    let bad_prov = C.CoreProvenance(ByteSpan(10, 2), C.OriginExpr)
    let bad_prov_g = C.CoreGlobal(bid_main, "main", T.mono_scheme(int_t), C.CExprVal(C.CValInt("1", int_t, bad_prov)), false, prov)
    let ok_prov = has_err_code((V.validate_program((C.CoreProgram(C.DialectPure, Nil, Cons(bad_prov_g, Nil), false, Nil, Nil, C.empty_index_metadata ()), true)), "core.invalid-provenance"))

    // 8. Explicit assumption rejected under deny_assumed = true, accepted when false
    let assume_g = C.CoreGlobal(bid_main, "main", T.mono_scheme(T.ty_unit ()), C.CExprAssume(T.ty_unit (), prov), true, prov)
    let prog_assume = C.CoreProgram(C.DialectPure, Nil, Cons(assume_g, Nil), true, Nil, Nil, C.empty_index_metadata ())
    let ok_assume_deny = has_err_code((V.validate_program((prog_assume, true)), "core.assumed-denied"))
    let ok_assume_allow = is_valid(V.validate_program((prog_assume, false)))

    // 9. Polymorphic scheme instantiation: rejects TyError, unzonked TyMeta, and ill-typed instantiation
    let tv = ID.TypeVariableId(mid, 1)
    let tv_rec = ID.TypeVarRecord(tv, "A", ID.RKindType, ByteSpan(0, 1))
    let poly_bid = ID.BinderId(mid, 20)
    let px_bid = ID.BinderId(mid, 21)
    let poly_sch = T.Scheme(Cons(tv_rec, Nil), Nil, T.ty_fun_pure((T.TyVar(tv), T.TyVar(tv))))
    let poly_body = C.CExprVal(C.CValLambda(px_bid, "x", T.TyVar(tv), C.CExprVal(C.CValVar(px_bid, T.TyVar(tv), prov)), T.ty_fun_pure((T.TyVar(tv), T.TyVar(tv))), prov))
    let g_poly = C.CoreGlobal(poly_bid, "id", poly_sch, poly_body, false, prov)
    let bad_poly_err = C.CoreGlobal(ID.BinderId(mid, 22), "m1", T.mono_scheme(T.TyError), C.CExprVal(C.CValVar(poly_bid, T.TyError, prov)), false, prov)
    let bad_poly_meta = C.CoreGlobal(ID.BinderId(mid, 23), "m2", T.mono_scheme(T.TyMeta(5)), C.CExprVal(C.CValVar(poly_bid, T.TyMeta(5), prov)), false, prov)
    let bad_poly_inst_ty = T.ty_fun_pure((T.ty_bool (), int_t))
    let bad_poly_inst = C.CoreGlobal(ID.BinderId(mid, 24), "m3", T.mono_scheme(bad_poly_inst_ty), C.CExprVal(C.CValVar(poly_bid, bad_poly_inst_ty, prov)), false, prov)
    let ok_poly_err = has_err_code((V.validate_program((C.CoreProgram(C.DialectPure, Nil, Cons(g_poly, Cons(bad_poly_err, Nil)), false, Nil, Nil, C.empty_index_metadata ()), true)), "core.type-mismatch"))
    let ok_poly_meta = has_err_code((V.validate_program((C.CoreProgram(C.DialectPure, Nil, Cons(g_poly, Cons(bad_poly_meta, Nil)), false, Nil, Nil, C.empty_index_metadata ()), true)), "core.type-mismatch"))
    let ok_poly_inst = has_err_code((V.validate_program((C.CoreProgram(C.DialectPure, Nil, Cons(g_poly, Cons(bad_poly_inst, Nil)), false, Nil, Nil, C.empty_index_metadata ()), true)), "core.type-mismatch"))

    let ok_evidence = test_evidence_admission ()
    all_true(Cons(ok_evidence, Cons(ok_valid, Cons(ok_transforms, Cons(ok_unbound, Cons(ok_ty, Cons(ok_app, Cons(ok_dialect_rej, Cons(ok_dialect_ok, Cons(ok_prov, Cons(ok_assume_deny, Cons(ok_assume_allow, Cons(ok_poly_err, Cons(ok_poly_meta, Cons(ok_poly_inst, Nil)))))))))))))))
}
