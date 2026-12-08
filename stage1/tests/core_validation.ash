//! Pure tests for independent Core validation, malformed-Core rejection, and validated transforms (AD-0007).
import @builtin.string as S
import @std.core.option (None, Some)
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
    let prog_ok = C.CoreProgram(C.DialectPure, Nil, Cons(g_ok, Nil), false)
    let ok_valid = is_valid(V.validate_program((prog_ok, true)))

    // 2. Identity traversal & local simplification preserve validation
    let prog_id = TR.map_core_identity(prog_ok)
    let prog_simp = TR.simplify_core_identities(prog_ok)
    let ok_transforms = both((is_valid(V.validate_program((prog_id, true))), is_valid(V.validate_program((prog_simp, true)))))

    // 3. Unbound binder rejected
    let bad_scope_g = C.CoreGlobal(bid_main, "main", T.mono_scheme(int_t), C.CExprVal(C.CValVar(bid_unbound, int_t, prov)), false, prov)
    let ok_unbound = has_err_code((V.validate_program((C.CoreProgram(C.DialectPure, Nil, Cons(bad_scope_g, Nil), false), true)), "core.unbound-binder"))

    // 4. Node type mismatch rejected
    let bad_ty_g = C.CoreGlobal(bid_main, "main", T.mono_scheme(int_t), C.CExprVal(C.CValInt("1", bool_t, prov)), false, prov)
    let ok_ty = has_err_code((V.validate_program((C.CoreProgram(C.DialectPure, Nil, Cons(bad_ty_g, Nil), false), true)), "core.type-mismatch"))

    // 5. Application of non-function rejected
    let bad_app = C.CExprApp(lit42, lit42, int_t, prov)
    let bad_app_g = C.CoreGlobal(bid_main, "main", T.mono_scheme(int_t), bad_app, false, prov)
    let ok_app = has_err_code((V.validate_program((C.CoreProgram(C.DialectPure, Nil, Cons(bad_app_g, Nil), false), true)), "core.application-type"))

    // 6. Effect op inside DialectPure rejected, accepted inside DialectEffectful
    let eff_op = C.CExprOp(C.OpEffectRequest(ID.EffectId(mid, 1), Nil, ID.OperationId(ID.EffectId(mid, 1), 0), None), int_t, prov)
    let eff_g = C.CoreGlobal(bid_main, "main", T.mono_scheme(int_t), eff_op, false, prov)
    let ok_dialect_rej = has_err_code((V.validate_program((C.CoreProgram(C.DialectPure, Nil, Cons(eff_g, Nil), false), true)), "core.dialect-violation"))
    let ok_dialect_ok = is_valid(V.validate_program((C.CoreProgram(C.DialectEffectful, Nil, Cons(eff_g, Nil), false), true)))

    // 7. Invalid provenance span (end < start) rejected
    let bad_prov = C.CoreProvenance(ByteSpan(10, 2), C.OriginExpr)
    let bad_prov_g = C.CoreGlobal(bid_main, "main", T.mono_scheme(int_t), C.CExprVal(C.CValInt("1", int_t, bad_prov)), false, prov)
    let ok_prov = has_err_code((V.validate_program((C.CoreProgram(C.DialectPure, Nil, Cons(bad_prov_g, Nil), false), true)), "core.invalid-provenance"))

    // 8. Explicit assumption rejected under deny_assumed = true, accepted when false
    let assume_g = C.CoreGlobal(bid_main, "main", T.mono_scheme(T.ty_unit ()), C.CExprAssume(T.ty_unit (), prov), true, prov)
    let prog_assume = C.CoreProgram(C.DialectPure, Nil, Cons(assume_g, Nil), true)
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
    let ok_poly_err = has_err_code((V.validate_program((C.CoreProgram(C.DialectPure, Nil, Cons(g_poly, Cons(bad_poly_err, Nil)), false), true)), "core.type-mismatch"))
    let ok_poly_meta = has_err_code((V.validate_program((C.CoreProgram(C.DialectPure, Nil, Cons(g_poly, Cons(bad_poly_meta, Nil)), false), true)), "core.type-mismatch"))
    let ok_poly_inst = has_err_code((V.validate_program((C.CoreProgram(C.DialectPure, Nil, Cons(g_poly, Cons(bad_poly_inst, Nil)), false), true)), "core.type-mismatch"))

    all_true(Cons(ok_valid, Cons(ok_transforms, Cons(ok_unbound, Cons(ok_ty, Cons(ok_app, Cons(ok_dialect_rej, Cons(ok_dialect_ok, Cons(ok_prov, Cons(ok_assume_deny, Cons(ok_assume_allow, Cons(ok_poly_err, Cons(ok_poly_meta, Cons(ok_poly_inst, Nil))))))))))))))
}
