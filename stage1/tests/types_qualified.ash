//! Pure unit tests for qualification algebra, safe value restriction, and Core usage/authority analysis (TASK-0118).
import @builtin.integer as I
import @builtin.string as S
import @std.core.option (Option, None, Some)
import @std.data.list (List, Nil, Cons)
import @stage1.source (ByteSpan)
import @stage1.resolve.ids as ID
import @stage1.types.qual as Q
import @stage1.types.ty as T
import @stage1.types.unify as U
import @stage1.core.core as C
import @stage1.core.qualified as CQ

both : (Bool, Bool) -> Bool
both (true, true) = true
both _ = false

sp : Unit -> ByteSpan
sp () = ByteSpan(0, 0)

prov : Unit -> C.CoreProvenance
prov () = C.CoreProvenance(sp (), C.OriginSynthetic)

test_usage_lattice : Unit -> Bool
test_usage_lattice () = {
    let u1 = Q.usage_equal((Q.usage_intersect((Q.UUnrestricted, Q.UAffine)), Q.UAffine))
    let u2 = Q.usage_equal((Q.usage_intersect((Q.UAffine, Q.ULinear)), Q.ULinear))
    let u3 = Q.usage_le((Q.UUnrestricted, Q.UAffine))
    let u4 = Q.usage_le((Q.UAffine, Q.ULinear))
    let u5 = match Q.usage_le((Q.ULinear, Q.UAffine)) {
        false => true
        true => false
    }
    let u6 = Q.usage_allows_drop(Q.UAffine)
    let u7 = match Q.usage_allows_drop(Q.ULinear) {
        false => true
        true => false
    }
    let u8 = match Q.usage_allows_copy(Q.UAffine) {
        false => true
        true => false
    }
    both((both((both((u1, u2)), both((u3, u4)))), both((both((u5, u6)), both((u7, u8))))))
}

test_support_and_restriction : Unit -> Bool
test_support_and_restriction () = {
    let s1 = Q.SupScope(Q.ScopeNominal(ID.NominalId(ID.ModuleId(1), 1, false)))
    let s2 = Q.SupScope(Q.ScopeNominal(ID.NominalId(ID.ModuleId(1), 2, false)))
    let eq_set = Q.support_set_equal((Cons(s1, Cons(s2, Nil)), Cons(s2, Cons(s1, Nil))))
    let a = T.mk_qualified((T.ty_int (), Q.UUnrestricted, Cons(s1, Nil)))
    let e = T.mk_qualified((T.ty_int (), Q.UAffine, Cons(s1, Cons(s2, Nil))))
    let ok_res = match U.safe_value_restriction((U.empty_subst (), a, e)) {
        Some(_) => true
        None => false
    }
    let bad_res = match U.safe_value_restriction((U.empty_subst (), e, a)) {
        None => true
        Some(_) => false
    }
    both((eq_set, both((ok_res, bad_res))))
}

test_core_demand_and_phase : Unit -> Bool
test_core_demand_and_phase () = {
    let b1 = ID.BinderId(ID.ModuleId(1), 1)
    let lin_int = T.mk_qualified((T.ty_int (), Q.ULinear, Nil))
    let p_lin = C.CPatVar(b1, "x", lin_int, prov ())
    let dropped_body = C.CExprVal(C.CValUnit(T.ty_unit (), prov ()))
    let drop_expr = C.CExprLet(p_lin, C.CExprVal(C.CValInt("1", lin_int, prov ())), dropped_body, T.ty_unit (), prov ())
    let (_, _, drop_errs) = CQ.check_expr_usage((Nil, Nil, drop_expr, CQ.empty_phase_ctx ()))
    let drop_rejected = match drop_errs {
        Cons(CQ.QualError(code, _, _), _) => S.equal((code, "type.value-usage"))
        _ => false
    }
    let use_body = C.CExprVal(C.CValVar(b1, lin_int, prov ()))
    let use_expr = C.CExprLet(p_lin, C.CExprVal(C.CValInt("1", lin_int, prov ())), use_body, lin_int, prov ())
    let (_, _, use_errs) = CQ.check_expr_usage((Nil, Nil, use_expr, CQ.empty_phase_ctx ()))
    let use_ok = match use_errs {
        Nil => true
        _ => false
    }
    let s = Q.ScopeNominal(ID.NominalId(ID.ModuleId(1), 9, false))
    let ctx0 = CQ.PhaseContext(Cons((s, Q.PhaseUnissued), Nil), Nil, Nil, Nil, Nil)
    let open_ok = match CQ.apply_authority_step((Q.AuthorityStep(s, Q.PhaseUnissued, Q.PhaseLive), ctx0)) {
        Some(ctx1) => {
            let live_exit_bad = match CQ.scope_exit_valid((ID.NominalId(ID.ModuleId(1), 9, false), ctx1)) {
                false => true
                true => false
            }
            let close_ok = match CQ.apply_authority_step((Q.AuthorityStep(s, Q.PhaseLive, Q.PhaseClosed), ctx1)) {
                Some(ctx2) => {
                    let closed_exit_ok = CQ.scope_exit_valid((ID.NominalId(ID.ModuleId(1), 9, false), ctx2))
                    let reopen_bad = match CQ.apply_authority_step((Q.AuthorityStep(s, Q.PhaseClosed, Q.PhaseLive), ctx2)) {
                        None => true
                        Some(_) => false
                    }
                    both((closed_exit_ok, reopen_bad))
                }
                None => false
            }
            both((live_exit_bad, close_ok))
        }
        None => false
    }
    both((both((drop_rejected, use_ok)), open_ok))
}

main : Unit -> Bool
main () = both((test_usage_lattice (), both((test_support_and_restriction (), test_core_demand_and_phase ()))))
