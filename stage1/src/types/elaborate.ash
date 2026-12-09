//! Bidirectional typechecker and typed Core elaborator over ResolvedModule (AD-0006, AD-0007).
import @std.core.option (Option, None, Some)
import @std.data.list (List, Nil, Cons, append, reverse)
import @stage1.source (ByteSpan)
import @stage1.surface.ast as A
import @stage1.resolve.ids as ID
import @stage1.resolve.resolved as R
import @stage1.types.ty as T
import @stage1.types.unify as U
import @stage1.types.env as E
import @stage1.types.pattern as P
import @stage1.core.core as C

// --- Scope escape check for `scope<S>` ---

ty_mentions_scope : (ID.NominalId, T.Ty) -> Bool
ty_mentions_scope (sid, ty) = match ty {
    T.TyNominal(nid, args) => match ID.nominal_id_equal((sid, nid)) {
        true => true
        false => ty_list_mentions_scope((sid, args))
    }
    T.TyTuple(elems) => ty_list_mentions_scope((sid, elems))
    T.TyFun(dom, cod, _) => match ty_mentions_scope((sid, dom)) {
        true => true
        false => ty_mentions_scope((sid, cod))
    }
    T.TySupport(bounds, inner) => match bounds_mention_scope((sid, bounds)) {
        true => true
        false => ty_mentions_scope((sid, inner))
    }
    _ => false
}

ty_list_mentions_scope : (ID.NominalId, List<T.Ty>) -> Bool
ty_list_mentions_scope (sid, xs) = match xs {
    Nil => false
    Cons(x, rest) => match ty_mentions_scope((sid, x)) {
        true => true
        false => ty_list_mentions_scope((sid, rest))
    }
}

bounds_mention_scope : (ID.NominalId, List<T.SupportBoundTy>) -> Bool
bounds_mention_scope (sid, bs) = match bs {
    Nil => false
    Cons(b, rest) => match b {
        T.SupportScopeTy(nid) => match ID.nominal_id_equal((sid, nid)) {
            true => true
            false => bounds_mention_scope((sid, rest))
        }
        T.SupportProjTy(_) => bounds_mention_scope((sid, rest))
    }
}

// --- Bidirectional expression elaboration ---

/// Synthesizes a type and typed Core expression for `expr`.
pub synth_expr : (E.TypeEnv, E.CheckState, R.ResolvedExpr) -> (C.CoreExpr, E.CheckState)
synth_expr (env, st, expr) = match expr {
    R.RExprInt(lex, sp) => (C.CExprVal(C.CValInt(lex, T.ty_int (), C.CoreProvenance(sp, C.OriginExpr))), st)
    R.RExprFloat(lex, sp) => {
        let (m, st2) = E.fresh_meta(st)
        (C.CExprVal(C.CValFloat(lex, m, C.CoreProvenance(sp, C.OriginExpr))), st2)
    }
    R.RExprString(lex, sp) => (C.CExprVal(C.CValString(lex, T.ty_string (), C.CoreProvenance(sp, C.OriginExpr))), st)
    R.RExprBool(b, sp) => (C.CExprVal(C.CValBool(b, T.ty_bool (), C.CoreProvenance(sp, C.OriginExpr))), st)
    R.RExprUnit(sp) => (C.CExprVal(C.CValUnit(T.ty_unit (), C.CoreProvenance(sp, C.OriginExpr))), st)
    R.RExprRef(tref) => synth_term_ref((env, st, tref))
    R.RExprHole(name, sp) => {
        let (m, st2) = E.fresh_meta(st)
        (C.CExprHole(name, m, C.CoreProvenance(sp, C.OriginExpr)), st2)
    }
    R.RExprTuple(elems, sp) => synth_tuple((env, st, elems, sp))
    R.RExprApp(callee, arg, sp) => synth_app((env, st, callee, arg, sp))
    R.RExprInfix(op, lhs, rhs, sp) => synth_infix((env, st, op, lhs, rhs, sp))
    R.RExprLambda(pats, ret_opt, body, sp) => synth_lambda((env, st, pats, ret_opt, body, sp))
    R.RExprBlock(items, final_e, sp) => synth_block((env, st, items, final_e, sp, None))
    R.RExprMatch(scrut, arms, sp) => synth_match((env, st, scrut, arms, sp, None))
    R.RExprScope(sid, _, body, sp) => synth_scope((env, st, sid, body, sp, None))
    R.RExprEffectRequest(eff_inst, op_id, arg_opt, sp) => synth_eff_request((env, st, eff_inst, op_id, arg_opt, sp))
}

/// Checks `expr` against `expected_ty`, propagating expected types where required (AD-0006).
pub check_expr : (E.TypeEnv, E.CheckState, R.ResolvedExpr, T.Ty) -> (C.CoreExpr, E.CheckState)
check_expr (env, st, expr, expected_ty) = {
    let exp = U.apply_subst_ty((E.state_subst(st), expected_ty))
    match expr {
        R.RExprFloat(lex, sp) => (C.CExprVal(C.CValFloat(lex, exp, C.CoreProvenance(sp, C.OriginExpr))), st)
        R.RExprHole(name, sp) => (C.CExprHole(name, exp, C.CoreProvenance(sp, C.OriginExpr)), st)
        R.RExprLambda(pats, ret_opt, body, sp) => check_lambda((env, st, pats, ret_opt, body, exp, sp))
        R.RExprBlock(items, final_e, sp) => synth_block((env, st, items, final_e, sp, Some(exp)))
        R.RExprMatch(scrut, arms, sp) => synth_match((env, st, scrut, arms, sp, Some(exp)))
        R.RExprScope(sid, _, body, sp) => synth_scope((env, st, sid, body, sp, Some(exp)))
        _ => {
            let (ce, st1) = synth_expr((env, st, expr))
            let found = C.core_expr_ty(ce)
            let sp = C.prov_span(C.core_expr_prov(ce))
            let st2 = E.unify_or_diag((st1, exp, found, sp, "Expression type disagrees with expected type"))
            (ce, st2)
        }
    }
}

stamp_constraints : (List<T.ConstraintTy>, ByteSpan) -> List<T.ConstraintTy>
stamp_constraints (cs, sp) = match cs {
    Nil => Nil
    Cons(c, rest) => {
        let T.ConstraintTy(iid, args, _) = c
        Cons(T.ConstraintTy(iid, args, sp), stamp_constraints((rest, sp)))
    }
}

synth_term_ref : (E.TypeEnv, E.CheckState, R.ResolvedTermRef) -> (C.CoreExpr, E.CheckState)
synth_term_ref (env, st, tref) = match tref {
    R.RefBinder(bid, _, sp) => match E.lookup_binder((env, bid)) {
        None => {
            let st2 = E.add_diag((st, T.diag_simple(("type.unbound-binder", sp, "Binder has no type scheme in typing environment"))))
            (C.CExprVal(C.CValVar(bid, T.TyError, C.CoreProvenance(sp, C.OriginExpr))), st2)
        }
        Some(sch) => {
            let (ty, cs, nm2) = U.instantiate_scheme((sch, E.state_next_meta(st)))
            let st1 = E.set_next_meta((st, nm2))
            let st2 = E.add_wanted_list((st1, stamp_constraints((cs, sp))))
            (C.CExprVal(C.CValVar(bid, ty, C.CoreProvenance(sp, C.OriginExpr))), st2)
        }
    }
    R.RefConstructor(cid, _, sp) => match E.lookup_ctor((env, cid)) {
        None => {
            let st2 = E.add_diag((st, T.diag_simple(("type.unknown-constructor", sp, "Constructor signature not found"))))
            (C.CExprVal(C.CValConstructor(cid, T.TyError, C.CoreProvenance(sp, C.OriginExpr))), st2)
        }
        Some(ci) => {
            let E.CtorInfo(_, _, tvs, payload_opt, res_ty) = ci
            let full_ty = match payload_opt {
                None => res_ty
                Some(pty) => T.ty_fun_pure((pty, res_ty))
            }
            let (ty, _, nm2) = U.instantiate_scheme((T.Scheme(tvs, Nil, full_ty), E.state_next_meta(st)))
            let st1 = E.set_next_meta((st, nm2))
            (C.CExprVal(C.CValConstructor(cid, ty, C.CoreProvenance(sp, C.OriginExpr))), st1)
        }
    }
    R.RefMethod(mid, _, sp) => match E.lookup_method((env, mid)) {
        None => {
            let st2 = E.add_diag((st, T.diag_simple(("type.unknown-method", sp, "Interface method signature not found"))))
            (C.CExprHole("missing_method", T.TyError, C.CoreProvenance(sp, C.OriginExpr)), st2)
        }
        Some(mi) => {
            let E.MethodInfo(_, iid, iface_tvs, meth_tvs, mty) = mi
            let all_tvs = append((iface_tvs, meth_tvs))
            let iface_args = tvs_to_ty_vars(iface_tvs)
            let req = T.ConstraintTy(iid, iface_args, sp)
            let (ty, cs, nm2) = U.instantiate_scheme((T.Scheme(all_tvs, Cons(req, Nil), mty), E.state_next_meta(st)))
            let st1 = E.set_next_meta((st, nm2))
            let st2 = E.add_wanted_list((st1, cs))
            (C.CExprMethodCall(mid, ID.ImplId(ID.ModuleId(0), 0), Nil, ty, C.CoreProvenance(sp, C.OriginExpr)), st2)
        }
    }
}

tvs_to_ty_vars : List<ID.TypeVarRecord> -> List<T.Ty>
tvs_to_ty_vars xs = match xs {
    Nil => Nil
    Cons(r, rest) => {
        let ID.TypeVarRecord(tv, _, _, _) = r
        Cons(T.TyVar(tv), tvs_to_ty_vars(rest))
    }
}

synth_tuple_elems : (E.TypeEnv, E.CheckState, List<R.ResolvedExpr>, List<C.CoreExpr>, List<T.Ty>) -> (List<C.CoreExpr>, List<T.Ty>, E.CheckState)
synth_tuple_elems (env, st, xs, acc_e, acc_t) = match xs {
    Nil => (reverse(acc_e), reverse(acc_t), st)
    Cons(x, rest) => {
        let (ce, st1) = synth_expr((env, st, x))
        synth_tuple_elems((env, st1, rest, Cons(ce, acc_e), Cons(C.core_expr_ty(ce), acc_t)))
    }
}

synth_tuple : (E.TypeEnv, E.CheckState, List<R.ResolvedExpr>, ByteSpan) -> (C.CoreExpr, E.CheckState)
synth_tuple (env, st, elems, sp) = {
    let (ces, tys, st1) = synth_tuple_elems((env, st, elems, Nil, Nil))
    (C.CExprTuple(ces, T.TyTuple(tys), C.CoreProvenance(sp, C.OriginExpr)), st1)
}

is_pure_row : T.EffectRowTy -> Bool
is_pure_row (T.EffectRowTy(Nil, None)) = true
is_pure_row _ = false

synth_app : (E.TypeEnv, E.CheckState, R.ResolvedExpr, R.ResolvedExpr, ByteSpan) -> (C.CoreExpr, E.CheckState)
synth_app (env, st, callee, arg, sp) = {
    let (c_callee, st1) = synth_expr((env, st, callee))
    let callee_ty = U.apply_subst_ty((E.state_subst(st1), C.core_expr_ty(c_callee)))
    match U.expose_function((E.state_subst(st1), callee_ty)) {
        Some((dom, cod, eff)) => {
            let (c_arg, st2) = check_expr((env, st1, arg, dom))
            let eff_z = U.apply_subst_row((E.state_subst(st2), eff))
            let st3 = match is_pure_row(eff_z) {
                true => st2
                false => E.unify_rows_or_diag((st2, E.env_row(env), eff_z, sp, "Call effect row is not permitted in ambient effect row"))
            }
            let res_ty = U.apply_subst_ty((E.state_subst(st3), cod))
            (C.CExprApp(c_callee, c_arg, res_ty, C.CoreProvenance(sp, C.OriginExpr)), st3)
        }
        None => match callee_ty {
            T.TyMeta(_) => {
                let (dom, st2) = E.fresh_meta(st1)
                let (cod, st3) = E.fresh_meta(st2)
                let (c_arg, st4) = check_expr((env, st3, arg, dom))
                let fun_ty = T.TyFun(dom, cod, E.env_row(env))
                let st5 = E.unify_or_diag((st4, callee_ty, fun_ty, sp, "Expected a function in application"))
                let res_ty = U.apply_subst_ty((E.state_subst(st5), cod))
                (C.CExprApp(c_callee, c_arg, res_ty, C.CoreProvenance(sp, C.OriginExpr)), st5)
            }
            T.TyError => {
                let (c_arg, st2) = synth_expr((env, st1, arg))
                (C.CExprApp(c_callee, c_arg, T.TyError, C.CoreProvenance(sp, C.OriginExpr)), st2)
            }
            _ => {
                let (c_arg, st2) = synth_expr((env, st1, arg))
                let st3 = E.add_diag((st2, T.mk_diag(("type.not-applicable", sp, Nil, None, Some(callee_ty), "Callee expression does not have a function type"))))
                (C.CExprApp(c_callee, c_arg, T.TyError, C.CoreProvenance(sp, C.OriginExpr)), st3)
            }
        }
    }
}

synth_infix : (E.TypeEnv, E.CheckState, A.InfixOp, R.ResolvedExpr, R.ResolvedExpr, ByteSpan) -> (C.CoreExpr, E.CheckState)
synth_infix (env, st, op, lhs, rhs, sp) = match op {
    A.OpPipeForward => synth_app((env, st, rhs, lhs, sp))
    A.OpEq => {
        let (cl, st1) = synth_expr((env, st, lhs))
        let (cr, st2) = check_expr((env, st1, rhs, C.core_expr_ty(cl)))
        (C.CExprInfix(op, cl, cr, T.ty_bool (), C.CoreProvenance(sp, C.OriginExpr)), st2)
    }
    _ => {
        let (cl, st1) = check_expr((env, st, lhs, T.ty_int ()))
        let (cr, st2) = check_expr((env, st1, rhs, T.ty_int ()))
        (C.CExprInfix(op, cl, cr, T.ty_int (), C.CoreProvenance(sp, C.OriginExpr)), st2)
    }
}

// --- Lambda synthesis & expected-type checking ---

synth_lambda : (E.TypeEnv, E.CheckState, List<R.ResolvedPattern>, Option<R.ResolvedType>, R.ResolvedExpr, ByteSpan) -> (C.CoreExpr, E.CheckState)
synth_lambda (env, st, pats, ret_opt, body, sp) = match pats {
    Nil => match ret_opt {
        None => synth_expr((env, st, body))
        Some(rty) => check_expr((env, st, body, U.resolved_to_ty(rty)))
    }
    Cons(p, rest) => {
        let (dom, st1) = E.fresh_meta(st)
        let (cp, binds, st2) = P.check_pattern((env, st1, p, dom, C.OriginInlineOperational))
        let env2 = E.env_bind_many((env, binds))
        let (inner, st3) = synth_lambda((env2, st2, rest, ret_opt, body, sp))
        wrap_pat_lambda((st3, cp, inner, sp, C.OriginInlineOperational))
    }
}

check_lambda : (E.TypeEnv, E.CheckState, List<R.ResolvedPattern>, Option<R.ResolvedType>, R.ResolvedExpr, T.Ty, ByteSpan) -> (C.CoreExpr, E.CheckState)
check_lambda (env, st, pats, ret_opt, body, expected_ty, sp) = match pats {
    Nil => check_expr((env, st, body, expected_ty))
    Cons(p, rest) => match U.expose_function((E.state_subst(st), expected_ty)) {
        Some((dom, cod, eff)) => {
            let (cp, binds, st1) = P.check_pattern((env, st, p, dom, C.OriginInlineOperational))
            let env2 = E.env_with_row((E.env_bind_many((env, binds)), eff))
            let (inner, st2) = check_lambda((env2, st1, rest, ret_opt, body, cod, sp))
            wrap_pat_lambda_eff((st2, cp, inner, eff, sp, C.OriginInlineOperational))
        }
        None => {
            let (ce, st1) = synth_lambda((env, st, pats, ret_opt, body, sp))
            let st2 = E.unify_or_diag((st1, expected_ty, C.core_expr_ty(ce), sp, "Lambda type disagrees with expected type"))
            (ce, st2)
        }
    }
}

wrap_pat_lambda : (E.CheckState, C.CorePattern, C.CoreExpr, ByteSpan, C.CoreOrigin) -> (C.CoreExpr, E.CheckState)
wrap_pat_lambda (st, cp, body, sp, origin) = wrap_pat_lambda_eff((st, cp, body, T.pure_row (), sp, origin))

wrap_pat_lambda_eff : (E.CheckState, C.CorePattern, C.CoreExpr, T.EffectRowTy, ByteSpan, C.CoreOrigin) -> (C.CoreExpr, E.CheckState)
wrap_pat_lambda_eff (st, cp, body, eff, sp, origin) = {
    let pty = U.apply_subst_ty((E.state_subst(st), C.core_pat_ty(cp)))
    let bty = U.apply_subst_ty((E.state_subst(st), C.core_expr_ty(body)))
    let lam_ty = T.TyFun(pty, bty, eff)
    let prov = C.CoreProvenance(sp, origin)
    match cp {
        C.CPatVar(bid, name, _, _) => (C.CExprVal(C.CValLambda(bid, name, pty, body, lam_ty, prov)), st)
        _ => {
            let (synth_bid, st1) = E.fresh_synth_binder(st)
            let scrut = C.CExprVal(C.CValVar(synth_bid, pty, prov))
            let let_body = C.CExprLet(cp, scrut, body, bty, prov)
            (C.CExprVal(C.CValLambda(synth_bid, "_arg", pty, let_body, lam_ty, prov)), st1)
        }
    }
}

// --- Blocks, let, let rec, local newtype, lexical evidence, assume ---

synth_block : (E.TypeEnv, E.CheckState, List<R.ResolvedBlockItem>, R.ResolvedExpr, ByteSpan, Option<T.Ty>) -> (C.CoreExpr, E.CheckState)
synth_block (env, st, items, final_e, sp, exp_opt) = match items {
    Nil => match exp_opt {
        None => synth_expr((env, st, final_e))
        Some(exp) => check_expr((env, st, final_e, exp))
    }
    Cons(item, rest) => synth_block_item((env, st, item, rest, final_e, sp, exp_opt))
}

synth_block_item : (E.TypeEnv, E.CheckState, R.ResolvedBlockItem, List<R.ResolvedBlockItem>, R.ResolvedExpr, ByteSpan, Option<T.Ty>) -> (C.CoreExpr, E.CheckState)
synth_block_item (env, st, item, rest, final_e, sp, exp_opt) = match item {
    R.RBlockLet(pat, ann_opt, rhs, item_sp) => {
        let (c_rhs, st1) = match ann_opt {
            None => synth_expr((env, st, rhs))
            Some(rty) => check_expr((env, st, rhs, U.resolved_to_ty(rty)))
        }
        let rhs_ty = U.apply_subst_ty((E.state_subst(st1), C.core_expr_ty(c_rhs)))
        let (c_pat, binds, st2) = P.check_pattern((env, st1, pat, rhs_ty, C.OriginLetBinding))
        let env2 = E.env_bind_many((env, binds))
        let (c_body, st3) = synth_block((env2, st2, rest, final_e, sp, exp_opt))
        (C.CExprLet(c_pat, c_rhs, c_body, C.core_expr_ty(c_body), C.CoreProvenance(item_sp, C.OriginLetBinding)), st3)
    }
    R.RBlockLetRec(recs, item_sp) => {
        let (env2, rec_tys, st1) = prebind_recs((env, st, recs, Nil))
        let (c_defs, st2) = check_rec_bodies((env2, st1, recs, rec_tys, Nil))
        let (c_body, st3) = synth_block((env2, st2, rest, final_e, sp, exp_opt))
        (C.CExprLetRec(c_defs, c_body, C.core_expr_ty(c_body), C.CoreProvenance(item_sp, C.OriginLetBinding)), st3)
    }
    R.RBlockNewtype(nid, cid, tvs, inner_rty, _) => {
        let inner_ty = U.resolved_to_ty(inner_rty)
        let res_ty = T.TyNominal(nid, tvs_to_ty_vars(tvs))
        let env1 = E.env_add_nominal((env, E.NominalInfo(nid, true, tvs, Cons(cid, Nil))))
        let env2 = E.env_add_ctor((env1, E.CtorInfo(cid, nid, tvs, Some(inner_ty), res_ty)))
        synth_block((env2, st, rest, final_e, sp, exp_opt))
    }
    R.RBlockLexicalEvidence(_, iface_app, _, _) => {
        let R.ResolvedInterfaceApp(iid, arg_rtys, _) = iface_app
        let args = U.resolved_list_to_ty(arg_rtys)
        let local_impl = E.ImplInfo(ID.ImplId(ID.ModuleId(0), 0), iid, Nil, args, Nil, 0, 0, 0, Nil)
        let env2 = E.env_add_impl((env, local_impl))
        synth_block((env2, st, rest, final_e, sp, exp_opt))
    }
    R.RBlockAssume(item_sp) => {
        let st1 = E.mark_assumed(st)
        let (c_body, st2) = synth_block((env, st1, rest, final_e, sp, exp_opt))
        let assume_node = C.CExprAssume(T.ty_unit (), C.CoreProvenance(item_sp, C.OriginExpr))
        let wild = C.CPatWildcard(T.ty_unit (), C.CoreProvenance(item_sp, C.OriginSynthetic))
        (C.CExprLet(wild, assume_node, c_body, C.core_expr_ty(c_body), C.CoreProvenance(item_sp, C.OriginExpr)), st2)
    }
}

prebind_recs : (E.TypeEnv, E.CheckState, List<R.ResolvedRecBinding>, List<T.Ty>) -> (E.TypeEnv, List<T.Ty>, E.CheckState)
prebind_recs (env, st, recs, acc_t) = match recs {
    Nil => (env, reverse(acc_t), st)
    Cons(rb, rest) => {
        let R.ResolvedRecBinding(bid, _, ann_opt, _, _) = rb
        let (ty, st1) = match ann_opt {
            None => E.fresh_meta(st)
            Some(rty) => (U.resolved_to_ty(rty), st)
        }
        let env2 = E.env_bind((env, bid, T.mono_scheme(ty)))
        prebind_recs((env2, st1, rest, Cons(ty, acc_t)))
    }
}

check_rec_bodies : (E.TypeEnv, E.CheckState, List<R.ResolvedRecBinding>, List<T.Ty>, List<C.CoreRecDef>) -> (List<C.CoreRecDef>, E.CheckState)
check_rec_bodies (env, st, recs, tys, acc) = match recs {
    Nil => (reverse(acc), st)
    Cons(rb, rrest) => match tys {
        Nil => (reverse(acc), st)
        Cons(ty, trest) => {
            let R.ResolvedRecBinding(bid, name, _, rhs, sp) = rb
            let (c_rhs, st1) = check_expr((env, st, rhs, ty))
            let final_ty = U.apply_subst_ty((E.state_subst(st1), ty))
            let def = C.CoreRecDef(bid, name, final_ty, c_rhs, C.CoreProvenance(sp, C.OriginLetBinding))
            check_rec_bodies((env, st1, rrest, trest, Cons(def, acc)))
        }
    }
}

// --- Match, Scope, and Effect requests ---

synth_match : (E.TypeEnv, E.CheckState, R.ResolvedExpr, List<R.ResolvedMatchArm>, ByteSpan, Option<T.Ty>) -> (C.CoreExpr, E.CheckState)
synth_match (env, st, scrut, arms, sp, exp_opt) = {
    let (c_scrut, st1) = synth_expr((env, st, scrut))
    let scrut_ty = U.apply_subst_ty((E.state_subst(st1), C.core_expr_ty(c_scrut)))
    let (res_ty, st2) = match exp_opt {
        None => E.fresh_meta(st1)
        Some(exp) => (exp, st1)
    }
    let (c_arms, c_pats, st3) = check_match_arms((env, st2, arms, scrut_ty, res_ty, Nil, Nil))
    let st4 = P.check_coverage((env, st3, c_pats, scrut_ty, sp))
    let final_ty = U.apply_subst_ty((E.state_subst(st4), res_ty))
    (C.CExprMatch(c_scrut, c_arms, final_ty, C.CoreProvenance(sp, C.OriginMatchArm)), st4)
}

check_match_arms : (E.TypeEnv, E.CheckState, List<R.ResolvedMatchArm>, T.Ty, T.Ty, List<C.CoreMatchArm>, List<C.CorePattern>) -> (List<C.CoreMatchArm>, List<C.CorePattern>, E.CheckState)
check_match_arms (env, st, arms, scrut_ty, res_ty, acc_a, acc_p) = match arms {
    Nil => (reverse(acc_a), reverse(acc_p), st)
    Cons(arm, rest) => {
        let R.ResolvedMatchArm(pat, body, arm_sp) = arm
        let (c_pat, binds, st1) = P.check_pattern((env, st, pat, scrut_ty, C.OriginMatchArm))
        let env2 = E.env_bind_many((env, binds))
        let (c_body, st2) = check_expr((env2, st1, body, res_ty))
        let c_arm = C.CoreMatchArm(c_pat, c_body, C.CoreProvenance(arm_sp, C.OriginMatchArm))
        check_match_arms((env, st2, rest, scrut_ty, res_ty, Cons(c_arm, acc_a), Cons(c_pat, acc_p)))
    }
}

synth_scope : (E.TypeEnv, E.CheckState, ID.NominalId, R.ResolvedExpr, ByteSpan, Option<T.Ty>) -> (C.CoreExpr, E.CheckState)
synth_scope (env, st, sid, body, sp, exp_opt) = {
    let env2 = E.env_push_scope((env, sid))
    let (c_body, st1) = match exp_opt {
        None => synth_expr((env2, st, body))
        Some(exp) => check_expr((env2, st, body, exp))
    }
    let res_ty = U.apply_subst_ty((E.state_subst(st1), C.core_expr_ty(c_body)))
    let st2 = match ty_mentions_scope((sid, res_ty)) {
        true => E.add_diag((st1, T.mk_diag(("type.scope-escape", sp, Nil, None, Some(res_ty), "Lexical scope identity cannot escape its `scope<S>` block"))))
        false => st1
    }
    (C.CExprScope(sid, c_body, res_ty, C.CoreProvenance(sp, C.OriginExpr)), st2)
}

synth_eff_request : (E.TypeEnv, E.CheckState, R.ResolvedEffectInstance, ID.OperationId, Option<R.ResolvedExpr>, ByteSpan) -> (C.CoreExpr, E.CheckState)
synth_eff_request (env, st, eff_inst, op_id, arg_opt, sp) = {
    let R.ResolvedEffectInstance(eid, arg_rtys, _) = eff_inst
    let eff_args = U.resolved_list_to_ty(arg_rtys)
    let st1 = E.mark_effectful(st)
    let (tail_row, st2) = E.fresh_row_meta(st1)
    let T.EffectRowTy(_, tail_opt) = tail_row
    let req_row = T.EffectRowTy(Cons(T.EffectInstanceTy(eid, eff_args), Nil), tail_opt)
    let st3 = E.unify_rows_or_diag((st2, E.env_row(env), req_row, sp, "Effect operation is not permitted in ambient effect row"))
    let (c_arg_opt, st4) = match arg_opt {
        None => (None, st3)
        Some(arg) => {
            let (ca, s) = synth_expr((env, st3, arg))
            (Some(ca), s)
        }
    }
    let (res_ty, st5) = E.fresh_meta(st4)
    let op = C.OpEffectRequest(eid, eff_args, op_id, c_arg_opt)
    (C.CExprOp(op, res_ty, C.CoreProvenance(sp, C.OriginExpr)), st5)
}

// --- Equational & inline operational convergence (AD-0006, AD-0007) ---

presentation_origin : A.GlobalPresentation -> C.CoreOrigin
presentation_origin A.EquationalPresentation = C.OriginEquationalClause
presentation_origin A.InlineOperationalPresentation = C.OriginInlineOperational

/// Elaborates equational or inline operational clauses against `decl_ty`, sharing pattern/coverage rules
/// while retaining presentation-specific `CoreOrigin`.
pub elaborate_equations : (E.TypeEnv, E.CheckState, A.GlobalPresentation, List<R.ResolvedEquation>, T.Ty, ByteSpan) -> (C.CoreExpr, E.CheckState)
elaborate_equations (env, st, pres, eqs, decl_ty, sp) = {
    let origin = presentation_origin(pres)
    match eqs {
        Nil => {
            let st1 = E.add_diag((st, T.diag_simple(("type.missing-equation", sp, "Global declaration has no defining equation"))))
            (C.CExprHole("missing_equation", decl_ty, C.CoreProvenance(sp, origin)), st1)
        }
        Cons(eq, rest) => match rest {
            Nil => elaborate_single_eq((env, st, eq, decl_ty, origin))
            Cons(_, _) => elaborate_multi_eq((env, st, eqs, decl_ty, sp, origin))
        }
    }
}

elaborate_single_eq : (E.TypeEnv, E.CheckState, R.ResolvedEquation, T.Ty, C.CoreOrigin) -> (C.CoreExpr, E.CheckState)
elaborate_single_eq (env, st, eq, decl_ty, origin) = {
    let R.ResolvedEquation(pats, body, eq_sp) = eq
    elaborate_clause_pats((env, st, pats, body, decl_ty, eq_sp, origin))
}

elaborate_clause_pats : (E.TypeEnv, E.CheckState, List<R.ResolvedPattern>, R.ResolvedExpr, T.Ty, ByteSpan, C.CoreOrigin) -> (C.CoreExpr, E.CheckState)
elaborate_clause_pats (env, st, pats, body, expected_ty, sp, origin) = match pats {
    Nil => check_expr((env, st, body, expected_ty))
    Cons(p, rest) => match U.expose_function((E.state_subst(st), expected_ty)) {
        Some((dom, cod, eff)) => {
            let (cp, binds, st1) = P.check_pattern((env, st, p, dom, origin))
            let env2 = E.env_with_row((E.env_bind_many((env, binds)), eff))
            let (inner, st2) = elaborate_clause_pats((env2, st1, rest, body, cod, sp, origin))
            wrap_pat_lambda_eff((st2, cp, inner, eff, sp, origin))
        }
        None => {
            let st1 = E.add_diag((st, T.mk_diag(("type.extra-pattern", sp, Nil, Some(expected_ty), None, "Equation has more parameter patterns than function arguments"))))
            (C.CExprHole("extra_pattern", T.TyError, C.CoreProvenance(sp, origin)), st1)
        }
    }
}

elaborate_multi_eq : (E.TypeEnv, E.CheckState, List<R.ResolvedEquation>, T.Ty, ByteSpan, C.CoreOrigin) -> (C.CoreExpr, E.CheckState)
elaborate_multi_eq (env, st, eqs, decl_ty, sp, origin) = match U.expose_function((E.state_subst(st), decl_ty)) {
    None => {
        let st1 = E.add_diag((st, T.mk_diag(("type.extra-pattern", sp, Nil, Some(decl_ty), None, "Multi-clause definition requires a function type"))))
        (C.CExprHole("multi_eq_non_fun", T.TyError, C.CoreProvenance(sp, origin)), st1)
    }
    Some((dom, cod, eff)) => {
        let (param_bid, st1) = E.fresh_synth_binder(st)
        let env_eff = E.env_with_row((env, eff))
        let (arms, pats, st2) = elaborate_eq_arms((env_eff, st1, eqs, dom, cod, origin, Nil, Nil))
        let st3 = P.check_coverage((env_eff, st2, pats, dom, sp))
        let prov = C.CoreProvenance(sp, origin)
        let scrut = C.CExprVal(C.CValVar(param_bid, dom, prov))
        let match_expr = C.CExprMatch(scrut, arms, cod, prov)
        let lam_ty = T.TyFun(dom, cod, eff)
        (C.CExprVal(C.CValLambda(param_bid, "_p", dom, match_expr, lam_ty, prov)), st3)
    }
}

elaborate_eq_arms : (E.TypeEnv, E.CheckState, List<R.ResolvedEquation>, T.Ty, T.Ty, C.CoreOrigin, List<C.CoreMatchArm>, List<C.CorePattern>) -> (List<C.CoreMatchArm>, List<C.CorePattern>, E.CheckState)
elaborate_eq_arms (env, st, eqs, dom, cod, origin, acc_a, acc_p) = match eqs {
    Nil => (reverse(acc_a), reverse(acc_p), st)
    Cons(eq, rest) => {
        let R.ResolvedEquation(pats, body, eq_sp) = eq
        match pats {
            Nil => {
                let st1 = E.add_diag((st, T.diag_simple(("type.pattern-arity", eq_sp, "Equation clause missing parameter pattern"))))
                elaborate_eq_arms((env, st1, rest, dom, cod, origin, acc_a, acc_p))
            }
            Cons(p0, prest) => {
                let (cp, binds, st1) = P.check_pattern((env, st, p0, dom, origin))
                let env2 = E.env_bind_many((env, binds))
                let (c_body, st2) = elaborate_clause_pats((env2, st1, prest, body, cod, eq_sp, origin))
                let arm = C.CoreMatchArm(cp, c_body, C.CoreProvenance(eq_sp, origin))
                elaborate_eq_arms((env, st2, rest, dom, cod, origin, Cons(arm, acc_a), Cons(cp, acc_p)))
            }
        }
    }
}
