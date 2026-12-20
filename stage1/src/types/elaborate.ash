//! Bidirectional typechecker and typed Core elaborator over ResolvedModule (AD-0006, AD-0007).
import @builtin.string as S
import @builtin.integer as I
import @std.core.ord (sub_int)
import @std.core.option (Option, None, Some)
import @std.data.list (List, Nil, Cons, append, length, reverse)
import @stage1.source (ByteSpan)
import @stage1.surface.ast as A
import @stage1.resolve.ids as ID
import @stage1.resolve.resolved as R
import @stage1.types.ty as T
import @stage1.types.float_literal as Float
import @std.text.format (int_to_string)
import @stage1.types.qual as Q
import @stage1.types.unify as U
import @stage1.types.env as E
import @stage1.types.env (ActiveSlot)
import @stage1.types.determine as D
import @stage1.types.solve as SV
import @stage1.types.pattern as P
import @stage1.types.contract as CT
import @stage1.types.effect_handlers (zip_tv_list, propagate_fixed_alias, lookup_active_slot,
    exact_effect_keys, HandlerProbe, required_effects, check_exact_selectors, singleton_groups, fresh_handler_types,
    select_predicate_groups, check_handler_uses, subtract_effect_keys, flatten_effect_groups,
    alloc_handler_binders, bind_handler_groups, fixed_slot_keys, BackingMethod, backing_method)
import @stage1.core.core as C
import @stage1.core.names as N
import @stage1.core.transform as X

// --- Scope escape check for `scope<S>` ---

ty_mentions_scope : (ID.NominalId, T.Ty) -> Bool
ty_mentions_scope (sid, ty) = Q.support_contains((Q.SupScope(Q.ScopeNominal(sid)), N.type_names((false, ty))))

ty_list_mentions_scope : (ID.NominalId, List<T.Ty>) -> Bool
ty_list_mentions_scope (sid, xs) = Q.support_contains((Q.SupScope(Q.ScopeNominal(sid)), N.type_list_names((false, xs))))

expression_span : R.ResolvedExpr -> ByteSpan
expression_span expr = match expr {
    R.RExprInt(_, sp) => sp
    R.RExprFloat(_, sp) => sp
    R.RExprString(_, sp) => sp
    R.RExprBool(_, sp) => sp
    R.RExprUnit(sp) => sp
    R.RExprRef(ref) => match ref {
        R.RefBinder(_, _, sp) => sp
        R.RefConstructor(_, _, sp) => sp
        R.RefMethod(_, _, sp) => sp
    }
    R.RExprHole(_, sp) => sp
    R.RExprTuple(_, sp) => sp
    R.RExprApp(_, _, sp) => sp
    R.RExprInfix(_, _, _, sp) => sp
    R.RExprLambda(_, _, _, sp) => sp
    R.RExprBlock(_, _, sp) => sp
    R.RExprMatch(_, _, sp) => sp
    R.RExprScope(_, _, _, sp) => sp
    R.RExprEffectRequest(_, _, _, sp) => sp
    R.RExprEffectHandler(_, _, _, _, _, sp) => sp
}

requirements_mention_scope : (ID.NominalId, U.Subst, List<T.ConstraintTy>) -> Bool
requirements_mention_scope (nid, sub, cs) = match cs {
    Nil => false
    Cons(T.ConstraintTy(_, args, _), rest) => match ty_list_mentions_scope((nid, U.apply_subst_ty_list((sub, args)))) {
        true => true
        false => requirements_mention_scope((nid, sub, rest))
    }
}

bindings_mention_scope : (ID.NominalId, U.Subst, List<(ID.BinderId, T.Scheme)>) -> Bool
bindings_mention_scope (nid, sub, bindings) = match bindings {
    Nil => false
    Cons(entry, rest) => {
        let (_, scheme) = entry
        let T.Scheme(_, cs, ty) = scheme
        match ty_mentions_scope((nid, U.apply_subst_ty((sub, ty)))) {
            true => true
            false => match requirements_mention_scope((nid, sub, cs)) {
                true => true
                false => bindings_mention_scope((nid, sub, rest))
            }
        }
    }
}

check_boundary : (E.CheckState, E.NominalBoundary) -> E.CheckState
check_boundary (st, boundary) = {
    let E.NominalBoundary(nid, ty, bindings, row, sp, declaration) = boundary
    let sub = E.state_subst(st)
    let outward = U.apply_subst_ty((sub, T.TyFun(T.ty_unit (), ty, row, Q.empty_authority ())))
    match (ty_mentions_scope((nid, outward)), bindings_mention_scope((nid, sub, bindings))) {
        (false, false) => st
        _ => E.add_diag((st, T.mk_diag(("type.local-nominal-escape", sp, Cons(declaration, Nil), None, None, "A local nominal occurs in an outward type"))))
    }
}

check_boundaries : (E.CheckState, List<E.NominalBoundary>) -> E.CheckState
check_boundaries (st, boundaries) = match boundaries {
    Nil => st
    Cons(boundary, rest) => check_boundaries((check_boundary((st, boundary)), rest))
}

pub check_nominal_boundaries : E.CheckState -> E.CheckState
check_nominal_boundaries st = match E.state_diags(st) {
    Cons(_, _) => st
    Nil => check_boundaries((st, E.state_nominal_boundaries(st)))
}

// --- Bidirectional expression elaboration ---

/// Synthesizes a type and typed Core expression for `expr`.
pub synth_expr : (E.TypeEnv, E.CheckState, R.ResolvedExpr) -> (C.CoreExpr, E.CheckState)
synth_expr (env, st, expr) = match expr {
    R.RExprInt(lex, sp) => (C.CExprVal(C.CValInt(lex, T.ty_int (), C.CoreProvenance(sp, C.OriginExpr))), st)
    R.RExprFloat(_, sp) => float_error((st, sp, "type.float-literal-width", "A float literal requires a concrete F32 or F64 type"))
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
    R.RExprEffectRequest(eff_inst, op_name, arg_opt, sp) => synth_eff_request((env, st, eff_inst, op_name, arg_opt, sp))
    R.RExprEffectHandler(sels, preds, is_cont, runner, body, sp) => synth_eff_handler((env, st, sels, preds, is_cont, runner, body, sp))
}

/// Checks `expr` against `expected_ty`, propagating expected types where required (AD-0006).
activate_qualification : (E.CheckState, T.Ty) -> E.CheckState
activate_qualification (st, ty) = match ty {
    T.TyQualified(_, _, _) => E.set_subst((st, U.enable_qualification((E.state_subst(st), true))))
    T.TyFun(_, _, _, auth) => match Q.is_empty_authority(auth) {
        true => st
        false => E.set_subst((st, U.enable_qualification((E.state_subst(st), true))))
    }
    _ => st
}

pub check_expr : (E.TypeEnv, E.CheckState, R.ResolvedExpr, T.Ty) -> (C.CoreExpr, E.CheckState)
check_expr (env, st, expr, expected_ty) = {
    let exp = U.apply_subst_ty((E.state_subst(st), expected_ty))
    let st = activate_qualification((st, exp))
    match expr {
        R.RExprFloat(lex, sp) => check_float((st, lex, exp, sp))
        R.RExprTuple(elems, sp) => match T.unqualify_ty(exp) {
            T.TyTuple(types) => match I.equal((length(elems), length(types))) {
                true => {
                    let (ces, actual, st1) = check_tuple_elements((env, st, elems, types, Nil, Nil))
                    let tuple = C.CExprTuple(reverse(ces), T.TyTuple(reverse(actual)), C.CoreProvenance(sp, C.OriginExpr))
                    check_elaborated((st1, tuple, exp))
                }
                false => check_synthesized((env, st, expr, exp))
            }
            _ => check_synthesized((env, st, expr, exp))
        }
        R.RExprHole(name, sp) => (C.CExprHole(name, exp, C.CoreProvenance(sp, C.OriginExpr)), st)
        R.RExprLambda(pats, ret_opt, body, sp) => check_lambda((env, st, pats, ret_opt, body, exp, sp))
        R.RExprBlock(items, final_e, sp) => synth_block((env, st, items, final_e, sp, Some(exp)))
        R.RExprMatch(scrut, arms, sp) => synth_match((env, st, scrut, arms, sp, Some(exp)))
        R.RExprScope(sid, _, body, sp) => synth_scope((env, st, sid, body, sp, Some(exp)))
        R.RExprApp(callee, arg, sp) => check_app((env, st, callee, arg, exp, sp))
        _ => check_synthesized((env, st, expr, exp))
    }
}

check_synthesized : (E.TypeEnv, E.CheckState, R.ResolvedExpr, T.Ty) -> (C.CoreExpr, E.CheckState)
check_synthesized (env, st, expr, exp) = {
    let (ce, st1) = synth_expr((env, st, expr))
    check_elaborated((st1, ce, exp))
}

check_elaborated : (E.CheckState, C.CoreExpr, T.Ty) -> (C.CoreExpr, E.CheckState)
check_elaborated (st, ce, exp) = {
    let found = C.core_expr_ty(ce)
    let sp = C.prov_span(C.core_expr_prov(ce))
    let sub = E.state_subst(st)
    match U.safe_value_restriction((sub, found, exp)) {
        Some(sub2) => (ce, E.set_subst((st, sub2)))
        None => (ce, E.unify_or_diag((st, exp, found, sp, "Expression type disagrees with expected type")))
    }
}

float_error : (E.CheckState, ByteSpan, String, String) -> (C.CoreExpr, E.CheckState)
float_error (st, sp, reason, message) = (C.CExprVal(C.CValFloat("0", T.TyError, C.CoreProvenance(sp, C.OriginExpr))), E.add_diag((st, T.diag_simple((reason, sp, message)))))

check_float : (E.CheckState, String, T.Ty, ByteSpan) -> (C.CoreExpr, E.CheckState)
check_float (st, lex, expected, sp) = match Float.float_tag(expected) {
    None => float_error((st, sp, "type.float-literal-width", "A float literal requires a concrete F32 or F64 type"))
    Some(tag) => match Float.round_bits((lex, tag)) {
        None => float_error((st, sp, "type.float-literal-range", "This literal rounds to infinity at the selected width"))
        Some(bits) => (C.CExprVal(C.CValFloat(int_to_string(bits), expected, C.CoreProvenance(sp, C.OriginExpr))), st)
    }
}

contextual_field_type : T.Ty -> Bool
contextual_field_type ty = match T.unqualify_ty(ty) {
    T.TyTuple(_) => true
    _ => match Float.float_tag(ty) {
        Some(_) => true
        None => false
    }
}

contextual_tuple_field : (R.ResolvedExpr, T.Ty) -> Bool
contextual_tuple_field (expr, ty) = match expr {
    R.RExprFloat(_, _) => true
    R.RExprApp(_, arg, _) => contextual_float_argument(arg)
    R.RExprTuple(_, _) => contextual_field_type(ty)
    R.RExprBlock(_, final, _) => match contextual_field_type(ty) {
        true => true
        false => contextual_tuple_field((final, ty))
    }
    R.RExprMatch(_, arms, _) => match contextual_field_type(ty) {
        true => true
        false => contextual_float_arms((arms, ty))
    }
    _ => false
}

contextual_float_arms : (List<R.ResolvedMatchArm>, T.Ty) -> Bool
contextual_float_arms (arms, ty) = match arms {
    Nil => false
    Cons(R.ResolvedMatchArm(_, body, _), rest) => match contextual_tuple_field((body, ty)) {
        true => true
        false => contextual_float_arms((rest, ty))
    }
}

check_tuple_elements : (E.TypeEnv, E.CheckState, List<R.ResolvedExpr>, List<T.Ty>, List<C.CoreExpr>, List<T.Ty>) -> (List<C.CoreExpr>, List<T.Ty>, E.CheckState)
check_tuple_elements (env, st, elems, types, acc, actual) = match (elems, types) {
    (Cons(e, es), Cons(t, ts)) => {
        let expected = U.apply_subst_ty((E.state_subst(st), t))
        let (ce, st1) = match contextual_tuple_field((e, expected)) {
            true => check_expr((env, st, e, expected))
            false => synth_expr((env, st, e))
        }
        check_tuple_elements((env, st1, es, ts, Cons(ce, acc), Cons(C.core_expr_ty(ce), actual)))
    }
    _ => (acc, actual, st)
}

contains_direct_float : List<R.ResolvedExpr> -> Bool
contains_direct_float elems = match elems {
    Cons(R.RExprFloat(_, _), _) => true
    Cons(_, rest) => contains_direct_float(rest)
    Nil => false
}

contextual_float_argument : R.ResolvedExpr -> Bool
contextual_float_argument arg = match arg {
    R.RExprFloat(_, _) => true
    R.RExprTuple(elems, _) => contains_direct_float(elems)
    _ => false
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
        Some(sch) => synth_binder_with_scheme((env, st, bid, sch, sp))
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
            let (ty, _, st1) = E.instantiate_checked_scheme((st, T.Scheme(tvs, Nil, full_ty), sp))
            (C.CExprVal(C.CValConstructor(cid, ty, C.CoreProvenance(sp, C.OriginExpr))), st1)
        }
    }
    R.RefMethod(mid, _, sp) => match E.lookup_method((env, mid)) {
        None => {
            let st2 = E.add_diag((st, T.diag_simple(("type.unknown-method", sp, "Interface method signature not found"))))
            (C.CExprHole("missing_method", T.TyError, C.CoreProvenance(sp, C.OriginExpr)), st2)
        }
        Some(mi) => {
            let E.MethodInfo(_, iid, _, iface_tvs, meth_tvs, mty) = mi
            let all_tvs = append((iface_tvs, meth_tvs))
            let iface_args = tvs_to_ty_vars(iface_tvs)
            let req = T.ConstraintTy(iid, iface_args, sp)
            let (ty, cs, st1) = E.instantiate_checked_scheme((E.require_method_indices((st, meth_tvs)), T.Scheme(all_tvs, Cons(req, Nil), mty), sp))
            let (token, st2) = E.record_wanted((st1, env, E.WantedMethod(mid), cs))
            (C.CExprVal(C.CValVar(token, ty, C.CoreProvenance(sp, C.OriginExpr))), st2)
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

any_scope_mentioned : (List<ID.NominalId>, List<T.Ty>) -> Bool
any_scope_mentioned (scopes, args) = match scopes {
    Nil => false
    Cons(sid, rest) => match ty_list_mentions_scope((sid, args)) {
        true => true
        false => any_scope_mentioned((rest, args))
    }
}

is_active_scoped_native : (E.TypeEnv, T.EffectInstanceTy) -> Bool
is_active_scoped_native (env, inst) = {
    let T.EffectInstanceTy(eid, args) = inst
    match E.is_foreign_effect((env, eid)) {
        true => any_scope_mentioned((E.env_scopes(env), args))
        false => false
    }
}

filter_active_scope_insts : (E.TypeEnv, List<T.EffectInstanceTy>) -> List<T.EffectInstanceTy>
filter_active_scope_insts (env, insts) = match insts {
    Nil => Nil
    Cons(inst, rest) => match is_active_scoped_native((env, inst)) {
        true => filter_active_scope_insts((env, rest))
        false => Cons(inst, filter_active_scope_insts((env, rest)))
    }
}

filter_active_scope_row : (E.TypeEnv, T.EffectRowTy) -> T.EffectRowTy
filter_active_scope_row (env, row) = {
    let T.EffectRowTy(insts, tail) = row
    T.EffectRowTy(filter_active_scope_insts((env, insts)), tail)
}

admit_scoped_call_row : (E.TypeEnv, E.CheckState, T.EffectRowTy, ByteSpan) -> E.CheckState
admit_scoped_call_row (env, st, eff_z, sp) = {
    let rem = filter_active_scope_row((env, eff_z))
    match is_pure_row(rem) {
        true => st
        false => E.admit_call_row_or_diag((st, E.env_row(env), rem, sp, "Call effect row is not permitted in ambient effect row"))
    }
}

check_app : (E.TypeEnv, E.CheckState, R.ResolvedExpr, R.ResolvedExpr, T.Ty, ByteSpan) -> (C.CoreExpr, E.CheckState)
check_app (env, st, callee, arg, exp, sp) = {
    let (c_callee, st1) = synth_expr((env, st, callee))
    let callee_ty = U.apply_subst_ty((E.state_subst(st1), C.core_expr_ty(c_callee)))
    match U.expose_function((E.state_subst(st1), callee_ty)) {
        Some(parts) => {
            let (dom, cod, eff) = parts
            let contextual = contextual_float_argument(arg)
            let st_arg = match contextual {
                false => st1
                true => match U.safe_value_restriction((E.state_subst(st1), cod, exp)) {
                    Some(sub_r) => E.set_subst((st1, sub_r))
                    None => E.unify_or_diag((st1, exp, cod, sp, "Expression type disagrees with expected type"))
                }
            }
            let (c_arg, checked) = check_expr((env, st_arg, arg, dom))
            let arg_sp = C.prov_span(C.core_expr_prov(c_arg))
            let callee_sp = C.prov_span(C.core_expr_prov(c_callee))
            let st2 = E.label_argument_mismatch((checked, arg_sp, callee_sp))
            let st2b = match contextual {
                true => st2
                false => match U.safe_value_restriction((E.state_subst(st2), cod, exp)) {
                    Some(sub_r) => E.set_subst((st2, sub_r))
                    None => E.unify_or_diag((st2, exp, cod, sp, "Expression type disagrees with expected type"))
                }
            }
            let eff_z = U.apply_subst_row((E.state_subst(st2b), eff))
            let st3 = match is_pure_row(eff_z) {
                true => st2b
                false => admit_scoped_call_row((env, st2b, eff_z, sp))
            }
            let res_ty = U.apply_subst_ty((E.state_subst(st3), cod))
            (C.CExprApp(c_callee, c_arg, res_ty, C.CoreProvenance(sp, C.OriginExpr)), st3)
        }
        None => {
            let (ce, st2) = synth_app((env, st, callee, arg, sp))
            let found = C.core_expr_ty(ce)
            match U.safe_value_restriction((E.state_subst(st2), found, exp)) {
                Some(sub2) => (ce, E.set_subst((st2, sub2)))
                None => (ce, E.unify_or_diag((st2, exp, found, sp, "Expression type disagrees with expected type")))
            }
        }
    }
}

synth_app : (E.TypeEnv, E.CheckState, R.ResolvedExpr, R.ResolvedExpr, ByteSpan) -> (C.CoreExpr, E.CheckState)
synth_app (env, st, callee, arg, sp) = {
    let (c_callee, st1) = synth_expr((env, st, callee))
    let callee_ty = U.apply_subst_ty((E.state_subst(st1), C.core_expr_ty(c_callee)))
    match U.expose_function((E.state_subst(st1), callee_ty)) {
        Some((dom, cod, eff)) => {
            let (c_arg, checked) = check_expr((env, st1, arg, dom))
            let arg_sp = C.prov_span(C.core_expr_prov(c_arg))
            let callee_sp = C.prov_span(C.core_expr_prov(c_callee))
            let st2 = E.label_argument_mismatch((checked, arg_sp, callee_sp))
            let eff_z = U.apply_subst_row((E.state_subst(st2), eff))
            let st3 = match is_pure_row(eff_z) {
                true => st2
                false => admit_scoped_call_row((env, st2, eff_z, sp))
            }
            let res_ty = U.apply_subst_ty((E.state_subst(st3), cod))
            (C.CExprApp(c_callee, c_arg, res_ty, C.CoreProvenance(sp, C.OriginExpr)), st3)
        }
        None => match callee_ty {
            T.TyMeta(_) => {
                let (dom, st2) = E.fresh_meta(st1)
                let (cod, st3) = E.fresh_meta(st2)
                let (c_arg, st4) = check_expr((env, st3, arg, dom))
                let fun_ty = T.TyFun(dom, cod, E.env_row(env), Q.empty_authority ())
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

type CaptureQualification = CaptureQualification(Q.ValueUsage, List<Q.SupportAtom>)

capture_refs : (E.TypeEnv, U.Subst, List<ID.BinderId>, CaptureQualification) -> CaptureQualification
capture_refs (env, sub, refs, acc) = match refs {
    Nil => acc
    Cons(bid, rest) => match E.lookup_binder((env, bid)) {
        None => capture_refs((env, sub, rest, acc))
        Some(scheme) => {
            let T.Scheme(_, _, ty) = scheme
            let CaptureQualification(usage, support) = acc
            let next_usage = Q.usage_intersect((usage, U.effective_usage((sub, ty))))
            let next_support = Q.support_union((support, U.retained_support((sub, ty))))
            capture_refs((env, sub, rest, CaptureQualification(next_usage, next_support)))
        }
    }
}

infer_lambda_qualification : (E.TypeEnv, E.CheckState, C.CoreExpr) -> C.CoreExpr
infer_lambda_qualification (env, st, expr) = {
    let sub = E.state_subst(st)
    match U.qualification_active(sub) {
        false => expr
        true => {
            let CaptureQualification(usage, support) = capture_refs((env, sub, N.expr_binders(expr), CaptureQualification(Q.UUnrestricted, Nil)))
            qualify_lambda_expr((expr, Q.empty_authority (), usage, support))
        }
    }
}

synth_lambda : (E.TypeEnv, E.CheckState, List<R.ResolvedPattern>, Option<R.ResolvedType>, R.ResolvedExpr, ByteSpan) -> (C.CoreExpr, E.CheckState)
synth_lambda (env, st, pats, ret_opt, body, sp) = match pats {
    Nil => match ret_opt {
        None => synth_expr((env, st, body))
        Some(rty) => {
            let (ty, st1) = E.checked_resolved_ty((st, rty, sp))
            check_expr((env, st1, body, ty))
        }
    }
    Cons(p, rest) => {
        let (dom, st1) = E.fresh_meta(st)
        let (cp, binds, st2) = P.check_pattern((env, st1, p, dom, C.OriginInlineOperational))
        let env2 = E.env_without_scopes(E.env_bind_many((env, binds)))
        let (inner, st3) = synth_lambda((env2, st2, rest, ret_opt, body, sp))
        let (expr, st4) = wrap_pat_lambda((st3, cp, inner, sp, C.OriginInlineOperational))
        (infer_lambda_qualification((env, st4, expr)), st4)
    }
}

qualify_lambda_expr : (C.CoreExpr, Q.AuthorityContract, Q.ValueUsage, List<Q.SupportAtom>) -> C.CoreExpr
qualify_lambda_expr (lam_expr, auth, usage, sup) = match lam_expr {
    C.CExprVal(v) => match v {
        C.CValLambda(bid, name, pty, lbody, fty, prov) => {
            let q_ty = match fty {
                T.TyFun(fd, fc, fe, _) => T.mk_qualified((T.TyFun(fd, fc, fe, auth), usage, sup))
                other => T.mk_qualified((other, usage, sup))
            }
            C.CExprVal(C.CValLambda(bid, name, pty, lbody, q_ty, prov))
        }
        _ => lam_expr
    }
    _ => lam_expr
}

check_lambda : (E.TypeEnv, E.CheckState, List<R.ResolvedPattern>, Option<R.ResolvedType>, R.ResolvedExpr, T.Ty, ByteSpan) -> (C.CoreExpr, E.CheckState)
check_lambda (env, st, pats, ret_opt, body, expected_ty, sp) = match pats {
    Nil => check_expr((env, st, body, expected_ty))
    Cons(p, rest) => match U.expose_function_with_authority((E.state_subst(st), expected_ty)) {
        Some(parts) => {
            let (dom, cod, eff, auth) = parts
            let (cp, binds, st1) = P.check_pattern((env, st, p, dom, C.OriginInlineOperational))
            let env2 = E.env_with_row((E.env_without_scopes(E.env_bind_many((env, binds))), eff))
            let (inner, st2) = check_lambda((env2, st1, rest, ret_opt, body, cod, sp))
            let (lam_expr, st3) = wrap_pat_lambda_eff((st2, cp, inner, eff, sp, C.OriginInlineOperational))
            let z_exp = U.apply_subst_ty((E.state_subst(st3), expected_ty))
            (qualify_lambda_expr((lam_expr, auth, T.ty_usage(z_exp), T.ty_support(z_exp))), st3)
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
    let lam_ty = T.TyFun(pty, bty, eff, Q.empty_authority ())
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

check_let_initializer : (E.TypeEnv, E.CheckState, R.ResolvedExpr, T.Ty) -> (C.CoreExpr, E.CheckState)
check_let_initializer (env, st, rhs, expected) = {
    let before = length(E.state_diags(st))
    let (c_rhs, st1) = check_expr((env, st, rhs, expected))
    match I.equal((before, length(E.state_diags(st1)))) {
        true => (c_rhs, st1)
        false => (c_rhs, retag_top_binding_initializer((st1, expression_span(rhs))))
    }
}

span_matches : (ByteSpan, ByteSpan) -> Bool
span_matches (ByteSpan(s1, e1), ByteSpan(s2, e2)) = match I.equal((s1, s2)) {
    true => I.equal((e1, e2))
    false => false
}

retag_top_binding_initializer : (E.CheckState, ByteSpan) -> E.CheckState
retag_top_binding_initializer (st, target) = {
    let E.CheckState(mid, sub, nm, nb, wanted, diags, ua, effects) = st
    match diags {
        Cons(T.TypeDiagnostic(code, sp, rel, exp, found, help), rest) => match (S.equal((code, "type.mismatch")), span_matches((sp, target))) {
            (true, true) => E.CheckState(mid, sub, nm, nb, wanted, Cons(T.TypeDiagnostic("type.binding-initializer", sp, rel, exp, found, help), rest), ua, effects)
            _ => st
        }
        Nil => st
    }
}

synth_block : (E.TypeEnv, E.CheckState, List<R.ResolvedBlockItem>, R.ResolvedExpr, ByteSpan, Option<T.Ty>) -> (C.CoreExpr, E.CheckState)
synth_block (env, st, items, final_e, sp, exp_opt) = match items {
    Nil => match exp_opt {
        None => synth_expr((env, st, final_e))
        Some(exp) => check_expr((env, st, final_e, exp))
    }
    Cons(item, rest) => synth_block_item((env, st, item, rest, final_e, sp, exp_opt))
}

register_local_newtype : (E.CheckState, ID.NominalId, ID.ConstructorId, List<ID.TypeVarRecord>, T.Ty, T.Ty, ByteSpan) -> E.CheckState
register_local_newtype (st, nid, cid, tvs, inner_ty, result_ty, sp) = {
    let sub = E.state_subst(st)
    let st1 = match Q.usage_allows_copy(U.effective_usage((sub, inner_ty))) {
        true => st
        false => E.add_diag((st, T.diag_simple(("type.value-usage", sp, "Local newtype payload must support unrestricted value usage"))))
    }
    let nominal = U.NominalSupport(nid, tvs, Cons(inner_ty, Nil), Q.UUnrestricted, ID.OrdinaryNominal)
    let st2 = E.set_subst((st1, U.include_nominal_support((sub, nominal))))
    E.record_lexical_ctor((st2, C.CoreCtorSig(cid, nid, Some(inner_ty), result_ty)))
}

generalize_let_indices : (E.TypeEnv, E.CheckState, E.CheckState, R.ResolvedPattern, Option<R.ResolvedType>, R.ResolvedExpr, T.Ty, ByteSpan) -> (T.Ty, Option<T.Scheme>, E.CheckState)
generalize_let_indices (env, before, checked, pat, annotation, rhs, ty, sp) = match annotation {
    Some(_) => (ty, None, checked)
    None => match rhs {
        R.RExprLambda(_, _, _, _) => generalize_lambda_pattern((env, before, checked, pat, ty, sp))
        _ => (ty, None, checked)
    }
}

generalize_lambda_pattern : (E.TypeEnv, E.CheckState, E.CheckState, R.ResolvedPattern, T.Ty, ByteSpan) -> (T.Ty, Option<T.Scheme>, E.CheckState)
generalize_lambda_pattern (env, before, checked, pat, ty, sp) = match pat {
    R.RPatVar(bid, _, _) => match I.equal((length(E.state_wanted(before)), length(E.state_wanted(checked)))) {
        true => E.generalize_local_indices((checked, env, bid, ty, E.state_next_meta(before), sp))
        false => (ty, None, checked)
    }
    _ => (ty, None, checked)
}

bind_generalized_indices : (E.TypeEnv, R.ResolvedPattern, Option<T.Scheme>) -> E.TypeEnv
bind_generalized_indices (env, pat, scheme) = match scheme {
    None => env
    Some(sch) => match pat {
        R.RPatVar(bid, _, _) => E.env_bind((env, bid, sch))
        _ => env
    }
}

synth_block_item : (E.TypeEnv, E.CheckState, R.ResolvedBlockItem, List<R.ResolvedBlockItem>, R.ResolvedExpr, ByteSpan, Option<T.Ty>) -> (C.CoreExpr, E.CheckState)
synth_block_item (env, st, item, rest, final_e, sp, exp_opt) = match item {
    R.RBlockLet(pat, ann_opt, rhs, item_sp) => {
        let (c_rhs, st1) = match ann_opt {
            None => synth_expr((env, st, rhs))
            Some(rty) => {
                let (ty, checked) = E.checked_resolved_ty((st, rty, item_sp))
                check_let_initializer((env, checked, rhs, ty))
            }
        }
        let rhs_ty = U.apply_subst_ty((E.state_subst(st1), C.core_expr_ty(c_rhs)))
        let (bound_ty, general, generalized_st) = generalize_let_indices((env, st, st1, pat, ann_opt, rhs, rhs_ty, item_sp))
        let (c_pat, binds, st2) = P.check_pattern((env, generalized_st, pat, bound_ty, C.OriginLetBinding))
        let env2 = propagate_fixed_alias((bind_generalized_indices((E.env_bind_many((env, binds)), pat, general)), pat, rhs))
        let checked = P.check_binding_coverage((env, st2, c_pat, bound_ty, item_sp))
        let (c_body, st3) = synth_block((env2, checked, rest, final_e, sp, exp_opt))
        (C.CExprLet(c_pat, c_rhs, c_body, C.core_expr_ty(c_body), C.CoreProvenance(item_sp, C.OriginLetBinding)), st3)
    }
    R.RBlockLetRec(recs, item_sp) => {
        let (env2, rec_tys, st1) = prebind_recs((env, st, recs, Nil))
        let (c_defs, st2) = check_rec_bodies((env2, st1, recs, rec_tys, Nil))
        let (c_body, st3) = synth_block((env2, st2, rest, final_e, sp, exp_opt))
        (C.CExprLetRec(c_defs, c_body, C.core_expr_ty(c_body), C.CoreProvenance(item_sp, C.OriginLetBinding)), st3)
    }
    R.RBlockNewtype(nid, cid, tvs, inner_rty, declaration) => {
        let (inner_ty, declared_st) = E.checked_resolved_ty((st, inner_rty, declaration))
        let res_ty = T.TyNominal(nid, tvs_to_ty_vars(tvs))
        let env1 = E.env_push_scope((E.env_add_nominal((env, E.NominalInfo(nid, true, tvs, Cons(cid, Nil)))), nid))
        let env2 = E.env_add_ctor((env1, E.CtorInfo(cid, nid, tvs, Some(inner_ty), res_ty)))
        let st1 = register_local_newtype((declared_st, nid, cid, tvs, inner_ty, res_ty, declaration))
        let (body, st2) = synth_block((env2, st1, rest, final_e, sp, exp_opt))
        let boundary = E.NominalBoundary(nid, C.core_expr_ty(body), E.env_bindings(env), E.env_row(env), expression_span(final_e), declaration)
        (body, E.record_nominal_boundary((st2, boundary)))
    }
    R.RBlockLexicalEvidence(eid, iface_app, methods, item_sp) => {
        let (env2, definitions, st1) = elaborate_lexical_evidence((env, st, eid, iface_app, methods, item_sp))
        let (body, st2) = synth_block((env2, st1, rest, final_e, sp, exp_opt))
        (bind_lexical_methods((eid, definitions, body)), st2)
    }
    R.RBlockAssume(prop, item_sp) => {
        let st1 = CT.check_block_assume((env, prop, item_sp, st))
        let (c_body, st2) = synth_block((env, st1, rest, final_e, sp, exp_opt))
        let assume_node = C.CExprAssume(T.ty_unit (), C.CoreProvenance(item_sp, C.OriginExpr))
        let wild = C.CPatWildcard(T.ty_unit (), C.CoreProvenance(item_sp, C.OriginSynthetic))
        (C.CExprLet(wild, assume_node, c_body, C.core_expr_ty(c_body), C.CoreProvenance(item_sp, C.OriginExpr)), st2)
    }
}

type LexicalGroup = LexicalGroup(E.MethodInfo, ID.BinderId, List<R.ResolvedEquation>, ByteSpan)
type LexicalDefinition = LexicalDefinition(ID.MethodId, ID.BinderId, T.Ty, C.CoreExpr, ByteSpan)

selection_key : (E.TypeEnv, ID.InterfaceId, List<T.Ty>) -> List<T.Ty>
selection_key (env, iid, args) = match D.lookup_determinants((iid, E.env_interface_rules(env))) {
    Some(mask) => D.key_args((mask, args))
    None => args
}

has_active_nominal : (List<ID.NominalId>, List<T.Ty>) -> Bool
has_active_nominal (ids, key) = match ids {
    Nil => false
    Cons(id, rest) => match ty_list_mentions_scope((id, key)) {
        true => true
        false => has_active_nominal((rest, key))
    }
}

check_lexical_key : (E.TypeEnv, E.CheckState, T.ConstraintTy) -> E.CheckState
check_lexical_key (env, st, head) = {
    let T.ConstraintTy(iid, args, sp) = head
    let key = selection_key((env, iid, args))
    match has_active_nominal((E.env_active_nominals(env), key)) {
        false => E.add_diag((st, T.diag_simple(("evidence.missing-local-key", sp, "Selection key must include an active local nominal"))))
        true => check_lexical_duplicates((env, st, head, key, E.env_lexical_sources(env)))
    }
}

check_lexical_duplicates : (E.TypeEnv, E.CheckState, T.ConstraintTy, List<T.Ty>, List<E.LexicalSource>) -> E.CheckState
check_lexical_duplicates (env, st, head, key, sources) = match sources {
    Nil => st
    Cons(E.LexicalSource(_, T.ConstraintTy(other, args, previous), _), rest) => {
        let T.ConstraintTy(iid, actual, sp) = head
        match (ID.interface_id_equal((iid, other)), U.ty_list_equal((key, selection_key((env, iid, args))))) {
            (true, true) => {
                let code = match U.ty_list_equal((actual, args)) {
                    true => "evidence.duplicate"
                    false => "evidence.determination-conflict"
                }
                E.add_diag((st, T.mk_diag((code, sp, Cons(previous, Nil), None, None, "An active lexical source already has this selection key"))))
            }
            _ => check_lexical_duplicates((env, st, head, key, rest))
        }
    }
}

lookup_lexical_group : (ID.MethodId, List<LexicalGroup>) -> Option<ByteSpan>
lookup_lexical_group (mid, groups) = match groups {
    Nil => None
    Cons(LexicalGroup(E.MethodInfo(other, _, _, _, _, _), _, _, sp), rest) => match ID.method_id_equal((mid, other)) {
        true => Some(sp)
        false => lookup_lexical_group((mid, rest))
    }
}

lexical_member : (E.TypeEnv, ID.InterfaceId, String, Option<ID.MethodId>) -> Option<E.MethodInfo>
lexical_member (env, iid, name, contextual) = match contextual {
    None => E.lookup_method_by_name((env, iid, name))
    Some(mid) => {
        let ID.MethodId(owner, _) = mid
        match ID.interface_id_equal((owner, iid)) {
            true => E.lookup_method((env, mid))
            false => None
        }
    }
}

check_lexical_members : (E.TypeEnv, E.CheckState, ID.InterfaceId, List<R.ResolvedLexicalMethod>, List<LexicalGroup>, ByteSpan) -> (List<LexicalGroup>, E.CheckState)
check_lexical_members (env, st, iid, methods, acc, header) = match methods {
    Nil => (reverse(acc), check_lexical_required((st, E.methods_for_interface((env, iid)), acc, header)))
    Cons(R.ResolvedLexicalMethod(name, contextual, bid, eqs, sp), rest) => match lexical_member((env, iid, name, contextual)) {
        None => (Nil, E.add_diag((st, T.diag_simple(("evidence.extra-method", sp, "Method does not belong to this interface")))))
        Some(info) => {
            let E.MethodInfo(mid, _, _, _, _, _) = info
            match lookup_lexical_group((mid, acc)) {
                Some(previous) => (Nil, E.add_diag((st, T.mk_diag(("evidence.duplicate-method", sp, Cons(previous, Nil), None, None, "Repeated method group")))))
                None => check_lexical_members((env, st, iid, rest, Cons(LexicalGroup(info, bid, eqs, sp), acc), header))
            }
        }
    }
}

check_lexical_required : (E.CheckState, List<E.MethodInfo>, List<LexicalGroup>, ByteSpan) -> E.CheckState
check_lexical_required (st, required, groups, header) = match required {
    Nil => st
    Cons(E.MethodInfo(mid, _, _, _, _, _), rest) => match lookup_lexical_group((mid, groups)) {
        None => E.add_diag((st, T.diag_simple(("evidence.missing-method", header, "Required interface method is absent"))))
        Some(_) => check_lexical_required((st, rest, groups, header))
    }
}

lexical_rigids : (E.CheckState, List<ID.TypeVarRecord>, List<ID.TypeVarRecord>, List<(ID.TypeVariableId, T.Ty)>, List<(ID.TypeVariableId, T.EffectTailTy)>) -> (List<ID.TypeVarRecord>, List<(ID.TypeVariableId, T.Ty)>, List<(ID.TypeVariableId, T.EffectTailTy)>, E.CheckState)
lexical_rigids (st, tvs, fresh, ts, rs) = match tvs {
    Nil => (reverse(fresh), ts, rs, st)
    Cons(ID.TypeVarRecord(tv, name, kind, sp), rest) => {
        let (ID.BinderId(owner, ordinal), st1) = E.fresh_synth_binder(st)
        let id = ID.TypeVariableId(owner, sub_int((0, I.add((I.mul((3, ordinal)), 1)))))
        let fresh2 = Cons(ID.TypeVarRecord(id, name, kind, sp), fresh)
        match kind {
            ID.RKindEffectRow => lexical_rigids((st1, rest, fresh2, ts, Cons((tv, T.TailRigid(id)), rs)))
            _ => lexical_rigids((st1, rest, fresh2, Cons((tv, T.TyVar(id)), ts), rs))
        }
    }
}

check_lexical_bodies : (E.TypeEnv, E.CheckState, List<T.Ty>, List<LexicalGroup>, List<LexicalDefinition>, List<(ID.MethodId, ID.BinderId)>) -> (List<LexicalDefinition>, List<(ID.MethodId, ID.BinderId)>, E.CheckState)
check_lexical_bodies (env, st, args, groups, defs, binds) = match groups {
    Nil => (reverse(defs), reverse(binds), st)
    Cons(LexicalGroup(E.MethodInfo(mid, _, _, iface_tvs, method_tvs, method_ty), bid, eqs, sp), rest) => {
        let (rigids, ts, rs, st1) = lexical_rigids((st, method_tvs, Nil, zip_tv_list((iface_tvs, args)), Nil))
        let ty = U.subst_tv_ty_with_support((E.state_subst(st), ts, rs, method_ty))
        let (body, st2) = elaborate_equations((E.env_with_row((env, T.pure_row ())), E.require_method_indices((st1, rigids)), A.EquationalPresentation, eqs, ty, sp))
        let binding_ty = match rigids {
            Nil => ty
            Cons(_, _) => T.TyEvidence(mid, args, rigids, ty)
        }
        let def = LexicalDefinition(mid, bid, binding_ty, body, sp)
        check_lexical_bodies((env, st2, args, rest, Cons(def, defs), Cons((mid, bid), binds)))
    }
}

elaborate_lexical_evidence : (E.TypeEnv, E.CheckState, ID.LexicalEvidenceId, R.ResolvedInterfaceApp, List<R.ResolvedLexicalMethod>, ByteSpan) -> (E.TypeEnv, List<LexicalDefinition>, E.CheckState)
elaborate_lexical_evidence (env, st, eid, app, methods, sp) = {
    let R.ResolvedInterfaceApp(iid, rargs, header) = app
    let args = U.resolved_list_to_ty(rargs)
    let head = T.ConstraintTy(iid, args, header)
    let before = length(E.state_diags(st))
    let checked = check_lexical_key((env, E.require_index_free((st, args, header)), head))
    match I.equal((before, length(E.state_diags(checked)))) {
        false => (env, Nil, checked)
        true => {
            let (groups, st1) = check_lexical_members((env, checked, iid, methods, Nil, header))
            match I.equal((before, length(E.state_diags(st1)))) {
                false => (env, Nil, st1)
                true => {
                    let implied = SV.expand_constraints((env, E.state_subst(st1), Cons(head, Nil)))
                    let st2 = match implied {
                        Cons(_, Cons(parent, rest)) => {
                            let (_, recorded) = E.record_wanted((st1, env, E.WantedCheck, Cons(parent, rest)))
                            recorded
                        }
                        _ => st1
                    }
                    let (definitions, binds, st3) = check_lexical_bodies((env, st2, args, groups, Nil, Nil))
                    match I.equal((before, length(E.state_diags(st3)))) {
                        false => (env, Nil, st3)
                        true => (E.env_with_lexical_sources((env, Cons(E.LexicalSource(eid, head, binds), E.env_lexical_sources(env)))), definitions, st3)
                    }
                }
            }
        }
    }
}

bind_lexical_methods : (ID.LexicalEvidenceId, List<LexicalDefinition>, C.CoreExpr) -> C.CoreExpr
bind_lexical_methods (eid, defs, body) = match defs {
    Nil => body
    Cons(LexicalDefinition(mid, bid, ty, rhs, sp), rest) => C.CExprLetMethod(eid, mid, bid, ty, rhs, bind_lexical_methods((eid, rest, body)), C.core_expr_ty(body), C.CoreProvenance(sp, C.OriginLetBinding))
}

prebind_recs : (E.TypeEnv, E.CheckState, List<R.ResolvedRecBinding>, List<T.Ty>) -> (E.TypeEnv, List<T.Ty>, E.CheckState)
prebind_recs (env, st, recs, acc_t) = match recs {
    Nil => (env, reverse(acc_t), st)
    Cons(rb, rest) => {
        let R.ResolvedRecBinding(bid, _, ann_opt, _, declaration) = rb
        let (ty, st1) = match ann_opt {
            None => E.fresh_meta(st)
            Some(rty) => E.checked_resolved_ty((st, rty, declaration))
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
    let C.CoreProvenance(value_span, _) = C.core_expr_prov(c_scrut)
    let (c_arms, rows, st3) = check_match_arms((env, st2, arms, scrut_ty, res_ty, Nil, P.start_coverage (), (value_span, sp)))
    let st4 = P.finish_coverage((env, st3, rows, scrut_ty, sp))
    let final_ty = U.apply_subst_ty((E.state_subst(st4), res_ty))
    (C.CExprMatch(c_scrut, c_arms, final_ty, C.CoreProvenance(sp, C.OriginMatchArm)), st4)
}

check_match_arms : (E.TypeEnv, E.CheckState, List<R.ResolvedMatchArm>, T.Ty, T.Ty, List<C.CoreMatchArm>, P.CoverageRows, (ByteSpan, ByteSpan)) -> (List<C.CoreMatchArm>, P.CoverageRows, E.CheckState)
check_match_arms (env, st, arms, scrut_ty, res_ty, acc_a, rows, sites) = match arms {
    Nil => (reverse(acc_a), rows, st)
    Cons(arm, rest) => {
        let R.ResolvedMatchArm(pat, body, arm_sp) = arm
        let (c_pat, binds, patterned) = P.check_pattern((env, st, pat, scrut_ty, C.OriginMatchArm))
        let (value_span, whole_span) = sites
        let st1 = E.label_match_pattern_mismatch((patterned, value_span, whole_span))
        let env2 = E.env_bind_many((env, binds))
        let (covered, next) = P.add_coverage((env, st1, rows, c_pat, scrut_ty, arm_sp))
        match E.state_diags(covered) {
            Cons(_, _) => (reverse(acc_a), next, covered)
            Nil => {
                let (c_body, st2) = check_expr((env2, covered, body, res_ty))
                let c_arm = C.CoreMatchArm(c_pat, c_body, C.CoreProvenance(arm_sp, C.OriginMatchArm))
                check_match_arms((env, st2, rest, scrut_ty, res_ty, Cons(c_arm, acc_a), next, sites))
            }
        }
    }
}

authenticated_native_instances : (E.TypeEnv, List<T.EffectInstanceTy>) -> List<T.EffectInstanceTy>
authenticated_native_instances (env, xs) = match xs {
    Nil => Nil
    Cons(inst, rest) => {
        let T.EffectInstanceTy(id, _) = inst
        match E.is_foreign_effect((env, id)) {
            true => Cons(inst, authenticated_native_instances((env, rest)))
            false => authenticated_native_instances((env, rest))
        }
    }
}

/// Installs exact native requirements after the scope body has been zonked.
pub wrap_scope_native : (E.TypeEnv, ID.NominalId, C.CoreExpr, C.CoreProvenance) -> C.CoreExpr
wrap_scope_native (env, sid, body, prov) = {
    let instances = authenticated_native_instances((env, X.scope_effect_requirements((sid, body))))
    match instances {
        Nil => body
        Cons(_, _) => C.CExprOp(C.OpNativeInterpret(instances, body), C.core_expr_ty(body), prov)
    }
}

synth_scope : (E.TypeEnv, E.CheckState, ID.NominalId, R.ResolvedExpr, ByteSpan, Option<T.Ty>) -> (C.CoreExpr, E.CheckState)
synth_scope (env, st, sid, body, sp, exp_opt) = {
    let st = E.set_subst((st, U.enable_qualification((E.state_subst(st), true))))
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

synth_eff_request : (E.TypeEnv, E.CheckState, R.ResolvedEffectInstance, String, Option<R.ResolvedExpr>, ByteSpan) -> (C.CoreExpr, E.CheckState)
synth_eff_request (env, st, _, _, arg_opt, sp) = {
    let st1 = match arg_opt {
        None => st
        Some(arg) => {
            let (_, s) = synth_expr((env, st, arg))
            s
        }
    }
    let st2 = E.add_diag((st1, T.diag_simple(("type.unhandled-effect-request", sp, "`perform` requires an enclosing interface-backed handler or fixed effectful signature"))))
    (C.CExprHole("unhandled_perform", T.TyError, C.CoreProvenance(sp, C.OriginExpr)), st2)
}

// --- Equational & inline operational convergence (AD-0006, AD-0007) ---

presentation_origin : A.GlobalPresentation -> C.CoreOrigin
presentation_origin A.EquationalPresentation = C.OriginEquationalClause
presentation_origin A.InlineOperationalPresentation = C.OriginInlineOperational

type EquationArg = EquationArg(ID.BinderId, T.Ty, T.Ty, T.EffectRowTy, Q.AuthorityContract)

same_pattern_count : (List<R.ResolvedPattern>, List<R.ResolvedPattern>) -> Bool
same_pattern_count (left, right) = match left {
    Nil => match right {
        Nil => true
        Cons(_, _) => false
    }
    Cons(_, ls) => match right {
        Nil => false
        Cons(_, rs) => same_pattern_count((ls, rs))
    }
}

equations_have_arity : (List<R.ResolvedPattern>, List<R.ResolvedEquation>) -> Bool
equations_have_arity (pats, eqs) = match eqs {
    Nil => true
    Cons(eq, rest) => {
        let R.ResolvedEquation(other, _, _) = eq
        match same_pattern_count((pats, other)) {
            true => equations_have_arity((pats, rest))
            false => false
        }
    }
}

equation_args : (E.CheckState, T.Ty, List<R.ResolvedPattern>, List<EquationArg>) -> (Option<(List<EquationArg>, T.Ty, T.EffectRowTy)>, E.CheckState)
equation_args (st, ty, pats, acc) = match U.expose_function_with_authority((E.state_subst(st), ty)) {
    None => (None, st)
    Some(parts) => {
        let (dom, cod, eff, auth) = parts
        let (bid, st1) = E.fresh_synth_binder(st)
        let args = Cons(EquationArg(bid, dom, cod, eff, auth), acc)
        match pats {
            Nil => (Some((reverse(args), cod, eff)), st1)
            Cons(_, rest) => equation_args((st1, cod, rest, args))
        }
    }
}

equation_arg_types : List<EquationArg> -> List<T.Ty>
equation_arg_types args = match args {
    Nil => Nil
    Cons(EquationArg(_, dom, _, _, _), rest) => Cons(dom, equation_arg_types(rest))
}

equation_arg_values : (List<EquationArg>, C.CoreProvenance) -> List<C.CoreExpr>
equation_arg_values (args, prov) = match args {
    Nil => Nil
    Cons(EquationArg(bid, dom, _, _, _), rest) => Cons(C.CExprVal(C.CValVar(bid, dom, prov)), equation_arg_values((rest, prov)))
}

wrap_equation_args : (List<EquationArg>, C.CoreExpr, C.CoreProvenance) -> C.CoreExpr
wrap_equation_args (args, body, prov) = match args {
    Nil => body
    Cons(EquationArg(bid, dom, cod, eff, auth), rest) => {
        let inner = wrap_equation_args((rest, body, prov))
        C.CExprVal(C.CValLambda(bid, "_p", dom, inner, T.TyFun(dom, cod, eff, auth), prov))
    }
}

check_equation_patterns : (E.TypeEnv, E.CheckState, List<R.ResolvedPattern>, List<T.Ty>, C.CoreOrigin, List<C.CorePattern>) -> (List<C.CorePattern>, E.TypeEnv, E.CheckState)
check_equation_patterns (env, st, pats, tys, origin, acc) = match pats {
    Nil => (reverse(acc), env, st)
    Cons(pat, rest) => match tys {
        Nil => (reverse(acc), env, st)
        Cons(ty, domains) => {
            let (checked, binds, st1) = P.check_pattern((env, st, pat, ty, origin))
            check_equation_patterns((E.env_bind_many((env, binds)), st1, rest, domains, origin, Cons(checked, acc)))
        }
    }
}

check_equation_arms : (E.TypeEnv, E.CheckState, List<R.ResolvedEquation>, List<T.Ty>, T.Ty, T.Ty, C.CoreOrigin, List<C.CoreMatchArm>, P.CoverageRows) -> (List<C.CoreMatchArm>, P.CoverageRows, E.CheckState)
check_equation_arms (env, st, eqs, domains, scrut_ty, result_ty, origin, acc, rows) = match eqs {
    Nil => (reverse(acc), rows, st)
    Cons(eq, rest) => {
        let R.ResolvedEquation(pats, body, sp) = eq
        let prov = C.CoreProvenance(sp, origin)
        let (checked, env1, st1) = check_equation_patterns((env, st, pats, domains, origin, Nil))
        let arm_pat = match checked {
            Cons(pat, Nil) => pat
            _ => C.CPatTuple(checked, scrut_ty, prov)
        }
        let (covered, next) = P.add_coverage((env, st1, rows, arm_pat, scrut_ty, sp))
        match E.state_diags(covered) {
            Cons(_, _) => (reverse(acc), next, covered)
            Nil => {
                let (inner, st2) = check_expr((env1, covered, body, result_ty))
                let arm = C.CoreMatchArm(arm_pat, inner, prov)
                check_equation_arms((env, st2, rest, domains, scrut_ty, result_ty, origin, Cons(arm, acc), next))
            }
        }
    }
}

equation_shape_failure : (E.CheckState, T.Ty, ByteSpan, C.CoreOrigin, String, String) -> (C.CoreExpr, E.CheckState)
equation_shape_failure (st, ty, sp, origin, code, message) = {
    let checked = E.add_diag((st, T.diag_simple((code, sp, message))))
    (C.CExprHole("equation_shape", ty, C.CoreProvenance(sp, origin)), checked)
}

elaborate_argument_equations : (E.TypeEnv, E.CheckState, List<R.ResolvedEquation>, List<R.ResolvedPattern>, T.Ty, ByteSpan, C.CoreOrigin) -> (C.CoreExpr, E.CheckState)
elaborate_argument_equations (env, st, eqs, remaining, decl_ty, sp, origin) = {
    let (signature, st1) = equation_args((st, decl_ty, remaining, Nil))
    match signature {
        None => equation_shape_failure((st1, decl_ty, sp, origin, "equation.arity", "Equation has more parameter patterns than function arguments"))
        Some((args, result_ty, eff)) => {
            let prov = C.CoreProvenance(sp, origin)
            let domains = equation_arg_types(args)
            let scrut = match equation_arg_values((args, prov)) {
                Cons(value, Nil) => value
                values => C.CExprTuple(values, T.TyTuple(domains), prov)
            }
            let scrut_ty = C.core_expr_ty(scrut)
            let env_eff = E.env_with_row((env, eff))
            let (arms, rows, st2) = check_equation_arms((env_eff, st1, eqs, domains, scrut_ty, result_ty, origin, Nil, P.start_coverage ()))
            let st3 = P.finish_coverage((env_eff, st2, rows, scrut_ty, sp))
            let dispatch = C.CExprMatch(scrut, arms, result_ty, prov)
            (wrap_equation_args((args, dispatch, prov)), st3)
        }
    }
}

/// Checks the whole vector before selecting a curried equation clause.
pub elaborate_equations : (E.TypeEnv, E.CheckState, A.GlobalPresentation, List<R.ResolvedEquation>, T.Ty, ByteSpan) -> (C.CoreExpr, E.CheckState)
elaborate_equations (env, st, pres, eqs, decl_ty, sp) = {
    let origin = presentation_origin(pres)
    match eqs {
        Nil => equation_shape_failure((st, decl_ty, sp, origin, "type.missing-equation", "Global declaration has no defining equation"))
        Cons(eq, rest) => {
            let R.ResolvedEquation(pats, body, _) = eq
            elaborate_equation_group((env, st, pats, body, eqs, rest, decl_ty, sp, origin))
        }
    }
}

elaborate_equation_group : (E.TypeEnv, E.CheckState, List<R.ResolvedPattern>, R.ResolvedExpr, List<R.ResolvedEquation>, List<R.ResolvedEquation>, T.Ty, ByteSpan, C.CoreOrigin) -> (C.CoreExpr, E.CheckState)
elaborate_equation_group (env, st, pats, body, eqs, rest, decl_ty, sp, origin) = match pats {
    Nil => match rest {
        Nil => check_expr((env, st, body, decl_ty))
        Cons(_, _) => equation_shape_failure((st, decl_ty, sp, origin, "equation.arity", "Multiple equations require parameter patterns"))
    }
    Cons(_, remaining) => match equations_have_arity((pats, rest)) {
        true => elaborate_argument_equations((env, st, eqs, remaining, decl_ty, sp, origin))
        false => equation_shape_failure((st, decl_ty, sp, origin, "equation.arity", "Equations must have the same number of parameter patterns"))
    }
}

// --- Interface-backed effects, handlers, and fixed effectful callables (CPS lowering) ---

/// CPS elaboration context: active handler slots and common answer type.
pub type CpsCtx = CpsCtx(List<ActiveSlot>, T.Ty)

/// Instantiated fixed callable signature and slot list.
type InstFixed = InstFixed(T.Ty, T.Ty, T.EffectRowTy, List<E.FixedSlotInfo>, T.Ty, List<T.ConstraintTy>)

alloc_fresh_tv_map : (List<ID.TypeVarRecord>, E.CheckState, List<(ID.TypeVariableId, T.Ty)>) -> (List<(ID.TypeVariableId, T.Ty)>, E.CheckState)
alloc_fresh_tv_map (tvs, st, acc) = match tvs {
    Nil => (reverse(acc), st)
    Cons(tvr, rest) => {
        let ID.TypeVarRecord(tv, _, _, _) = tvr
        let (m, st1) = E.fresh_meta(st)
        alloc_fresh_tv_map((rest, st1, Cons((tv, m), acc)))
    }
}

subst_fixed_slots : (List<(ID.TypeVariableId, T.Ty)>, List<(ID.TypeVariableId, T.EffectTailTy)>, List<E.FixedSlotInfo>) -> List<E.FixedSlotInfo>
subst_fixed_slots (tmap, rmap, slots) = match slots {
    Nil => Nil
    Cons(s, rest) => {
        let E.FixedSlotInfo(eid, eargs, hty) = s
        let eargs2 = U.subst_tv_ty_list((tmap, rmap, eargs))
        let hty2 = U.subst_tv_ty((tmap, rmap, hty))
        Cons(E.FixedSlotInfo(eid, eargs2, hty2), subst_fixed_slots((tmap, rmap, rest)))
    }
}

instantiate_fixed : (E.CheckState, T.Scheme, List<E.FixedSlotInfo>, T.Ty, ByteSpan) -> (InstFixed, E.CheckState)
instantiate_fixed (st, sch, slots, ans, sp) = {
    let T.Scheme(tvs, cs, body_ty) = sch
    let (tmap, rmap, nm) = U.build_inst_maps((tvs, E.state_next_meta(st), Nil, Nil))
    let st1 = E.set_next_meta((E.require_formal_usage((st, tvs, sp)), nm))
    let inst_body = U.subst_tv_ty((tmap, rmap, body_ty))
    let inst_slots = subst_fixed_slots((tmap, rmap, slots))
    let inst_ans = U.subst_tv_ty((tmap, rmap, ans))
    let inst_cs = stamp_constraints((U.subst_tv_constraints((tmap, rmap, cs)), sp))
    match U.expose_function((E.state_subst(st1), inst_body)) {
        Some((dom, cod, row)) => (InstFixed(dom, cod, row, inst_slots, inst_ans, inst_cs), st1)
        None => (InstFixed(T.ty_unit (), inst_body, T.pure_row (), inst_slots, inst_ans, inst_cs), st1)
    }
}

probe_fixed_call_keys : E.CheckState -> (E.TypeEnv, R.ResolvedExpr, R.ResolvedExpr, Option<T.Ty>, ByteSpan) -> List<T.EffectInstanceTy>
probe_fixed_call_keys st call = {
    let (env, callee, arg, expected, sp) = call
    match probe_keys_at((U.empty_subst (), E.env_handler_hints(env), sp, Nil)) {
        Nil => discover_fixed_callee((st, env, callee, arg, expected, sp))
        hints => hints
    }
}

discover_fixed_callee : (E.CheckState, E.TypeEnv, R.ResolvedExpr, R.ResolvedExpr, Option<T.Ty>, ByteSpan) -> List<T.EffectInstanceTy>
discover_fixed_callee (st, env, callee, arg, expected, sp) = match callee {
    R.RExprRef(R.RefBinder(bid, _, _)) => match E.lookup_fixed_callable((env, bid)) {
        None => Nil
        Some((_, slots, ans)) => probe_fixed_binder_keys((st, env, bid, slots, ans, arg, expected, sp))
    }
    _ => Nil
}

probe_fixed_binder_keys : (E.CheckState, E.TypeEnv, ID.BinderId, List<E.FixedSlotInfo>, T.Ty, R.ResolvedExpr, Option<T.Ty>, ByteSpan) -> List<T.EffectInstanceTy>
probe_fixed_binder_keys (st, env, bid, slots, ans, arg, expected, sp) = match E.lookup_binder((env, bid)) {
    None => Nil
    Some(scheme) => {
        let T.Scheme(tvs, _, _) = scheme
        match tvs {
            Nil => fixed_slot_keys(slots)
            Cons(_, _) => probe_polymorphic_keys((st, env, scheme, slots, ans, arg, expected, sp))
        }
    }
}

probe_polymorphic_keys : (E.CheckState, E.TypeEnv, T.Scheme, List<E.FixedSlotInfo>, T.Ty, R.ResolvedExpr, Option<T.Ty>, ByteSpan) -> List<T.EffectInstanceTy>
probe_polymorphic_keys (st, env, scheme, slots, ans, arg, expected, sp) = {
    // Use a separate range for each occurrence. The probe never commits
    // substitutions or diagnostics to the enclosing check.
    let probe = isolated_probe((st, sp))
    let (inst, st1) = instantiate_fixed((probe, scheme, slots, ans, sp))
    let InstFixed(dom, cod, _, inst_slots, _, _) = inst
    let st2 = match expected {
        None => st1
        Some(ty) => E.unify_or_diag((st1, ty, cod, sp, "Fixed call result type"))
    }
    let st3 = match expr_has_effects((env, arg)) {
        false => {
            let (_, checked) = check_expr((env, st2, arg, dom))
            checked
        }
        true => match probe_expr_type st2 (env, arg, sp) {
            None => st2
            Some(ty) => E.unify_or_diag((st2, dom, ty, sp, "Fixed call argument type"))
        }
    }
    let improved = D.improve((env, st3))
    apply_slot_key_subst((E.state_subst(improved), fixed_slot_keys(inst_slots)))
}

isolated_probe : (E.CheckState, ByteSpan) -> E.CheckState
isolated_probe (st, sp) = {
    let ByteSpan(start, _) = sp
    E.set_next_meta((st, I.add((10000000, I.mul((10000, start))))))
}

probe_expr_type : E.CheckState -> (E.TypeEnv, R.ResolvedExpr, ByteSpan) -> Option<T.Ty>
probe_expr_type st input = {
    let (env, expr, sp) = input
    let probe = isolated_probe((st, sp))
    match expr_has_effects((env, expr)) {
        true => probe_computation_type((env, probe, expr, sp))
        false => {
            let (core, st1) = synth_expr((env, probe, expr))
            let checked = D.improve((env, st1))
            match E.state_diags(checked) {
                Nil => Some(U.apply_subst_ty((E.state_subst(checked), C.core_expr_ty(core))))
                Cons(_, _) => None
            }
        }
    }
}

probe_computation_type : (E.TypeEnv, E.CheckState, R.ResolvedExpr, ByteSpan) -> Option<T.Ty>
probe_computation_type (env, st, expr, sp) = {
    let (result, st1) = E.fresh_meta(st)
    let (answer, st2) = E.fresh_meta(st1)
    let (k_bid, st3) = E.fresh_synth_binder(st2)
    let prov = C.CoreProvenance(sp, C.OriginSynthetic)
    let k = C.CExprVal(C.CValVar(k_bid, T.ty_fun_pure((result, answer)), prov))
    // The probe has no installed slots. Keep only the inferred result shape.
    // The real lowering checks all operations, slots, and diagnostics again.
    let (_, checked) = cps_expr((env, st3, expr, result, CpsCtx(Nil, answer), k))
    let improved = D.improve((env, checked))
    match U.apply_subst_ty((E.state_subst(improved), result)) {
        T.TyError => None
        T.TyMeta(_) => None
        inferred => Some(inferred)
    }
}

probe_bind_pattern : E.CheckState -> (E.TypeEnv, R.ResolvedPattern, T.Ty, ByteSpan) -> E.TypeEnv
probe_bind_pattern st input = {
    let (env, pat, ty, sp) = input
    let (_, binds, st1) = P.check_pattern((env, isolated_probe((st, sp)), pat, ty, C.OriginLetBinding))
    match E.state_diags(st1) {
        Nil => E.env_bind_many((env, zonk_probe_bindings((E.state_subst(st1), binds))))
        Cons(_, _) => env
    }
}

zonk_probe_bindings : (U.Subst, List<(ID.BinderId, T.Scheme)>) -> List<(ID.BinderId, T.Scheme)>
zonk_probe_bindings (sub, binds) = match binds {
    Nil => Nil
    Cons(pair, rest) => {
        let (bid, scheme) = pair
        let T.Scheme(tvs, constraints, ty) = scheme
        let checked = T.Scheme(tvs, constraints, U.apply_subst_ty((sub, ty)))
        Cons((bid, checked), zonk_probe_bindings((sub, rest)))
    }
}

apply_slot_key_subst : (U.Subst, List<T.EffectInstanceTy>) -> List<T.EffectInstanceTy>
apply_slot_key_subst (sub, keys) = match keys {
    Nil => Nil
    Cons(key, rest) => {
        let T.EffectInstanceTy(eid, args) = key
        Cons(T.EffectInstanceTy(eid, U.apply_subst_ty_list((sub, args))), apply_slot_key_subst((sub, rest)))
    }
}

synth_binder_with_scheme : (E.TypeEnv, E.CheckState, ID.BinderId, T.Scheme, ByteSpan) -> (C.CoreExpr, E.CheckState)
synth_binder_with_scheme (env, st, bid, sch, sp) = match E.lookup_fixed_callable((env, bid)) {
    None => {
        let (ty, cs, st1) = E.instantiate_checked_scheme((st, sch, sp))
        let (ref, st2) = constrained_reference((env, st1, bid, stamp_constraints((cs, sp))))
        (C.CExprVal(C.CValVar(ref, ty, C.CoreProvenance(sp, C.OriginExpr))), st2)
    }
    Some((_, slots, ans)) => {
        let (InstFixed(dom, cod, row, inst_slots, inst_ans, inst_cs), st1) = instantiate_fixed((st, sch, slots, ans, sp))
        let (ref, st2) = constrained_reference((env, st1, bid, inst_cs))
        let lowered_ty = E.fixed_entry_type((inst_slots, dom, cod, inst_ans, E.fixed_residual_row((env, row))))
        (C.CExprVal(C.CValVar(ref, lowered_ty, C.CoreProvenance(sp, C.OriginExpr))), st2)
    }
}

constrained_reference : (E.TypeEnv, E.CheckState, ID.BinderId, List<T.ConstraintTy>) -> (ID.BinderId, E.CheckState)
constrained_reference (env, st, bid, cs) = match cs {
    Nil => (bid, st)
    Cons(_, _) => E.record_wanted((st, env, E.WantedBinder(bid), cs))
}

// --- Effectfulness check for lean CPS lowering ---

expr_has_effects : (E.TypeEnv, R.ResolvedExpr) -> Bool
expr_has_effects (env, expr) = match expr {
    R.RExprEffectRequest(_, _, _, _) => true
    R.RExprEffectHandler(_, _, is_cont, runner, _, _) => match is_cont {
        true => true
        false => expr_has_effects((env, runner))
    }
    R.RExprApp(callee, arg, _) => app_has_effects((env, callee, arg))
    R.RExprTuple(elems, _) => expr_list_has_effects((env, elems))
    R.RExprInfix(A.OpPipeForward, value, callee, _) => app_has_effects((env, callee, value))
    R.RExprInfix(_, l, r, _) => match expr_has_effects((env, l)) {
        true => true
        false => expr_has_effects((env, r))
    }
    R.RExprBlock(items, final_e, _) => block_has_effects((env, items, final_e))
    R.RExprMatch(scrut, arms, _) => match expr_has_effects((env, scrut)) {
        true => true
        false => match_arms_have_effects((env, arms))
    }
    R.RExprScope(_, _, body, _) => expr_has_effects((env, body))
    _ => false
}

app_has_effects : (E.TypeEnv, R.ResolvedExpr, R.ResolvedExpr) -> Bool
app_has_effects (env, callee, arg) = match callee {
    R.RExprRef(R.RefBinder(bid, _, _)) => match E.lookup_fixed_callable((env, bid)) {
        Some(_) => true
        None => expr_has_effects((env, arg))
    }
    _ => match expr_has_effects((env, callee)) {
        true => true
        false => expr_has_effects((env, arg))
    }
}

expr_list_has_effects : (E.TypeEnv, List<R.ResolvedExpr>) -> Bool
expr_list_has_effects (env, xs) = match xs {
    Nil => false
    Cons(x, rest) => match expr_has_effects((env, x)) {
        true => true
        false => expr_list_has_effects((env, rest))
    }
}

block_has_effects : (E.TypeEnv, List<R.ResolvedBlockItem>, R.ResolvedExpr) -> Bool
block_has_effects (env, items, final_e) = match items {
    Nil => expr_has_effects((env, final_e))
    Cons(item, rest) => match item {
        R.RBlockLet(pat, _, rhs, _) => match expr_has_effects((env, rhs)) {
            true => true
            false => block_has_effects((propagate_fixed_alias((env, pat, rhs)), rest, final_e))
        }
        _ => block_has_effects((env, rest, final_e))
    }
}

match_arms_have_effects : (E.TypeEnv, List<R.ResolvedMatchArm>) -> Bool
match_arms_have_effects (env, arms) = match arms {
    Nil => false
    Cons(arm, rest) => {
        let R.ResolvedMatchArm(_, body, _) = arm
        match expr_has_effects((env, body)) {
            true => true
            false => match_arms_have_effects((env, rest))
        }
    }
}

// --- Active handler slot lookup and construction ---

make_handler_pats : (List<ID.BinderId>, List<T.Ty>, C.CoreProvenance) -> List<C.CorePattern>
make_handler_pats (bids, tys, prov) = match bids {
    Nil => Nil
    Cons(b, brest) => match tys {
        Nil => Nil
        Cons(t, trest) => Cons(C.CPatVar(b, "$h", t, prov), make_handler_pats((brest, trest, prov)))
    }
}

// --- `handle (...) using (...) { body }` elaboration ---

synth_eff_handler : (E.TypeEnv, E.CheckState, List<R.ResolvedEffectInstance>, List<R.ResolvedEffectMatch>, Bool, R.ResolvedExpr, R.ResolvedExpr, ByteSpan) -> (C.CoreExpr, E.CheckState)
synth_eff_handler (env, st, sels, preds, is_cont, runner, body, sp) = {
    let (result_ty, st1) = E.fresh_meta(st)
    let (k_bid, st2) = E.fresh_synth_binder(st1)
    let prov = C.CoreProvenance(sp, C.OriginSynthetic)
    let k_val = C.CExprVal(C.CValVar(k_bid, result_ty, prov))
    let identity = C.CExprVal(C.CValLambda(k_bid, "$result", result_ty, k_val, T.ty_fun_pure((result_ty, result_ty)), prov))
    cps_eff_handler((env, st2, sels, preds, is_cont, runner, body, result_ty, CpsCtx(Nil, result_ty), identity, sp))
}

handler_callback : (U.Subst, T.Ty, Bool) -> Option<T.Ty>
handler_callback (sub, runner_ty, is_cont) = match U.expose_function((sub, runner_ty)) {
    None => None
    Some((arg, result, _)) => match is_cont {
        false => Some(arg)
        true => handler_callback((sub, result, false))
    }
}

handler_runner_row : (U.Subst, T.Ty, Bool) -> T.EffectRowTy
handler_runner_row (sub, runner_ty, is_cont) = match U.expose_function((sub, runner_ty)) {
    None => T.pure_row ()
    Some((_, result, eff)) => match is_cont {
        false => eff
        true => handler_runner_row((sub, result, false))
    }
}

handler_shares_slot : (U.Subst, T.Ty, Bool) -> Bool
handler_shares_slot (sub, runner_ty, is_cont) = match handler_callback((sub, runner_ty, is_cont)) {
    None => false
    Some(cb) => match U.expose_function((sub, cb)) {
        Some((T.TyTuple(Cons(_, Cons(_, Nil))), _, _)) => true
        _ => false
    }
}

probe_runner_shape : E.CheckState -> (E.TypeEnv, R.ResolvedExpr) -> Option<(List<T.Ty>, T.Ty)>
probe_runner_shape st input = {
    let (env, runner) = input
    let (core, st1) = synth_expr((env, st, runner))
    let sub = E.state_subst(st1)
    match handler_callback((sub, C.core_expr_ty(core), true)) {
        None => None
        Some(cb) => runner_slot_types((sub, cb))
    }
}

runner_slot_types : (U.Subst, T.Ty) -> Option<(List<T.Ty>, T.Ty)>
runner_slot_types (sub, cb) = match U.expose_function((sub, cb)) {
    None => None
    Some((dom, ans, _)) => match dom {
        T.TyTuple(params) => Some((handler_parameters(params), ans))
        _ => None
    }
}

handler_parameters : List<T.Ty> -> List<T.Ty>
handler_parameters Nil = Nil
handler_parameters (Cons(ty, rest)) = match rest {
    Nil => Nil
    Cons(_, _) => Cons(ty, handler_parameters(rest))
}

handler_body_hint : (U.Subst, T.Ty, Bool) -> Option<T.Ty>
handler_body_hint (sub, runner_ty, is_cont) = match handler_callback((sub, runner_ty, is_cont)) {
    None => None
    Some(cb) => match U.expose_function((sub, cb)) {
        Some((dom, _, _)) => continuation_parameters_hint((sub, dom))
        None => None
    }
}

continuation_parameters_hint : (U.Subst, T.Ty) -> Option<T.Ty>
continuation_parameters_hint (sub, dom) = match dom {
    T.TyTuple(params) => last_continuation_domain((sub, params))
    _ => None
}

last_continuation_domain : (U.Subst, List<T.Ty>) -> Option<T.Ty>
last_continuation_domain (sub, params) = match params {
    Nil => None
    Cons(ty, rest) => match rest {
        Nil => match U.expose_function((sub, ty)) {
            Some((dom, _, _)) => Some(dom)
            None => None
        }
        Cons(_, _) => last_continuation_domain((sub, rest))
    }
}

// --- CPS elaboration core ---

apply_k : (C.CoreExpr, C.CoreExpr, T.Ty, ByteSpan) -> C.CoreExpr
apply_k (k, arg, ans_ty, sp) = C.CExprApp(k, arg, ans_ty, C.CoreProvenance(sp, C.OriginExpr))

is_var_expr : C.CoreExpr -> Bool
is_var_expr (C.CExprVal(C.CValVar(_, _, _))) = true
is_var_expr _ = false

cps_expr : (E.TypeEnv, E.CheckState, R.ResolvedExpr, T.Ty, CpsCtx, C.CoreExpr) -> (C.CoreExpr, E.CheckState)
cps_expr (env, st, expr, exp_ty, ctx, k) = match expr {
    R.RExprEffectRequest(eff_inst, op_name, arg_opt, sp) => cps_eff_request((env, st, eff_inst, op_name, arg_opt, exp_ty, ctx, k, sp))
    R.RExprEffectHandler(sels, preds, is_cont, runner, body, sp) => cps_eff_handler((env, st, sels, preds, is_cont, runner, body, exp_ty, ctx, k, sp))
    R.RExprBlock(items, final_e, sp) => cps_block((env, st, items, final_e, exp_ty, ctx, k, sp))
    R.RExprMatch(scrut, arms, sp) => cps_match((env, st, scrut, arms, exp_ty, ctx, k, sp))
    R.RExprApp(callee, arg, sp) => cps_app((env, st, callee, arg, exp_ty, ctx, k, sp))
    R.RExprTuple(elems, sp) => cps_tuple((env, st, elems, exp_ty, ctx, k, sp))
    R.RExprInfix(op, l, r, sp) => cps_infix((env, st, op, l, r, exp_ty, ctx, k, sp))
    R.RExprScope(sid, _, body, sp) => cps_scope((env, st, sid, body, exp_ty, ctx, k, sp))
    _ => {
        let CpsCtx(_, ans_ty) = ctx
        let (ce, st1) = check_expr((env, st, expr, exp_ty))
        let sp = C.prov_span(C.core_expr_prov(ce))
        (apply_k((k, ce, ans_ty, sp)), st1)
    }
}

cps_eff_handler : (E.TypeEnv, E.CheckState, List<R.ResolvedEffectInstance>, List<R.ResolvedEffectMatch>, Bool, R.ResolvedExpr, R.ResolvedExpr, T.Ty, CpsCtx, C.CoreExpr, ByteSpan) -> (C.CoreExpr, E.CheckState)
cps_eff_handler (env, st, sels, preds, is_cont, runner, body, exp_ty, ctx, k, sp) = match expr_has_effects((env, runner)) {
    false => {
        let (c_runner, st1) = synth_expr((env, st, runner))
        lower_handler((env, st1, sels, preds, is_cont, c_runner, body, exp_ty, ctx, k, sp))
    }
    true => {
        let CpsCtx(_, ans_ty) = ctx
        let prov = C.CoreProvenance(sp, C.OriginExpr)
        let (runner_ty, st1) = E.fresh_meta(st)
        let (runner_bid, st2) = E.fresh_synth_binder(st1)
        let (k_bid, st3) = E.fresh_synth_binder(st2)
        let k_ty = T.ty_fun_pure((runner_ty, ans_ty))
        let k_var = C.CExprVal(C.CValVar(k_bid, k_ty, prov))
        let (runner_cps, st4) = cps_expr((env, st3, runner, runner_ty, ctx, k_var))
        let c_runner = C.CExprVal(C.CValVar(runner_bid, runner_ty, prov))
        let (handler, st5) = lower_handler((env, st4, sels, preds, is_cont, c_runner, body, exp_ty, ctx, k, sp))
        let k_runner = C.CExprVal(C.CValLambda(runner_bid, "$runner", runner_ty, handler, k_ty, prov))
        (C.CExprLet(C.CPatVar(k_bid, "$runner_k", k_ty, prov), k_runner, runner_cps, ans_ty, prov), st5)
    }
}

lower_handler : (E.TypeEnv, E.CheckState, List<R.ResolvedEffectInstance>, List<R.ResolvedEffectMatch>, Bool, C.CoreExpr, R.ResolvedExpr, T.Ty, CpsCtx, C.CoreExpr, ByteSpan) -> (C.CoreExpr, E.CheckState)
lower_handler (env, st, sels, preds, is_cont, c_runner, body, exp_ty, ctx, k, sp) = {
    let CpsCtx(outer_slots, outer_ans) = ctx
    let prov = C.CoreProvenance(sp, C.OriginExpr)
    let runner_ty = C.core_expr_ty(c_runner)
    let exact = exact_effect_keys(sels)
    let shared = handler_shares_slot((E.state_subst(st), runner_ty, is_cont))
    let exact_groups = match (shared, exact) {
        (true, Cons(_, _)) => Cons(exact, Nil)
        _ => singleton_groups(exact)
    }
    let (h_tys, st2) = match preds {
        Nil => fresh_handler_types((st, exact_groups))
        Cons(_, _) => fresh_handler_types((st, preds))
    }
    let (body_ty, st3) = E.fresh_meta(st2)
    let (ans_ty, st4) = E.fresh_meta(st3)
    let k_ty = T.ty_fun_pure((body_ty, ans_ty))
    let cb_dom = T.TyTuple(append((h_tys, Cons(k_ty, Nil))))
    let cb_ty = T.ty_fun_pure((cb_dom, ans_ty))
    let runner_eff = handler_runner_row((E.state_subst(st4), runner_ty, is_cont))
    let runner_tail = T.TyFun(cb_ty, outer_ans, runner_eff, Q.empty_authority ())
    let expected_runner_ty = match is_cont {
        false => T.TyFun(cb_ty, exp_ty, runner_eff, Q.empty_authority ())
        true => T.ty_fun_pure((T.ty_fun_pure((exp_ty, outer_ans)), runner_tail))
    }
    let st5a = E.unify_or_diag((st4, expected_runner_ty, runner_ty, sp, "Handler runner does not accept the selected slots and continuation"))
    let runner_eff_z = U.apply_subst_row((E.state_subst(st5a), runner_eff))
    let st5 = match is_pure_row(runner_eff_z) {
        true => st5a
        false => E.admit_call_row_or_diag((st5a, E.env_row(env), runner_eff_z, sp, "Handler runner effect row is not permitted in ambient effect row"))
    }
    let (groups, st6) = match preds {
        Nil => (exact_groups, st5)
        Cons(_, _) => {
            let allow_group = match (preds, exact) {
                (Cons(_, Nil), Cons(_, _)) => shared
                _ => false
            }
            let candidates = match exact {
                Nil => handler_requirements((env, st5, runner_ty, body, is_cont, sp))
                Cons(_, _) => exact
            }
            let discovery = note_open_predicate((st5, candidates))
            select_predicate_groups((env, discovery, preds, h_tys, candidates, ans_ty, allow_group))
        }
    }
    let st7 = match subtract_effect_keys((exact, flatten_effect_groups(groups))) {
        Nil => st6
        Cons(_, _) => E.add_diag((st6, T.diag_simple(("type.missing-handler-selection", sp, "Handler predicates do not cover the exact selectors"))))
    }
    let (h_bids, st8) = alloc_handler_binders((st7, h_tys, Nil))
    let (new_slots, st9) = bind_handler_groups((st8, groups, h_tys, h_bids, Nil, sp))
    let (p_bid, st10) = E.fresh_synth_binder(st9)
    let (k_bid, st11) = E.fresh_synth_binder(st10)
    let k_inner = C.CExprVal(C.CValVar(k_bid, k_ty, prov))
    let slots = match is_cont {
        false => new_slots
        true => append((new_slots, outer_slots))
    }
    let (c_body, st12) = cps_expr((env, st11, body, body_ty, CpsCtx(slots, ans_ty), k_inner))
    let st13 = check_handler_uses((st12, exact, h_bids, sp))
    let h_pats = make_handler_pats((h_bids, h_tys, prov))
    let pat_tuple = C.CPatTuple(append((h_pats, Cons(C.CPatVar(k_bid, "$k", k_ty, prov), Nil))), cb_dom, prov)
    let let_expr = C.CExprLet(pat_tuple, C.CExprVal(C.CValVar(p_bid, cb_dom, prov)), c_body, ans_ty, prov)
    let cb_lam = C.CExprVal(C.CValLambda(p_bid, "$h_arg", cb_dom, let_expr, cb_ty, prov))
    match is_cont {
        false => (apply_k((k, C.CExprApp(c_runner, cb_lam, exp_ty, prov), outer_ans, sp)), st13)
        true => (C.CExprApp(C.CExprApp(c_runner, k, runner_tail, prov), cb_lam, outer_ans, prov), st13)
    }
}

note_open_predicate : (E.CheckState, List<T.EffectInstanceTy>) -> E.CheckState
note_open_predicate (st, keys) = match all_known_keys(keys) {
    true => st
    false => E.add_handler_use((st, E.OpenPredicate))
}

handler_requirements : (E.TypeEnv, E.CheckState, T.Ty, R.ResolvedExpr, Bool, ByteSpan) -> List<T.EffectInstanceTy>
handler_requirements (env, st, runner_ty, body, is_cont, sp) = {
    let body_hint = handler_body_hint((E.state_subst(st), runner_ty, is_cont))
    let probe = HandlerProbe(probe_fixed_call_keys st, probe_runner_shape st, probe_expr_type st, probe_bind_pattern st)
    let initial = required_effects((probe, env, body, body_hint, Nil))
    match E.env_is_handler_probe(env) {
        true => initial
        false => match all_known_keys(initial) {
            true => initial
            false => close_predicate_probe((env, st, body, body_hint, probe, sp))
        }
    }
}

all_known_keys : List<T.EffectInstanceTy> -> Bool
all_known_keys keys = match keys {
    Nil => true
    Cons(T.EffectInstanceTy(_, args), rest) => match D.known_types(args) {
        true => all_known_keys(rest)
        false => false
    }
}

close_predicate_probe : (E.TypeEnv, E.CheckState, R.ResolvedExpr, Option<T.Ty>, HandlerProbe, ByteSpan) -> List<T.EffectInstanceTy>
close_predicate_probe (env, st, body, hint, probe, sp) = {
    let probed = probe_pending_slots((env, st, body, hint, sp))
    let uses = E.state_handler_uses(probed)
    let HandlerProbe(call_keys, runner_shape, expr_type, bind_pat) = probe
    let complete = HandlerProbe(replay_probe_call_keys (E.state_subst(probed)) uses call_keys, runner_shape, expr_type, bind_pat)
    required_effects((complete, env, body, hint, Nil))
}

probe_pending_slots : (E.TypeEnv, E.CheckState, R.ResolvedExpr, Option<T.Ty>, ByteSpan) -> E.CheckState
probe_pending_slots (env, st, body, hint, sp) = {
    // Recheck the whole body only when the isolated occurrence probes leave
    // an open key. No substitutions, slots or diagnostics escape the trial.
    let probe = isolated_probe((st, sp))
    let (result, st1) = match hint {
        Some(ty) => (ty, probe)
        None => E.fresh_meta(probe)
    }
    let (answer, st2) = E.fresh_meta(st1)
    let (k_bid, st3) = E.fresh_synth_binder(st2)
    let prov = C.CoreProvenance(sp, C.OriginSynthetic)
    let k = C.CExprVal(C.CValVar(k_bid, T.ty_fun_pure((result, answer)), prov))
    let (_, checked) = cps_expr((E.env_for_handler_probe(env), st3, body, result, CpsCtx(Nil, answer), k))
    D.improve((env, checked))
}

replay_probe_call_keys : U.Subst -> List<E.HandlerUse> -> ((E.TypeEnv, R.ResolvedExpr, R.ResolvedExpr, Option<T.Ty>, ByteSpan) -> List<T.EffectInstanceTy>) -> (E.TypeEnv, R.ResolvedExpr, R.ResolvedExpr, Option<T.Ty>, ByteSpan) -> List<T.EffectInstanceTy>
replay_probe_call_keys sub uses fallback input = {
    let (_, _, _, _, sp) = input
    match probe_keys_at((sub, uses, sp, Nil)) {
        Nil => fallback(input)
        known => known
    }
}

probe_keys_at : (U.Subst, List<E.HandlerUse>, ByteSpan, List<T.EffectInstanceTy>) -> List<T.EffectInstanceTy>
probe_keys_at (sub, uses, sp, acc) = match uses {
    Nil => acc
    Cons(event, rest) => {
        let keys = collect_probe_key((sub, event, sp, acc))
        probe_keys_at((sub, rest, sp, keys))
    }
}

collect_probe_key : (U.Subst, E.HandlerUse, ByteSpan, List<T.EffectInstanceTy>) -> List<T.EffectInstanceTy>
collect_probe_key (sub, event, sp, acc) = match event {
    E.ProbedCallKeys(location, keys) => match same_call_span((location, sp)) {
        true => append((apply_slot_key_subst((sub, keys)), acc))
        false => acc
    }
    _ => acc
}

same_call_span : (ByteSpan, ByteSpan) -> Bool
same_call_span (a, b) = {
    let ByteSpan(al, ar) = a
    let ByteSpan(bl, br) = b
    match I.equal((al, bl)) {
        true => I.equal((ar, br))
        false => false
    }
}

// --- `perform E<args>.op (payload)` CPS lowering ---

cps_eff_request : (E.TypeEnv, E.CheckState, R.ResolvedEffectInstance, String, Option<R.ResolvedExpr>, T.Ty, CpsCtx, C.CoreExpr, ByteSpan) -> (C.CoreExpr, E.CheckState)
cps_eff_request (env, st, eff_inst, op_name, arg_opt, exp_ty, ctx, k, sp) = {
    let R.ResolvedEffectInstance(eid, arg_rtys, _) = eff_inst
    let eff_args = U.resolved_list_to_ty(arg_rtys)
    let CpsCtx(slots, ans_ty) = ctx
    match E.lookup_effect_handler((env, eid)) {
        None => {
            let st1 = E.add_diag((st, T.diag_simple(("type.unknown-effect-handler", sp, "Effect has no `handler<H, A> uses I<...>` declaration"))))
            (C.CExprHole("missing_effect_handler", ans_ty, C.CoreProvenance(sp, C.OriginExpr)), st1)
        }
        Some((eff_tvs, h_tv, a_tv, backing_iid, backing_args)) => cps_eff_request_with_spec((env, E.require_index_free((st, eff_args, sp)), eid, eff_args, op_name, arg_opt, exp_ty, slots, ans_ty, eff_tvs, h_tv, a_tv, backing_iid, backing_args, k, sp))
    }
}

cps_eff_request_with_spec : (E.TypeEnv, E.CheckState, ID.EffectId, List<T.Ty>, String, Option<R.ResolvedExpr>, T.Ty, List<ActiveSlot>, T.Ty, List<ID.TypeVarRecord>, ID.TypeVarRecord, ID.TypeVarRecord, ID.InterfaceId, List<T.Ty>, C.CoreExpr, ByteSpan) -> (C.CoreExpr, E.CheckState)
cps_eff_request_with_spec (env, st, eid, eff_args, op_name, arg_opt, exp_ty, slots, ans_ty, eff_tvs, h_tv, a_tv, backing_iid, backing_args, k, sp) = match E.lookup_method_by_name((env, backing_iid, op_name)) {
    None => {
        let st1 = E.add_diag((st, T.diag_simple(("type.unknown-effect-operation", sp, "Operation is not a method on the effect's backing interface"))))
        (C.CExprHole("missing_effect_op", ans_ty, C.CoreProvenance(sp, C.OriginExpr)), st1)
    }
    Some(mi) => match lookup_active_slot((E.state_subst(st), eid, eff_args, slots)) {
        None => {
            let checked = constrain_uninstalled_reply((st, mi, eff_tvs, eff_args, h_tv, a_tv, backing_args, exp_ty, sp))
            let st1 = E.add_diag((checked, T.diag_simple(("type.unhandled-effect-request", sp, "No active handler slot matches the performed effect instance"))))
            (C.CExprHole("missing_handler_slot", ans_ty, C.CoreProvenance(sp, C.OriginExpr)), st1)
        }
        Some((slot_hty, slot_bid, sub1)) => {
            let checked = E.record_handler_use((E.set_subst((st, sub1)), slot_bid, T.EffectInstanceTy(eid, eff_args)))
            cps_eff_request_emit((env, checked, mi, eff_tvs, eff_args, h_tv, a_tv, backing_iid, backing_args, slot_hty, slot_bid, arg_opt, exp_ty, CpsCtx(slots, ans_ty), k, sp))
        }
    }
}

constrain_uninstalled_reply : (E.CheckState, E.MethodInfo, List<ID.TypeVarRecord>, List<T.Ty>, ID.TypeVarRecord, ID.TypeVarRecord, List<T.Ty>, T.Ty, ByteSpan) -> E.CheckState
constrain_uninstalled_reply (st, method, tvs, args, h, a, backing_args, expected, sp) = {
    let (hty, st1) = E.fresh_meta(st)
    let (aty, st2) = E.fresh_meta(st1)
    let iface_args = backing_interface_arguments((tvs, args, h, a, backing_args, hty, aty))
    let (_, ty, st3) = instantiate_backing_method((st2, method, iface_args, sp))
    match backing_method((E.state_subst(st3), ty)) {
        None => st3
        Some(BackingMethod(_, _, _, reply)) => match reply {
            None => st3
            Some(reply_ty) => E.unify_or_diag((st3, expected, reply_ty, sp, "Effect reply type disagrees with expected type"))
        }
    }
}

cps_eff_request_emit : (E.TypeEnv, E.CheckState, E.MethodInfo, List<ID.TypeVarRecord>, List<T.Ty>, ID.TypeVarRecord, ID.TypeVarRecord, ID.InterfaceId, List<T.Ty>, T.Ty, ID.BinderId, Option<R.ResolvedExpr>, T.Ty, CpsCtx, C.CoreExpr, ByteSpan) -> (C.CoreExpr, E.CheckState)
cps_eff_request_emit (env, st, mi, eff_tvs, eff_args, h_tv, a_tv, backing_iid, backing_args, slot_hty, slot_bid, arg_opt, exp_ty, ctx, k, sp) = {
    let CpsCtx(_, ans_ty) = ctx
    let inst_iface_args = backing_interface_arguments((eff_tvs, eff_args, h_tv, a_tv, backing_args, slot_hty, ans_ty))
    let (mid, inst_mty, st1) = instantiate_backing_method((st, mi, inst_iface_args, sp))
    let (token, st2) = E.record_wanted((st1, env, E.WantedMethod(mid), Cons(T.ConstraintTy(backing_iid, inst_iface_args, sp), Nil)))
    let payload_expr = match arg_opt {
        None => R.RExprUnit(sp)
        Some(a) => a
    }
    cps_eff_request_dispatch((env, st2, token, inst_mty, slot_hty, slot_bid, payload_expr, exp_ty, ctx, k, sp))
}

backing_interface_arguments : (List<ID.TypeVarRecord>, List<T.Ty>, ID.TypeVarRecord, ID.TypeVarRecord, List<T.Ty>, T.Ty, T.Ty) -> List<T.Ty>
backing_interface_arguments (tvs, args, h, a, backing_args, handler, answer) = {
    let ID.TypeVarRecord(hv, _, _, _) = h
    let ID.TypeVarRecord(av, _, _, _) = a
    let eff_map = Cons((hv, handler), Cons((av, answer), zip_tv_list((tvs, args))))
    U.subst_tv_ty_list((eff_map, Nil, backing_args))
}

instantiate_backing_method : (E.CheckState, E.MethodInfo, List<T.Ty>, ByteSpan) -> (ID.MethodId, T.Ty, E.CheckState)
instantiate_backing_method (st, method, iface_args, sp) = {
    let E.MethodInfo(mid, _, _, iface_tvs, meth_tvs, ty) = method
    let indexed = E.require_index_free((E.require_method_indices((st, meth_tvs)), iface_args, sp))
    let checked = E.require_formal_usage((indexed, meth_tvs, sp))
    let (meth_map, st1) = alloc_fresh_tv_map((meth_tvs, checked, Nil))
    let full_map = append((zip_tv_list((iface_tvs, iface_args)), meth_map))
    (mid, U.subst_tv_ty_with_support((E.state_subst(st1), full_map, Nil, ty)), st1)
}

cps_eff_request_dispatch : (E.TypeEnv, E.CheckState, ID.BinderId, T.Ty, T.Ty, ID.BinderId, R.ResolvedExpr, T.Ty, CpsCtx, C.CoreExpr, ByteSpan) -> (C.CoreExpr, E.CheckState)
cps_eff_request_dispatch (env, st, token, inst_mty, slot_hty, slot_bid, payload_expr, exp_ty, ctx, k, sp) = {
    let CpsCtx(_, ans_ty) = ctx
    let prov = C.CoreProvenance(sp, C.OriginExpr)
    let mref = C.CExprVal(C.CValVar(token, inst_mty, prov))
    match backing_method((E.state_subst(st), inst_mty)) {
        Some(BackingMethod(mh_ty, p_ty, ret_ty, reply)) => {
            let st1 = E.unify_or_diag((st, mh_ty, slot_hty, sp, "Effect handler type disagrees with backing interface method"))
            let st2 = E.unify_or_diag((st1, ret_ty, ans_ty, sp, "Effect answer type disagrees with backing interface method"))
            match reply {
                Some(reply_ty) => {
                    let st3 = E.unify_or_diag((st2, reply_ty, exp_ty, sp, "Effect reply type disagrees with expected type"))
                    let k_ty = T.ty_fun_pure((reply_ty, ans_ty))
                    cps_eff_request_resumable((env, st3, mref, slot_bid, slot_hty, p_ty, k_ty, payload_expr, ctx, k, sp))
                }
                None => cps_eff_request_abortive((env, st2, mref, slot_bid, slot_hty, p_ty, payload_expr, ctx, sp))
            }
        }
        None => {
            let st1 = E.add_diag((st, T.diag_simple(("type.invalid-effect-method", sp, "Backing effect method must have type `(H, Payload, Reply -> A) -> A` or `(H, Payload) -> A`"))))
            (C.CExprHole("invalid_effect_method", ans_ty, prov), st1)
        }
    }
}

cps_eff_request_resumable : (E.TypeEnv, E.CheckState, C.CoreExpr, ID.BinderId, T.Ty, T.Ty, T.Ty, R.ResolvedExpr, CpsCtx, C.CoreExpr, ByteSpan) -> (C.CoreExpr, E.CheckState)
cps_eff_request_resumable (env, st, mref, slot_bid, slot_hty, p_ty, k_ty, payload_expr, ctx, k, sp) = {
    let CpsCtx(_, ans_ty) = ctx
    let prov = C.CoreProvenance(sp, C.OriginExpr)
    let tup_ty = T.TyTuple(Cons(slot_hty, Cons(p_ty, Cons(k_ty, Nil))))
    let h_val = C.CExprVal(C.CValVar(slot_bid, slot_hty, prov))
    match expr_has_effects((env, payload_expr)) {
        false => {
            let (c_p, st1) = check_expr((env, st, payload_expr, p_ty))
            let arg_tup = C.CExprTuple(Cons(h_val, Cons(c_p, Cons(k, Nil))), tup_ty, prov)
            (C.CExprApp(mref, arg_tup, ans_ty, prov), st1)
        }
        true => {
            let (v_bid, st1) = E.fresh_synth_binder(st)
            let arg_tup = C.CExprTuple(Cons(h_val, Cons(C.CExprVal(C.CValVar(v_bid, p_ty, prov)), Cons(k, Nil))), tup_ty, prov)
            let call = C.CExprApp(mref, arg_tup, ans_ty, prov)
            let lam = C.CExprVal(C.CValLambda(v_bid, "$p", p_ty, call, T.ty_fun_pure((p_ty, ans_ty)), prov))
            cps_expr((env, st1, payload_expr, p_ty, ctx, lam))
        }
    }
}

cps_eff_request_abortive : (E.TypeEnv, E.CheckState, C.CoreExpr, ID.BinderId, T.Ty, T.Ty, R.ResolvedExpr, CpsCtx, ByteSpan) -> (C.CoreExpr, E.CheckState)
cps_eff_request_abortive (env, st, mref, slot_bid, slot_hty, p_ty, payload_expr, ctx, sp) = {
    let CpsCtx(_, ans_ty) = ctx
    let prov = C.CoreProvenance(sp, C.OriginExpr)
    let tup_ty = T.TyTuple(Cons(slot_hty, Cons(p_ty, Nil)))
    let h_val = C.CExprVal(C.CValVar(slot_bid, slot_hty, prov))
    match expr_has_effects((env, payload_expr)) {
        false => {
            let (c_p, st1) = check_expr((env, st, payload_expr, p_ty))
            let arg_tup = C.CExprTuple(Cons(h_val, Cons(c_p, Nil)), tup_ty, prov)
            (C.CExprApp(mref, arg_tup, ans_ty, prov), st1)
        }
        true => {
            let (v_bid, st1) = E.fresh_synth_binder(st)
            let arg_tup = C.CExprTuple(Cons(h_val, Cons(C.CExprVal(C.CValVar(v_bid, p_ty, prov)), Nil)), tup_ty, prov)
            let call = C.CExprApp(mref, arg_tup, ans_ty, prov)
            let lam = C.CExprVal(C.CValLambda(v_bid, "$p", p_ty, call, T.ty_fun_pure((p_ty, ans_ty)), prov))
            cps_expr((env, st1, payload_expr, p_ty, ctx, lam))
        }
    }
}

// --- CPS application & fixed effectful callable invocation ---

queue_fixed_slots : (E.CheckState, List<E.FixedSlotInfo>, List<ActiveSlot>, ByteSpan, List<C.CoreExpr>) -> (List<C.CoreExpr>, E.CheckState)
queue_fixed_slots (st, slots, active, sp, acc) = match slots {
    Nil => (reverse(acc), st)
    Cons(slot, rest) => {
        let E.FixedSlotInfo(eid, args, handler_ty) = slot
        let (placeholder, st1) = E.fresh_synth_binder(st)
        let pending = E.PendingSlot(placeholder, T.EffectInstanceTy(eid, args), handler_ty, active, sp)
        let st2 = E.add_handler_use((st1, pending))
        let expr = C.CExprVal(C.CValVar(placeholder, handler_ty, C.CoreProvenance(sp, C.OriginExpr)))
        queue_fixed_slots((st2, rest, active, sp, Cons(expr, acc)))
    }
}

cps_app : (E.TypeEnv, E.CheckState, R.ResolvedExpr, R.ResolvedExpr, T.Ty, CpsCtx, C.CoreExpr, ByteSpan) -> (C.CoreExpr, E.CheckState)
cps_app (env, st, callee, arg, exp_ty, ctx, k, sp) = match callee {
    R.RExprRef(R.RefBinder(bid, _, bsp)) => match E.lookup_fixed_callable((env, bid)) {
        Some((_, f_slots, f_ans)) => cps_fixed_call((env, st, bid, bsp, f_slots, f_ans, arg, exp_ty, ctx, k, sp))
        None => cps_ordinary_app((env, st, callee, arg, exp_ty, ctx, k, sp))
    }
    _ => cps_ordinary_app((env, st, callee, arg, exp_ty, ctx, k, sp))
}

cps_fixed_call : (E.TypeEnv, E.CheckState, ID.BinderId, ByteSpan, List<E.FixedSlotInfo>, T.Ty, R.ResolvedExpr, T.Ty, CpsCtx, C.CoreExpr, ByteSpan) -> (C.CoreExpr, E.CheckState)
cps_fixed_call (env, st, bid, bsp, f_slots, f_ans, arg, exp_ty, ctx, k, sp) = {
    let CpsCtx(_, ans_ty) = ctx
    let prov = C.CoreProvenance(sp, C.OriginExpr)
    match E.lookup_binder((env, bid)) {
        None => {
            let st1 = E.add_diag((st, T.diag_simple(("type.unbound-binder", bsp, "Fixed callable has no type scheme"))))
            (C.CExprHole("missing_fixed_callee", ans_ty, prov), st1)
        }
        Some(sch) => {
            let (InstFixed(dom, cod, row, inst_slots, inst_ans, inst_cs), st1) = instantiate_fixed((st, sch, f_slots, f_ans, bsp))
            let (ref, st2) = constrained_reference((env, st1, bid, inst_cs))
            let st3 = E.unify_or_diag((st2, exp_ty, cod, sp, "Fixed callable return type disagrees with expected type"))
            let st4 = E.unify_or_diag((st3, ans_ty, inst_ans, sp, "Fixed callable answer type disagrees with enclosing handler answer type"))
            let residual = E.fixed_residual_row((env, row))
            let st5 = match is_pure_row(residual) {
                true => st4
                false => E.admit_call_row_or_diag((st4, E.env_row(env), residual, sp, "Fixed call's direct effect row is not permitted here"))
            }
            let lowered_ty = E.fixed_entry_type((inst_slots, dom, cod, inst_ans, residual))
            let fn_ref = C.CExprVal(C.CValVar(ref, lowered_ty, C.CoreProvenance(bsp, C.OriginExpr)))
            let k_ty = T.ty_fun_pure((cod, inst_ans))
            cps_fixed_call_arg((env, st5, fn_ref, inst_slots, arg, dom, k_ty, ctx, k, sp))
        }
    }
}

slot_expr_tys : List<C.CoreExpr> -> List<T.Ty>
slot_expr_tys xs = match xs {
    Nil => Nil
    Cons(e, rest) => Cons(C.core_expr_ty(e), slot_expr_tys(rest))
}

emit_fixed_call : (E.CheckState, C.CoreExpr, List<E.FixedSlotInfo>, C.CoreExpr, T.Ty, CpsCtx, C.CoreExpr, ByteSpan) -> (C.CoreExpr, E.CheckState)
emit_fixed_call (st, fn_ref, slots, arg, k_ty, ctx, k, sp) = {
    let CpsCtx(active, ans_ty) = ctx
    // The owning source body closes its ordinary substitution before
    // selecting any fixed slots.
    let recorded = E.add_handler_use((st, E.ProbedCallKeys(sp, fixed_slot_keys(slots))))
    let (h_exprs, st1) = queue_fixed_slots((recorded, slots, active, sp, Nil))
    let prov = C.CoreProvenance(sp, C.OriginExpr)
    let tup_ty = T.TyTuple(append((slot_expr_tys(h_exprs), Cons(C.core_expr_ty(arg), Cons(k_ty, Nil)))))
    let call_tup = C.CExprTuple(append((h_exprs, Cons(arg, Cons(k, Nil)))), tup_ty, prov)
    (C.CExprApp(fn_ref, call_tup, ans_ty, prov), st1)
}

cps_fixed_call_arg : (E.TypeEnv, E.CheckState, C.CoreExpr, List<E.FixedSlotInfo>, R.ResolvedExpr, T.Ty, T.Ty, CpsCtx, C.CoreExpr, ByteSpan) -> (C.CoreExpr, E.CheckState)
cps_fixed_call_arg (env, st, fn_ref, slots, arg, dom, k_ty, ctx, k, sp) = match expr_has_effects((env, arg)) {
    false => {
        let (c_arg, st1) = check_expr((env, st, arg, dom))
        emit_fixed_call((st1, fn_ref, slots, c_arg, k_ty, ctx, k, sp))
    }
    true => {
        let CpsCtx(_, ans_ty) = ctx
        let prov = C.CoreProvenance(sp, C.OriginExpr)
        let (a_bid, st1) = E.fresh_synth_binder(st)
        let (arg_k_bid, st2) = E.fresh_synth_binder(st1)
        let arg_k_ty = T.ty_fun_pure((dom, ans_ty))
        let arg_k = C.CExprVal(C.CValVar(arg_k_bid, arg_k_ty, prov))
        let (c_arg, st3) = cps_expr((env, st2, arg, dom, ctx, arg_k))
        let a_val = C.CExprVal(C.CValVar(a_bid, dom, prov))
        let (call, st4) = emit_fixed_call((st3, fn_ref, slots, a_val, k_ty, ctx, k, sp))
        let lam = C.CExprVal(C.CValLambda(a_bid, "$a", dom, call, arg_k_ty, prov))
        (C.CExprLet(C.CPatVar(arg_k_bid, "$arg_k", arg_k_ty, prov), lam, c_arg, ans_ty, prov), st4)
    }
}

cps_ordinary_app : (E.TypeEnv, E.CheckState, R.ResolvedExpr, R.ResolvedExpr, T.Ty, CpsCtx, C.CoreExpr, ByteSpan) -> (C.CoreExpr, E.CheckState)
cps_ordinary_app (env, st, callee, arg, exp_ty, ctx, k, sp) = {
    let CpsCtx(_, ans_ty) = ctx
    let prov = C.CoreProvenance(sp, C.OriginExpr)
    match expr_has_effects((env, callee)) {
        false => match expr_has_effects((env, arg)) {
            false => {
                let (ce, st1) = check_expr((env, st, R.RExprApp(callee, arg, sp), exp_ty))
                (apply_k((k, ce, ans_ty, sp)), st1)
            }
            true => {
                let (c_callee, st1) = synth_expr((env, st, callee))
                let (dom, st2) = E.fresh_meta(st1)
                let fun_ty = T.ty_fun_pure((dom, exp_ty))
                let st3 = E.unify_or_diag((st2, C.core_expr_ty(c_callee), fun_ty, sp, "Expected a function in application"))
                let (a_bid, st4) = E.fresh_synth_binder(st3)
                let (f_bid, st5) = E.fresh_synth_binder(st4)
                let f_val = C.CExprVal(C.CValVar(f_bid, fun_ty, prov))
                let call = C.CExprApp(f_val, C.CExprVal(C.CValVar(a_bid, dom, prov)), exp_ty, prov)
                let lam = C.CExprVal(C.CValLambda(a_bid, "$a", dom, apply_k((k, call, ans_ty, sp)), T.ty_fun_pure((dom, ans_ty)), prov))
                let (body, st6) = cps_expr((env, st5, arg, dom, ctx, lam))
                (C.CExprLet(C.CPatVar(f_bid, "$f", fun_ty, prov), c_callee, body, ans_ty, prov), st6)
            }
        }
        true => {
            let (dom, st1) = E.fresh_meta(st)
            let fun_ty = T.ty_fun_pure((dom, exp_ty))
            let (f_bid, st2) = E.fresh_synth_binder(st1)
            let (a_bid, st3) = E.fresh_synth_binder(st2)
            let call = C.CExprApp(C.CExprVal(C.CValVar(f_bid, fun_ty, prov)), C.CExprVal(C.CValVar(a_bid, dom, prov)), exp_ty, prov)
            let k_arg = C.CExprVal(C.CValLambda(a_bid, "$a", dom, apply_k((k, call, ans_ty, sp)), T.ty_fun_pure((dom, ans_ty)), prov))
            let (arg_cps, st4) = cps_expr((env, st3, arg, dom, ctx, k_arg))
            let k_fn = C.CExprVal(C.CValLambda(f_bid, "$f", fun_ty, arg_cps, T.ty_fun_pure((fun_ty, ans_ty)), prov))
            cps_expr((env, st4, callee, fun_ty, ctx, k_fn))
        }
    }
}

// --- CPS blocks, matches, tuples, infix, scope ---

cps_block : (E.TypeEnv, E.CheckState, List<R.ResolvedBlockItem>, R.ResolvedExpr, T.Ty, CpsCtx, C.CoreExpr, ByteSpan) -> (C.CoreExpr, E.CheckState)
cps_block (env, st, items, final_e, exp_ty, ctx, k, sp) = match items {
    Nil => cps_expr((env, st, final_e, exp_ty, ctx, k))
    Cons(item, rest) => cps_block_item((env, st, item, rest, final_e, exp_ty, ctx, k, sp))
}

cps_block_item : (E.TypeEnv, E.CheckState, R.ResolvedBlockItem, List<R.ResolvedBlockItem>, R.ResolvedExpr, T.Ty, CpsCtx, C.CoreExpr, ByteSpan) -> (C.CoreExpr, E.CheckState)
cps_block_item (env, st, item, rest, final_e, exp_ty, ctx, k, sp) = {
    let CpsCtx(_, ans_ty) = ctx
    match item {
        R.RBlockLet(pat, ann_opt, rhs, isp) => cps_block_let((env, st, pat, ann_opt, rhs, isp, rest, final_e, exp_ty, ctx, k, sp))
        R.RBlockLetRec(recs, isp) => {
            let (env2, rec_tys, st1) = prebind_recs((env, st, recs, Nil))
            let (c_defs, st2) = check_rec_bodies((env2, st1, recs, rec_tys, Nil))
            let (c_body, st3) = cps_block((env2, st2, rest, final_e, exp_ty, ctx, k, sp))
            (C.CExprLetRec(c_defs, c_body, ans_ty, C.CoreProvenance(isp, C.OriginLetBinding)), st3)
        }
        R.RBlockNewtype(nid, cid, tvs, inner_rty, declaration) => {
            let (inner_ty, declared_st) = E.checked_resolved_ty((st, inner_rty, declaration))
            let res_ty = T.TyNominal(nid, tvs_to_ty_vars(tvs))
            let env1 = E.env_push_scope((E.env_add_nominal((env, E.NominalInfo(nid, true, tvs, Cons(cid, Nil)))), nid))
            let env2 = E.env_add_ctor((env1, E.CtorInfo(cid, nid, tvs, Some(inner_ty), res_ty)))
            let st1 = register_local_newtype((declared_st, nid, cid, tvs, inner_ty, res_ty, declaration))
            let (body, st2) = cps_block((env2, st1, rest, final_e, exp_ty, ctx, k, sp))
            let boundary = E.NominalBoundary(nid, exp_ty, E.env_bindings(env), E.env_row(env), expression_span(final_e), declaration)
            (body, E.record_nominal_boundary((st2, boundary)))
        }
        R.RBlockLexicalEvidence(eid, iface_app, methods, item_sp) => {
            let (env2, definitions, st1) = elaborate_lexical_evidence((env, st, eid, iface_app, methods, item_sp))
            let (body, st2) = cps_block((env2, st1, rest, final_e, exp_ty, ctx, k, sp))
            (bind_lexical_methods((eid, definitions, body)), st2)
        }
        R.RBlockAssume(prop, isp) => {
            let st1 = CT.check_block_assume((env, prop, isp, st))
            let (c_body, st2) = cps_block((env, st1, rest, final_e, exp_ty, ctx, k, sp))
            let assume_node = C.CExprAssume(T.ty_unit (), C.CoreProvenance(isp, C.OriginExpr))
            let wild = C.CPatWildcard(T.ty_unit (), C.CoreProvenance(isp, C.OriginSynthetic))
            (C.CExprLet(wild, assume_node, c_body, ans_ty, C.CoreProvenance(isp, C.OriginExpr)), st2)
        }
    }
}

cps_block_let : (E.TypeEnv, E.CheckState, R.ResolvedPattern, Option<R.ResolvedType>, R.ResolvedExpr, ByteSpan, List<R.ResolvedBlockItem>, R.ResolvedExpr, T.Ty, CpsCtx, C.CoreExpr, ByteSpan) -> (C.CoreExpr, E.CheckState)
cps_block_let (env, st, pat, ann_opt, rhs, isp, rest, final_e, exp_ty, ctx, k, sp) = {
    let CpsCtx(_, ans_ty) = ctx
    let prov = C.CoreProvenance(isp, C.OriginLetBinding)
    match expr_has_effects((env, rhs)) {
        false => {
            let (c_rhs, st1) = match ann_opt {
                None => synth_expr((env, st, rhs))
                Some(rty) => {
                    let (ty, checked) = E.checked_resolved_ty((st, rty, isp))
                    check_let_initializer((env, checked, rhs, ty))
                }
            }
            let rhs_ty = U.apply_subst_ty((E.state_subst(st1), C.core_expr_ty(c_rhs)))
            let (bound_ty, general, generalized_st) = generalize_let_indices((env, st, st1, pat, ann_opt, rhs, rhs_ty, isp))
            let (c_pat, binds, st2) = P.check_pattern((env, generalized_st, pat, bound_ty, C.OriginLetBinding))
            let env2 = propagate_fixed_alias((bind_generalized_indices((E.env_bind_many((env, binds)), pat, general)), pat, rhs))
            let checked = P.check_binding_coverage((env, st2, c_pat, bound_ty, isp))
            let (c_body, st3) = cps_block((env2, checked, rest, final_e, exp_ty, ctx, k, sp))
            (C.CExprLet(c_pat, c_rhs, c_body, ans_ty, prov), st3)
        }
        true => cps_effectful_let((env, st, pat, ann_opt, rhs, isp, rest, final_e, exp_ty, ctx, k, sp))
    }
}

cps_effectful_let : (E.TypeEnv, E.CheckState, R.ResolvedPattern, Option<R.ResolvedType>, R.ResolvedExpr, ByteSpan, List<R.ResolvedBlockItem>, R.ResolvedExpr, T.Ty, CpsCtx, C.CoreExpr, ByteSpan) -> (C.CoreExpr, E.CheckState)
cps_effectful_let (env, st, pat, ann_opt, rhs, isp, rest, final_e, exp_ty, ctx, k, sp) = {
    let CpsCtx(_, ans_ty) = ctx
    let prov = C.CoreProvenance(isp, C.OriginLetBinding)
    let (rhs_ty, st1) = match ann_opt {
        None => E.fresh_meta(st)
        Some(rty) => E.checked_resolved_ty((st, rty, isp))
    }
    let (k_bid, st2) = E.fresh_synth_binder(st1)
    let k_ty = T.ty_fun_pure((rhs_ty, ans_ty))
    let k_var = C.CExprVal(C.CValVar(k_bid, k_ty, prov))
    let (c_rhs, st3) = cps_expr((env, st2, rhs, rhs_ty, ctx, k_var))
    let inferred = U.apply_subst_ty((E.state_subst(st3), rhs_ty))
    let (c_pat, binds, st4) = P.check_pattern((env, st3, pat, inferred, C.OriginLetBinding))
    let env2 = E.env_bind_many((env, binds))
    let checked = P.check_binding_coverage((env, st4, c_pat, inferred, isp))
    let (c_rest, st5) = cps_block((env2, checked, rest, final_e, exp_ty, ctx, k, sp))
    let (v_bid, st6) = E.fresh_synth_binder(st5)
    let let_body = C.CExprLet(c_pat, C.CExprVal(C.CValVar(v_bid, inferred, prov)), c_rest, ans_ty, prov)
    let k_let = C.CExprVal(C.CValLambda(v_bid, "$let", inferred, let_body, k_ty, prov))
    (C.CExprLet(C.CPatVar(k_bid, "$let_k", k_ty, prov), k_let, c_rhs, ans_ty, prov), st6)
}

cps_match : (E.TypeEnv, E.CheckState, R.ResolvedExpr, List<R.ResolvedMatchArm>, T.Ty, CpsCtx, C.CoreExpr, ByteSpan) -> (C.CoreExpr, E.CheckState)
cps_match (env, st, scrut, arms, exp_ty, ctx, k, sp) = {
    let CpsCtx(_, ans_ty) = ctx
    let prov = C.CoreProvenance(sp, C.OriginMatchArm)
    match is_var_expr(k) {
        true => cps_match_with_k((env, st, scrut, arms, exp_ty, ctx, k, sp))
        false => {
            let (k_bid, st1) = E.fresh_synth_binder(st)
            let k_ty = T.ty_fun_pure((exp_ty, ans_ty))
            let k_var = C.CExprVal(C.CValVar(k_bid, k_ty, prov))
            let (body, st2) = cps_match_with_k((env, st1, scrut, arms, exp_ty, ctx, k_var, sp))
            (C.CExprLet(C.CPatVar(k_bid, "$km", k_ty, prov), k, body, ans_ty, prov), st2)
        }
    }
}

cps_match_with_k : (E.TypeEnv, E.CheckState, R.ResolvedExpr, List<R.ResolvedMatchArm>, T.Ty, CpsCtx, C.CoreExpr, ByteSpan) -> (C.CoreExpr, E.CheckState)
cps_match_with_k (env, st, scrut, arms, exp_ty, ctx, k_var, sp) = {
    let CpsCtx(_, ans_ty) = ctx
    let prov = C.CoreProvenance(sp, C.OriginMatchArm)
    match expr_has_effects((env, scrut)) {
        false => {
            let (c_scrut, st1) = synth_expr((env, st, scrut))
            let scrut_ty = U.apply_subst_ty((E.state_subst(st1), C.core_expr_ty(c_scrut)))
            let (c_arms, rows, st2) = cps_match_arms((env, st1, arms, scrut_ty, exp_ty, ctx, k_var, Nil, P.start_coverage ()))
            let st3 = P.finish_coverage((env, st2, rows, scrut_ty, sp))
            (C.CExprMatch(c_scrut, c_arms, ans_ty, prov), st3)
        }
        true => {
            let (scrut_ty, st1) = E.fresh_meta(st)
            let (scrut_k_bid, st2) = E.fresh_synth_binder(st1)
            let scrut_k_ty = T.ty_fun_pure((scrut_ty, ans_ty))
            let scrut_k = C.CExprVal(C.CValVar(scrut_k_bid, scrut_k_ty, prov))
            let (c_scrut, st3) = cps_expr((env, st2, scrut, scrut_ty, ctx, scrut_k))
            let inferred = U.apply_subst_ty((E.state_subst(st3), scrut_ty))
            let (c_arms, rows, st4) = cps_match_arms((env, st3, arms, inferred, exp_ty, ctx, k_var, Nil, P.start_coverage ()))
            let st5 = P.finish_coverage((env, st4, rows, inferred, sp))
            let (s_bid, st6) = E.fresh_synth_binder(st5)
            let m_expr = C.CExprMatch(C.CExprVal(C.CValVar(s_bid, inferred, prov)), c_arms, ans_ty, prov)
            let k_scrut = C.CExprVal(C.CValLambda(s_bid, "$s", inferred, m_expr, scrut_k_ty, prov))
            (C.CExprLet(C.CPatVar(scrut_k_bid, "$scrut_k", scrut_k_ty, prov), k_scrut, c_scrut, ans_ty, prov), st6)
        }
    }
}

cps_match_arms : (E.TypeEnv, E.CheckState, List<R.ResolvedMatchArm>, T.Ty, T.Ty, CpsCtx, C.CoreExpr, List<C.CoreMatchArm>, P.CoverageRows) -> (List<C.CoreMatchArm>, P.CoverageRows, E.CheckState)
cps_match_arms (env, st, arms, scrut_ty, exp_ty, ctx, k_var, acc_a, rows) = match arms {
    Nil => (reverse(acc_a), rows, st)
    Cons(arm, rest) => {
        let R.ResolvedMatchArm(pat, body, arm_sp) = arm
        let (c_pat, binds, st1) = P.check_pattern((env, st, pat, scrut_ty, C.OriginMatchArm))
        let env2 = E.env_bind_many((env, binds))
        let (covered, next) = P.add_coverage((env, st1, rows, c_pat, scrut_ty, arm_sp))
        match E.state_diags(covered) {
            Cons(_, _) => (reverse(acc_a), next, covered)
            Nil => {
                let (c_body, st2) = cps_expr((env2, covered, body, exp_ty, ctx, k_var))
                let c_arm = C.CoreMatchArm(c_pat, c_body, C.CoreProvenance(arm_sp, C.OriginMatchArm))
                cps_match_arms((env, st2, rest, scrut_ty, exp_ty, ctx, k_var, Cons(c_arm, acc_a), next))
            }
        }
    }
}

cps_tuple : (E.TypeEnv, E.CheckState, List<R.ResolvedExpr>, T.Ty, CpsCtx, C.CoreExpr, ByteSpan) -> (C.CoreExpr, E.CheckState)
cps_tuple (env, st, elems, exp_ty, ctx, k, sp) = {
    let CpsCtx(_, ans_ty) = ctx
    match expr_list_has_effects((env, elems)) {
        false => {
            let (ce, st1) = check_expr((env, st, R.RExprTuple(elems, sp), exp_ty))
            (apply_k((k, ce, ans_ty, sp)), st1)
        }
        true => cps_tuple_elems((env, st, elems, Nil, Nil, exp_ty, ctx, k, sp))
    }
}

cps_tuple_elems : (E.TypeEnv, E.CheckState, List<R.ResolvedExpr>, List<C.CoreExpr>, List<T.Ty>, T.Ty, CpsCtx, C.CoreExpr, ByteSpan) -> (C.CoreExpr, E.CheckState)
cps_tuple_elems (env, st, elems, acc_e, acc_t, exp_ty, ctx, k, sp) = {
    let CpsCtx(_, ans_ty) = ctx
    let prov = C.CoreProvenance(sp, C.OriginExpr)
    match elems {
        Nil => {
            let tup_ty = T.TyTuple(reverse(acc_t))
            let st1 = E.unify_or_diag((st, exp_ty, tup_ty, sp, "Tuple type disagrees with expected type"))
            let tup = C.CExprTuple(reverse(acc_e), tup_ty, prov)
            (apply_k((k, tup, ans_ty, sp)), st1)
        }
        Cons(e, rest) => {
            let (e_ty, st1) = E.fresh_meta(st)
            let (e_bid, st2) = E.fresh_synth_binder(st1)
            let e_var = C.CExprVal(C.CValVar(e_bid, e_ty, prov))
            let (inner, st3) = cps_tuple_elems((env, st2, rest, Cons(e_var, acc_e), Cons(e_ty, acc_t), exp_ty, ctx, k, sp))
            let lam = C.CExprVal(C.CValLambda(e_bid, "$t", e_ty, inner, T.ty_fun_pure((e_ty, ans_ty)), prov))
            cps_expr((env, st3, e, e_ty, ctx, lam))
        }
    }
}

cps_infix : (E.TypeEnv, E.CheckState, A.InfixOp, R.ResolvedExpr, R.ResolvedExpr, T.Ty, CpsCtx, C.CoreExpr, ByteSpan) -> (C.CoreExpr, E.CheckState)
cps_infix (env, st, op, lhs, rhs, exp_ty, ctx, k, sp) = match op {
    A.OpPipeForward => cps_app((env, st, rhs, lhs, exp_ty, ctx, k, sp))
    _ => match expr_has_effects((env, R.RExprInfix(op, lhs, rhs, sp))) {
        false => {
            let CpsCtx(_, ans_ty) = ctx
            let (ce, st1) = check_expr((env, st, R.RExprInfix(op, lhs, rhs, sp), exp_ty))
            (apply_k((k, ce, ans_ty, sp)), st1)
        }
        true => cps_strict_infix((env, st, op, lhs, rhs, exp_ty, ctx, k, sp))
    }
}

cps_strict_infix : (E.TypeEnv, E.CheckState, A.InfixOp, R.ResolvedExpr, R.ResolvedExpr, T.Ty, CpsCtx, C.CoreExpr, ByteSpan) -> (C.CoreExpr, E.CheckState)
cps_strict_infix (env, st, op, lhs, rhs, exp_ty, ctx, k, sp) = {
    let CpsCtx(_, ans_ty) = ctx
    let prov = C.CoreProvenance(sp, C.OriginExpr)
    let (operand_ty, result_ty, st1) = match op {
        A.OpEq => {
            let (ty, st1) = E.fresh_meta(st)
            (ty, T.ty_bool (), st1)
        }
        _ => (T.ty_int (), T.ty_int (), st)
    }
    let st2 = E.unify_or_diag((st1, exp_ty, result_ty, sp, "Infix result type disagrees with expected type"))
    let (l_bid, st3) = E.fresh_synth_binder(st2)
    let (r_bid, st4) = E.fresh_synth_binder(st3)
    let l_val = C.CExprVal(C.CValVar(l_bid, operand_ty, prov))
    let r_val = C.CExprVal(C.CValVar(r_bid, operand_ty, prov))
    let result = C.CExprInfix(op, l_val, r_val, result_ty, prov)
    let cont_ty = T.ty_fun_pure((operand_ty, ans_ty))
    let k_rhs = C.CExprVal(C.CValLambda(r_bid, "$rhs", operand_ty, apply_k((k, result, ans_ty, sp)), cont_ty, prov))
    let (rhs_cps, st5) = cps_expr((env, st4, rhs, operand_ty, ctx, k_rhs))
    let k_lhs = C.CExprVal(C.CValLambda(l_bid, "$lhs", operand_ty, rhs_cps, cont_ty, prov))
    cps_expr((env, st5, lhs, operand_ty, ctx, k_lhs))
}

cps_scope : (E.TypeEnv, E.CheckState, ID.NominalId, R.ResolvedExpr, T.Ty, CpsCtx, C.CoreExpr, ByteSpan) -> (C.CoreExpr, E.CheckState)
cps_scope (env, st, sid, body, exp_ty, ctx, k, sp) = {
    let st = E.set_subst((st, U.enable_qualification((E.state_subst(st), true))))
    let CpsCtx(_, ans_ty) = ctx
    let env2 = E.env_push_scope((env, sid))
    let (c_body, st1) = cps_expr((env2, st, body, exp_ty, ctx, k))
    let z_exp = U.apply_subst_ty((E.state_subst(st1), exp_ty))
    let st2 = match ty_mentions_scope((sid, z_exp)) {
        true => E.add_diag((st1, T.diag_simple(("type.scope-escape", sp, "Lexical scope cannot escape in result type"))))
        false => st1
    }
    (C.CExprScope(sid, c_body, ans_ty, C.CoreProvenance(sp, C.OriginExpr)), st2)
}

// --- Fixed effectful global equation lowering (`using (E : H, ...) answering Ans`) ---

alloc_fixed_active_slots : (List<E.FixedSlotInfo>, E.CheckState, List<ID.BinderId>, List<T.Ty>, List<ActiveSlot>) -> (List<ID.BinderId>, List<T.Ty>, List<ActiveSlot>, E.CheckState)
alloc_fixed_active_slots (slots, st, acc_b, acc_t, acc_s) = match slots {
    Nil => (reverse(acc_b), reverse(acc_t), reverse(acc_s), st)
    Cons(s, rest) => {
        let E.FixedSlotInfo(eid, eargs, hty) = s
        let (hbid, st1) = E.fresh_synth_binder(st)
        let aslot = ActiveSlot(eid, eargs, hty, hbid)
        alloc_fixed_active_slots((rest, st1, Cons(hbid, acc_b), Cons(hty, acc_t), Cons(aslot, acc_s)))
    }
}

/// Elaborates a fixed effectful global's equations into `(H_1, ..., H_n, Arg, Ret -> Ans) -> Ans`.
pub elaborate_fixed_equations : (E.TypeEnv, E.CheckState, A.GlobalPresentation, List<R.ResolvedEquation>, T.Ty, List<E.FixedSlotInfo>, T.Ty, ByteSpan) -> (C.CoreExpr, T.Ty, E.CheckState)
elaborate_fixed_equations (env, st, pres, eqs, decl_ty, slots, ans_ty, sp) = {
    let origin = presentation_origin(pres)
    let prov = C.CoreProvenance(sp, origin)
    match U.expose_function((E.state_subst(st), decl_ty)) {
        None => {
            let st1 = E.add_diag((st, T.mk_diag(("type.extra-pattern", sp, Nil, Some(decl_ty), None, "Fixed effectful callable requires a function type"))))
            (C.CExprHole("fixed_non_fun", ans_ty, prov), ans_ty, st1)
        }
        Some((dom, cod, eff)) => {
            let residual = E.fixed_residual_row((env, eff))
            let env_eff = E.env_with_row((env, residual))
            let checked_keys = check_fixed_index_slots((env, st, slots, ans_ty, sp))
            let st = check_fixed_slots((checked_keys, eff, residual, slots, sp))
            let (h_bids, h_tys, active_slots, st1) = alloc_fixed_active_slots((slots, st, Nil, Nil, Nil))
            let (p_tuple_bid, st2) = E.fresh_synth_binder(st1)
            let (arg_bid, st3) = E.fresh_synth_binder(st2)
            let (k_bid, st4) = E.fresh_synth_binder(st3)
            let k_ty = T.ty_fun_pure((cod, ans_ty))
            let k_var = C.CExprVal(C.CValVar(k_bid, k_ty, prov))
            let ctx = CpsCtx(active_slots, ans_ty)
            let (arms, rows, st5) = elaborate_fixed_eq_arms((env_eff, st4, eqs, dom, cod, ctx, k_var, origin, Nil, P.start_coverage ()))
            let st6 = P.finish_coverage((env_eff, st5, rows, dom, sp))
            let match_expr = C.CExprMatch(C.CExprVal(C.CValVar(arg_bid, dom, prov)), arms, ans_ty, prov)
            let tuple_dom = T.TyTuple(append((h_tys, Cons(dom, Cons(k_ty, Nil)))))
            let h_pats = make_handler_pats((h_bids, h_tys, prov))
            let pat_tuple = C.CPatTuple(append((h_pats, Cons(C.CPatVar(arg_bid, "$arg", dom, prov), Cons(C.CPatVar(k_bid, "$k", k_ty, prov), Nil)))), tuple_dom, prov)
            let let_expr = C.CExprLet(pat_tuple, C.CExprVal(C.CValVar(p_tuple_bid, tuple_dom, prov)), match_expr, ans_ty, prov)
            let lowered_ty = T.TyFun(tuple_dom, ans_ty, residual, Q.empty_authority ())
            let lam = C.CExprVal(C.CValLambda(p_tuple_bid, "$eff", tuple_dom, let_expr, lowered_ty, prov))
            (lam, lowered_ty, st6)
        }
    }
}

check_fixed_index_slots : (E.TypeEnv, E.CheckState, List<E.FixedSlotInfo>, T.Ty, ByteSpan) -> E.CheckState
check_fixed_index_slots (env, st, slots, answer, sp) = match slots {
    Nil => st
    Cons(slot, rest) => {
        let E.FixedSlotInfo(eid, args, handler) = slot
        let checked = match E.lookup_effect_handler((env, eid)) {
            None => E.require_index_free((st, args, sp))
            Some((params, h, a, _, backing)) => {
                let actual = backing_interface_arguments((params, args, h, a, backing, handler, answer))
                E.require_index_free((st, append((args, actual)), sp))
            }
        }
        check_fixed_index_slots((env, checked, rest, answer, sp))
    }
}

check_fixed_slots : (E.CheckState, T.EffectRowTy, T.EffectRowTy, List<E.FixedSlotInfo>, ByteSpan) -> E.CheckState
check_fixed_slots (st, source, residual, slots, sp) = {
    let T.EffectRowTy(all_keys, _) = source
    let T.EffectRowTy(direct, _) = residual
    let required = subtract_effect_keys((all_keys, direct))
    let exact = fixed_slot_keys(slots)
    let st1 = check_exact_selectors((st, exact, required, Nil, sp))
    match subtract_effect_keys((required, exact)) {
        Nil => st1
        Cons(_, _) => E.add_diag((st1, T.diag_simple(("type.missing-fixed-effect-slot", sp, "The fixed clause must supply a slot for each interface-backed requirement"))))
    }
}

elaborate_fixed_eq_arms : (E.TypeEnv, E.CheckState, List<R.ResolvedEquation>, T.Ty, T.Ty, CpsCtx, C.CoreExpr, C.CoreOrigin, List<C.CoreMatchArm>, P.CoverageRows) -> (List<C.CoreMatchArm>, P.CoverageRows, E.CheckState)
elaborate_fixed_eq_arms (env, st, eqs, dom, cod, ctx, k_var, origin, acc_a, rows) = match eqs {
    Nil => (reverse(acc_a), rows, st)
    Cons(eq, rest) => {
        let R.ResolvedEquation(pats, body, eq_sp) = eq
        match pats {
            Nil => {
                let st1 = E.add_diag((st, T.diag_simple(("type.pattern-arity", eq_sp, "Fixed effectful equation missing parameter pattern"))))
                elaborate_fixed_eq_arms((env, st1, rest, dom, cod, ctx, k_var, origin, acc_a, rows))
            }
            Cons(p0, more) => {
                let st0 = match more {
                    Nil => st
                    Cons(_, _) => E.add_diag((st, T.diag_simple(("type.pattern-arity", eq_sp, "Fixed effectful equation takes one source argument"))))
                }
                let (cp, binds, st1) = P.check_pattern((env, st0, p0, dom, origin))
                let env2 = E.env_bind_many((env, binds))
                let (covered, next) = P.add_coverage((env, st1, rows, cp, dom, eq_sp))
                continue_fixed_equation((env, env2, covered, rest, dom, cod, ctx, k_var, origin, acc_a, next, cp, eq_sp, body))
            }
        }
    }
}


continue_fixed_equation : (E.TypeEnv, E.TypeEnv, E.CheckState, List<R.ResolvedEquation>, T.Ty, T.Ty, CpsCtx, C.CoreExpr, C.CoreOrigin, List<C.CoreMatchArm>, P.CoverageRows, C.CorePattern, ByteSpan, R.ResolvedExpr) -> (List<C.CoreMatchArm>, P.CoverageRows, E.CheckState)
continue_fixed_equation (env, body_env, st, rest, dom, cod, ctx, k, origin, acc, rows, pat, sp, body) = match E.state_diags(st) {
    Cons(_, _) => (reverse(acc), rows, st)
    Nil => {
        let (c_body, checked) = cps_expr((body_env, st, body, cod, ctx, k))
        let arm = C.CoreMatchArm(pat, c_body, C.CoreProvenance(sp, origin))
        elaborate_fixed_eq_arms((env, checked, rest, dom, cod, ctx, k, origin, Cons(arm, acc), rows))
    }
}
