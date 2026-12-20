//! Dependency-ordered module checking, Core zonking, and live ModuleSummary publication (AD-0006, AD-0007).
import @builtin.integer as I
import @std.core.ord (sub_int)
import @std.core.option (Option, None, Some)
import @std.data.list (List, Nil, Cons, append, reverse)
import @stage1.source (ByteSpan)
import @stage1.surface.ast as A
import @stage1.module.header as H
import @stage1.resolve.ids as ID
import @stage1.resolve.resolved as R
import @stage1.types.ty as T
import @stage1.types.qual as Q
import @stage1.core.qualified as CQ
import @stage1.types.unify as U
import @stage1.types.env as E
import @stage1.types.determine as D
import @stage1.types.effect_handlers as EH
import @stage1.types.foreign as FR
import @stage1.types.contract as CT
import @stage1.types.elaborate as EL
import @stage1.types.effect_handlers (check_backing_methods)
import @stage1.types.solve as SV
import @stage1.core.core as C
import @stage1.core.names as N

/// Outcome of checking one resolved module.
pub type CheckOutcome =
    Checked(E.CheckedModuleExport)
    | CheckFailed(List<T.TypeDiagnostic>)

// --- Zonking: apply final substitution to every Core node ---

zonk_pat : (U.Subst, C.CorePattern) -> C.CorePattern
zonk_pat (sub, pat) = match pat {
    C.CPatWildcard(ty, p) => C.CPatWildcard(U.apply_subst_ty((sub, ty)), p)
    C.CPatBool(b, ty, p) => C.CPatBool(b, U.apply_subst_ty((sub, ty)), p)
    C.CPatUnit(ty, p) => C.CPatUnit(U.apply_subst_ty((sub, ty)), p)
    C.CPatVar(bid, name, ty, p) => C.CPatVar(bid, name, U.apply_subst_ty((sub, ty)), p)
    C.CPatConstructor(cid, ps, ty, p) => C.CPatConstructor(cid, zonk_pat_list((sub, ps)), U.apply_subst_ty((sub, ty)), p)
    C.CPatTuple(ps, ty, p) => C.CPatTuple(zonk_pat_list((sub, ps)), U.apply_subst_ty((sub, ty)), p)
}

zonk_pat_list : (U.Subst, List<C.CorePattern>) -> List<C.CorePattern>
zonk_pat_list (sub, ps) = match ps {
    Nil => Nil
    Cons(p, rest) => Cons(zonk_pat((sub, p)), zonk_pat_list((sub, rest)))
}

lookup_evidence : (ID.BinderId, List<SV.EvidenceEntry>) -> Option<SV.EvidenceEntry>
lookup_evidence (token, evs) = match evs {
    Nil => None
    Cons(ev, rest) => {
        let SV.EvidenceEntry(other, _, _) = ev
        match ID.binder_id_equal((token, other)) {
            true => Some(ev)
            false => lookup_evidence((token, rest))
        }
    }
}

type EvParam = EvParam(ID.InterfaceId, List<T.Ty>, ID.MethodId, ID.BinderId, T.Ty)

type LowerCtx = LowerCtx(E.TypeEnv, List<SV.EvidenceEntry>, List<T.ConstraintTy>, List<EvParam>, U.Subst, Option<SV.CurrentEvidence>)

ev_param_matches : (ID.InterfaceId, List<T.Ty>, ID.MethodId, EvParam) -> Bool
ev_param_matches (iid, cargs, mid, p) = {
    let EvParam(pi, pargs, pmid, _, _) = p
    match ID.method_id_equal((mid, pmid)) {
        false => false
        true => match ID.interface_id_equal((iid, pi)) {
            false => false
            true => U.ty_list_equal((cargs, pargs))
        }
    }
}

lookup_ev_param : (ID.InterfaceId, List<T.Ty>, ID.MethodId, List<EvParam>) -> Option<ID.BinderId>
lookup_ev_param (iid, cargs, mid, ps) = match ps {
    Nil => None
    Cons(p, rest) => match ev_param_matches((iid, cargs, mid, p)) {
        true => {
            let EvParam(_, _, _, pbid, _) = p
            Some(pbid)
        }
        false => lookup_ev_param((iid, cargs, mid, rest))
    }
}

wrap_arg_tys : (List<C.CoreExpr>, T.Ty) -> T.Ty
wrap_arg_tys (args, res_ty) = match args {
    Nil => res_ty
    Cons(a, rest) => T.ty_fun_pure((C.core_expr_ty(a), wrap_arg_tys((rest, res_ty))))
}

apply_args_typed : (C.CoreExpr, List<C.CoreExpr>, T.Ty, C.CoreProvenance) -> C.CoreExpr
apply_args_typed (callee, args, res_ty, prov) = match args {
    Nil => callee
    Cons(a, rest) => {
        let step_ty = wrap_arg_tys((rest, res_ty))
        apply_args_typed((C.CExprApp(callee, a, step_ty, prov), rest, res_ty, prov))
    }
}

lower_ev_term_method : (LowerCtx, SV.EvidenceTerm, ID.MethodId, T.Ty, C.CoreProvenance) -> Option<C.CoreExpr>
lower_ev_term_method (ctx, term, mid, expected_ty, prov) = {
    let LowerCtx(env, _, _, ev_params, _, _) = ctx
    match term {
        SV.EvGiven(iid, cargs) => match lookup_ev_param((iid, cargs, mid, ev_params)) {
            None => None
            Some(ev_bid) => Some(C.CExprVal(C.CValVar(ev_bid, expected_ty, prov)))
        }
        SV.EvImpl(imp_id, args, sub_pairs) => lower_ev_selection((ctx, imp_id, args, sub_pairs, mid, expected_ty, prov))
        SV.EvLexical(E.LexicalSource(_, _, methods)) => match lookup_lexical_method((mid, methods)) {
            Some(bid) => Some(C.CExprVal(C.CValVar(bid, expected_ty, prov)))
            None => None
        }
        SV.EvError => None
    }
}

lookup_lexical_method : (ID.MethodId, List<(ID.MethodId, ID.BinderId)>) -> Option<ID.BinderId>
lookup_lexical_method (mid, methods) = match methods {
    Nil => None
    Cons((other, bid), rest) => match ID.method_id_equal((mid, other)) {
        true => Some(bid)
        false => lookup_lexical_method((mid, rest))
    }
}

lower_ev_selection : (LowerCtx, ID.ImplId, List<T.Ty>, List<(T.ConstraintTy, SV.EvidenceTerm)>, ID.MethodId, T.Ty, C.CoreProvenance) -> Option<C.CoreExpr>
lower_ev_selection (ctx, imp_id, args, sub_pairs, mid, expected_ty, prov) = {
    let LowerCtx(env, _, _, _, sub, _) = ctx
    match E.lookup_impl_method((env, imp_id, mid)) {
        None => None
        Some(hidden_bid) => {
            let selected_args = U.apply_subst_ty_list((sub, args))
            let prereqs = lower_ev_pairs_methods((ctx, sub_pairs, prov))
            lower_ev_impl_occurrence((ID.ImplMethodId(imp_id, mid), hidden_bid, prereqs, selected_args, expected_ty, prov))
        }
    }
}

lower_ev_impl_occurrence : (ID.ImplMethodId, ID.BinderId, List<C.CoreExpr>, List<T.Ty>, T.Ty, C.CoreProvenance) -> Option<C.CoreExpr>
lower_ev_impl_occurrence (method, bid, prereqs, args, ty, prov) = match ty {
    T.TyEvidence(_, domain, _, method_ty) => match U.ty_list_equal((domain, args)) {
        false => None
        true => Some(C.CExprEvidence(method, apply_ev_impl((bid, prereqs, method_ty, prov)), ty, prov))
    }
    _ => Some(apply_ev_impl((bid, prereqs, ty, prov)))
}

apply_ev_impl : (ID.BinderId, List<C.CoreExpr>, T.Ty, C.CoreProvenance) -> C.CoreExpr
apply_ev_impl (bid, prereqs, method_ty, prov) = {
    let full_ty = wrap_arg_tys((prereqs, method_ty))
    apply_args_typed((C.CExprVal(C.CValVar(bid, full_ty, prov)), prereqs, method_ty, prov))
}

// Generated rigid ordinals use disjoint negative residue classes.
// Nested evidence binders use multiples of three; lexical method and
// locally generalized index binders use the other two classes.
evidence_binders : (List<ID.TypeVarRecord>, List<ID.TypeVarRecord>, List<(ID.TypeVariableId, T.Ty)>, List<(ID.TypeVariableId, T.EffectTailTy)>) -> (List<ID.TypeVarRecord>, List<(ID.TypeVariableId, T.Ty)>, List<(ID.TypeVariableId, T.EffectTailTy)>)
evidence_binders (tvs, renamed, ts, rs) = match tvs {
    Nil => (reverse(renamed), ts, rs)
    Cons(ID.TypeVarRecord(tv, name, kind, sp), rest) => {
        let ID.TypeVariableId(module_id, ordinal) = tv
        let fresh = ID.TypeVariableId(module_id, sub_int((0, I.mul((3, I.add((ordinal, 1)))))))
        let renamed2 = Cons(ID.TypeVarRecord(fresh, name, kind, sp), renamed)
        match kind {
            ID.RKindEffectRow => evidence_binders((rest, renamed2, ts, Cons((tv, T.TailRigid(fresh)), rs)))
            _ => evidence_binders((rest, renamed2, Cons((tv, T.TyVar(fresh)), ts), rs))
        }
    }
}

evidence_method_type : (U.Subst, E.MethodInfo, List<T.Ty>) -> T.Ty
evidence_method_type (sub, mi, args) = {
    let E.MethodInfo(mid, _, _, iface_tvs, method_tvs, method_ty) = mi
    let iface_subst = zip_tv_args((iface_tvs, args))
    match method_tvs {
        Nil => U.subst_tv_ty_with_support((sub, iface_subst, Nil, method_ty))
        Cons(_, _) => {
            let (binders, ts, rs) = evidence_binders((method_tvs, Nil, iface_subst, Nil))
            T.TyEvidence(mid, args, binders, U.subst_tv_ty_with_support((sub, ts, rs, method_ty)))
        }
    }
}

lower_ev_constraint_methods : (LowerCtx, T.ConstraintTy, SV.EvidenceTerm, List<E.MethodInfo>, C.CoreProvenance) -> List<C.CoreExpr>
lower_ev_constraint_methods (ctx, c, term, ms, prov) = match ms {
    Nil => Nil
    Cons(mi, rest) => {
        let T.ConstraintTy(_, cargs, _) = c
        let E.MethodInfo(mid, _, _, _, _, _) = mi
        let LowerCtx(_, _, _, _, sub, _) = ctx
        let inst_mty = evidence_method_type((sub, mi, cargs))
        let expr = match lower_ev_term_method((ctx, term, mid, inst_mty, prov)) {
            Some(e) => e
            None => C.CExprHole("missing_ev", inst_mty, prov)
        }
        Cons(expr, lower_ev_constraint_methods((ctx, c, term, rest, prov)))
    }
}

lower_ev_pairs_methods : (LowerCtx, List<(T.ConstraintTy, SV.EvidenceTerm)>, C.CoreProvenance) -> List<C.CoreExpr>
lower_ev_pairs_methods (ctx, pairs, prov) = match pairs {
    Nil => Nil
    Cons(pair, rest) => {
        let LowerCtx(env, _, _, _, _, _) = ctx
        let (c, term) = pair
        let T.ConstraintTy(iid, _, _) = c
        let ms = E.methods_for_interface((env, iid))
        let cur = lower_ev_constraint_methods((ctx, c, term, ms, prov))
        append((cur, lower_ev_pairs_methods((ctx, rest, prov))))
    }
}

lower_reference : (LowerCtx, ID.BinderId, T.Ty, C.CoreProvenance) -> C.CoreExpr
lower_reference (ctx, bid, ty, prov) = {
    let LowerCtx(_, evs, _, _, _, _) = ctx
    match lookup_evidence((bid, evs)) {
        None => C.CExprVal(C.CValVar(bid, ty, prov))
        Some(SV.EvidenceEntry(_, E.WantedMethod(mid), Cons((_, term), _))) => match lower_ev_term_method((ctx, term, mid, ty, prov)) {
            Some(expr) => expr
            None => C.CExprHole("missing_method", ty, prov)
        }
        Some(SV.EvidenceEntry(_, E.WantedBinder(original), pairs)) => {
            let ev_exprs = lower_ev_pairs_methods((ctx, pairs, prov))
            let full_ty = wrap_arg_tys((ev_exprs, ty))
            apply_args_typed((C.CExprVal(C.CValVar(original, full_ty, prov)), ev_exprs, ty, prov))
        }
        _ => C.CExprHole("missing_ev", ty, prov)
    }
}

zonk_val : (LowerCtx, C.CoreValue) -> C.CoreValue
zonk_val (ctx, v) = {
    let LowerCtx(_, _, _, _, sub, _) = ctx
    match v {
        C.CValInt(s, ty, p) => C.CValInt(s, U.apply_subst_ty((sub, ty)), p)
        C.CValFloat(s, ty, p) => C.CValFloat(s, U.apply_subst_ty((sub, ty)), p)
        C.CValString(s, ty, p) => C.CValString(s, U.apply_subst_ty((sub, ty)), p)
        C.CValBool(b, ty, p) => C.CValBool(b, U.apply_subst_ty((sub, ty)), p)
        C.CValUnit(ty, p) => C.CValUnit(U.apply_subst_ty((sub, ty)), p)
        C.CValVar(bid, ty, p) => C.CValVar(bid, U.apply_subst_ty((sub, ty)), p)
        C.CValConstructor(cid, ty, p) => C.CValConstructor(cid, U.apply_subst_ty((sub, ty)), p)
        C.CValLambda(bid, name, pty, body, lty, p) => C.CValLambda(bid, name, U.apply_subst_ty((sub, pty)), zonk_expr((ctx, body)), U.apply_subst_ty((sub, lty)), p)
    }
}

zonk_expr_list : (LowerCtx, List<C.CoreExpr>) -> List<C.CoreExpr>
zonk_expr_list (ctx, xs) = match xs {
    Nil => Nil
    Cons(x, rest) => Cons(zonk_expr((ctx, x)), zonk_expr_list((ctx, rest)))
}

zonk_arms : (LowerCtx, List<C.CoreMatchArm>) -> List<C.CoreMatchArm>
zonk_arms (ctx, xs) = {
    let LowerCtx(_, _, _, _, sub, _) = ctx
    match xs {
        Nil => Nil
        Cons(arm, rest) => {
            let C.CoreMatchArm(pat, body, p) = arm
            Cons(C.CoreMatchArm(zonk_pat((sub, pat)), zonk_expr((ctx, body)), p), zonk_arms((ctx, rest)))
        }
    }
}

zonk_recs : (LowerCtx, List<C.CoreRecDef>) -> List<C.CoreRecDef>
zonk_recs (ctx, xs) = {
    let LowerCtx(_, _, _, _, sub, _) = ctx
    match xs {
        Nil => Nil
        Cons(def, rest) => {
            let C.CoreRecDef(bid, name, ty, rhs, p) = def
            Cons(C.CoreRecDef(bid, name, U.apply_subst_ty((sub, ty)), zonk_expr((ctx, rhs)), p), zonk_recs((ctx, rest)))
        }
    }
}

zonk_op : (LowerCtx, C.CoreOpFamily) -> C.CoreOpFamily
zonk_op (ctx, op) = {
    let LowerCtx(_, _, _, _, sub, _) = ctx
    match op {
        C.OpForeignRequest(eid, args, oid, arg) => C.OpForeignRequest(eid, U.apply_subst_ty_list((sub, args)), oid, zonk_expr((ctx, arg)))
        C.OpNativeInterpret(instances, body) => {
            let T.EffectRowTy(zonked, _) = U.apply_subst_row((sub, T.EffectRowTy(instances, None)))
            C.OpNativeInterpret(zonked, zonk_expr((ctx, body)))
        }
        C.OpEffectRequest(eid, args, oid, arg_opt) => {
            let args2 = U.apply_subst_ty_list((sub, args))
            match arg_opt {
                None => C.OpEffectRequest(eid, args2, oid, None)
                Some(a) => C.OpEffectRequest(eid, args2, oid, Some(zonk_expr((ctx, a))))
            }
        }
    }
}

zonk_expr : (LowerCtx, C.CoreExpr) -> C.CoreExpr
zonk_expr (ctx, e) = {
    let LowerCtx(env, _, _, _, sub, _) = ctx
    match e {
        C.CExprVal(v) => match v {
            C.CValVar(bid, ty, p) => lower_reference((ctx, bid, U.apply_subst_ty((sub, ty)), p))
            _ => C.CExprVal(zonk_val((ctx, v)))
        }
        C.CExprTuple(xs, ty, p) => C.CExprTuple(zonk_expr_list((ctx, xs)), U.apply_subst_ty((sub, ty)), p)
        C.CExprApp(a, b, ty, p) => C.CExprApp(zonk_expr((ctx, a)), zonk_expr((ctx, b)), U.apply_subst_ty((sub, ty)), p)
        C.CExprInfix(op, a, b, ty, p) => C.CExprInfix(op, zonk_expr((ctx, a)), zonk_expr((ctx, b)), U.apply_subst_ty((sub, ty)), p)
        C.CExprLet(pat, rhs, body, ty, p) => C.CExprLet(zonk_pat((sub, pat)), zonk_expr((ctx, rhs)), zonk_expr((ctx, body)), U.apply_subst_ty((sub, ty)), p)
        C.CExprLetMethod(eid, mid, bid, bound, rhs, body, ty, p) => C.CExprLetMethod(eid, mid, bid, U.apply_subst_ty((sub, bound)), zonk_expr((ctx, rhs)), zonk_expr((ctx, body)), U.apply_subst_ty((sub, ty)), p)
        C.CExprLetRec(defs, body, ty, p) => C.CExprLetRec(zonk_recs((ctx, defs)), zonk_expr((ctx, body)), U.apply_subst_ty((sub, ty)), p)
        C.CExprMatch(s, arms, ty, p) => C.CExprMatch(zonk_expr((ctx, s)), zonk_arms((ctx, arms)), U.apply_subst_ty((sub, ty)), p)
        C.CExprScope(nid, body, ty, p) => C.CExprScope(nid, EL.wrap_scope_native((env, nid, zonk_expr((ctx, body)), p)), U.apply_subst_ty((sub, ty)), p)
        C.CExprMethodCall(mid, iid, args, ty, p) => C.CExprMethodCall(mid, iid, zonk_expr_list((ctx, args)), U.apply_subst_ty((sub, ty)), p)
        C.CExprHole(name, ty, p) => C.CExprHole(name, U.apply_subst_ty((sub, ty)), p)
        C.CExprEvidence(method, body, ty, p) => C.CExprEvidence(method, zonk_expr((ctx, body)), U.apply_subst_ty((sub, ty)), p)
        C.CExprAssume(ty, p) => C.CExprAssume(U.apply_subst_ty((sub, ty)), p)
        C.CExprOp(op, ty, p) => C.CExprOp(zonk_op((ctx, op)), U.apply_subst_ty((sub, ty)), p)
    }
}

// --- Pass 1: Collect module declarations into TypeEnv & export builders ---

tvs_to_vars : List<ID.TypeVarRecord> -> List<T.Ty>
tvs_to_vars xs = match xs {
    Nil => Nil
    Cons(r, rest) => {
        let ID.TypeVarRecord(tv, _, _, _) = r
        Cons(T.TyVar(tv), tvs_to_vars(rest))
    }
}

reqs_to_constraints : List<R.ResolvedRequirement> -> List<T.ConstraintTy>
reqs_to_constraints xs = match xs {
    Nil => Nil
    Cons(req, rest) => {
        let R.ResolvedRequirement(_, app, _) = req
        Cons(U.resolved_iface_to_constraint(app), reqs_to_constraints(rest))
    }
}

is_public : A.Visibility -> Bool
is_public A.Private = false
is_public A.Public = true
is_public A.PublicOpaque = true

is_opaque : A.Visibility -> Bool
is_opaque A.PublicOpaque = true
is_opaque _ = false

collect_ctors : (ID.NominalId, List<ID.TypeVarRecord>, T.Ty, Bool, List<R.ResolvedConstructor>, E.TypeEnv, List<ID.ConstructorId>, List<E.CtorInfo>, List<C.CoreCtorSig>, List<ID.ConstructorExport>) -> (E.TypeEnv, List<ID.ConstructorId>, List<E.CtorInfo>, List<C.CoreCtorSig>, List<ID.ConstructorExport>)
collect_ctors (nid, tvs, res_ty, export_ctors, ctors, env, cids, cinfos, csigs, cexps) = match ctors {
    Nil => (env, reverse(cids), reverse(cinfos), reverse(csigs), reverse(cexps))
    Cons(ctor, rest) => {
        let R.ResolvedConstructor(cid, cname, payload_opt, csp) = ctor
        let pty_opt = match payload_opt {
            None => None
            Some(rty) => Some(U.resolved_to_ty(rty))
        }
        let info = E.CtorInfo(cid, nid, tvs, pty_opt, res_ty)
        let sig = C.CoreCtorSig(cid, nid, pty_opt, res_ty)
        let env2 = E.env_add_ctor((env, info))
        let cexps2 = match export_ctors {
            true => Cons(ID.ConstructorExport(cname, cid, nid, true, csp), cexps)
            false => cexps
        }
        collect_ctors((nid, tvs, res_ty, export_ctors, rest, env2, Cons(cid, cids), Cons(info, cinfos), Cons(sig, csigs), cexps2))
    }
}

collect_methods : (ID.InterfaceId, List<ID.TypeVarRecord>, Bool, List<R.ResolvedMethod>, E.TypeEnv, List<E.MethodInfo>, List<ID.MethodExport>) -> (E.TypeEnv, List<E.MethodInfo>, List<ID.MethodExport>)
collect_methods (iid, iface_tvs, pub_flag, ms, env, minfos, mexps) = match ms {
    Nil => (env, reverse(minfos), reverse(mexps))
    Cons(m, rest) => {
        let R.ResolvedMethod(mid, mname, mtvs, mrty, msp) = m
        let mty = U.form_authority_type((append((iface_tvs, mtvs)), U.resolved_to_ty(mrty)))
        let info = E.MethodInfo(mid, iid, mname, iface_tvs, mtvs, mty)
        let env2 = E.env_add_method((env, info))
        let mexps2 = match pub_flag {
            true => Cons(ID.MethodExport(mname, mid, iid, msp), mexps)
            false => mexps
        }
        collect_methods((iid, iface_tvs, pub_flag, rest, env2, Cons(info, minfos), mexps2))
    }
}

type ExportAcc = ExportAcc(
    List<E.NominalInfo>,
    List<E.CtorInfo>,
    List<E.MethodInfo>,
    List<E.ImplInfo>,
    List<(ID.BinderId, T.Scheme)>,
    List<C.CoreCtorSig>,
    List<ID.NominalExport>,
    List<ID.ConstructorExport>,
    List<ID.InterfaceExport>,
    List<ID.MethodExport>,
    List<ID.EffectExport>,
    List<ID.GlobalExport>,
    List<ID.LawExport>
)

empty_export_acc : Unit -> ExportAcc
empty_export_acc () = ExportAcc(Nil, Nil, Nil, Nil, Nil, Nil, Nil, Nil, Nil, Nil, Nil, Nil, Nil)

find_impl_rank : (ID.ImplId, List<ID.ImplFact>) -> (Int, Int, Int)
find_impl_rank (iid, facts) = match facts {
    Nil => (1, 1, 1)
    Cons(f, rest) => {
        let ID.ImplFact(other, _, _, h, r, o) = f
        match ID.impl_id_equal((iid, other)) {
            true => (h, r, o)
            false => find_impl_rank((iid, rest))
        }
    }
}

collect_impl_method_binds : List<R.ResolvedImplMethod> -> List<(ID.MethodId, ID.BinderId)>
collect_impl_method_binds ms = match ms {
    Nil => Nil
    Cons(m, rest) => {
        let R.ResolvedImplMethod(_, mid, hidden_bid, _, _) = m
        Cons((mid, hidden_bid), collect_impl_method_binds(rest))
    }
}

collect_decls : (List<R.ResolvedDecl>, List<ID.ImplFact>, E.TypeEnv, ExportAcc) -> (E.TypeEnv, ExportAcc)
collect_decls (decls, eff_impls, env, acc) = match decls {
    Nil => (env, acc)
    Cons(d, rest) => {
        let (env2, acc2) = collect_one_decl((d, eff_impls, env, acc))
        collect_decls((rest, eff_impls, env2, acc2))
    }
}

collect_one_decl : (R.ResolvedDecl, List<ID.ImplFact>, E.TypeEnv, ExportAcc) -> (E.TypeEnv, ExportAcc)
collect_one_decl (decl, eff_impls, env, acc) = {
    let ExportAcc(ns, cs, ms, imps, bs, csigs, nexp, cexp, iexp, mexp, eexp, gexp, lexp) = acc
    match decl {
        R.RDeclType(vis, _, nid, name, tvs, ctors, sp) => {
            let res_ty = T.TyNominal(nid, tvs_to_vars(tvs))
            let pub_f = is_public(vis)
            let opq_f = is_opaque(vis)
            let exp_ctors = match pub_f {
                true => match opq_f {
                    true => false
                    false => true
                }
                false => false
            }
            let (env1, cids, new_ci, new_sigs, new_cexp) = collect_ctors((nid, tvs, res_ty, exp_ctors, ctors, env, Nil, Nil, Nil, Nil))
            let ni = E.NominalInfo(nid, false, tvs, cids)
            let env2 = E.env_add_nominal((env1, ni))
            let nexp2 = match pub_f {
                true => Cons(ID.NominalExport(name, nid, opq_f, tvs, new_cexp, ID.OrdinaryNominal, sp), nexp)
                false => nexp
            }
            let ns2 = match pub_f {
                true => Cons(ni, ns)
                false => ns
            }
            let cs2 = match exp_ctors {
                true => append((new_ci, cs))
                false => cs
            }
            let acc2 = ExportAcc(ns2, cs2, ms, imps, bs, append((new_sigs, csigs)), nexp2, append((new_cexp, cexp)), iexp, mexp, eexp, gexp, lexp)
            (env2, acc2)
        }
        R.RDeclNewtype(vis, _, nid, cid, name, tvs, inner_rty, sp) => {
            let res_ty = T.TyNominal(nid, tvs_to_vars(tvs))
            let inner_ty = U.resolved_to_ty(inner_rty)
            let ni = E.NominalInfo(nid, true, tvs, Cons(cid, Nil))
            let ci = E.CtorInfo(cid, nid, tvs, Some(inner_ty), res_ty)
            let sig = C.CoreCtorSig(cid, nid, Some(inner_ty), res_ty)
            let env1 = E.env_add_ctor((E.env_add_nominal((env, ni)), ci))
            let pub_f = is_public(vis)
            let opq_f = is_opaque(vis)
            let exp_c = match pub_f {
                true => match opq_f {
                    true => false
                    false => true
                }
                false => false
            }
            let new_cexp = match exp_c {
                true => Cons(ID.ConstructorExport(name, cid, nid, true, sp), Nil)
                false => Nil
            }
            let nexp2 = match pub_f {
                true => Cons(ID.NominalExport(name, nid, opq_f, tvs, new_cexp, ID.OrdinaryNominal, sp), nexp)
                false => nexp
            }
            let ns2 = match pub_f {
                true => Cons(ni, ns)
                false => ns
            }
            let cs2 = match exp_c {
                true => Cons(ci, cs)
                false => cs
            }
            let acc2 = ExportAcc(ns2, cs2, ms, imps, bs, Cons(sig, csigs), nexp2, append((new_cexp, cexp)), iexp, mexp, eexp, gexp, lexp)
            (env1, acc2)
        }
        R.RDeclInterface(vis, iid, name, tvs, _, _, methods, sp) => {
            let pub_f = is_public(vis)
            let (env1, new_mi, new_mexp) = collect_methods((iid, tvs, pub_f, methods, env, Nil, Nil))
            let iexp2 = match pub_f {
                true => Cons(ID.InterfaceExport(name, iid, tvs, new_mexp, sp), iexp)
                false => iexp
            }
            let ms2 = match pub_f {
                true => append((new_mi, ms))
                false => ms
            }
            let acc2 = ExportAcc(ns, cs, ms2, imps, bs, csigs, nexp, cexp, iexp2, append((new_mexp, mexp)), eexp, gexp, lexp)
            (env1, acc2)
        }
        R.RDeclEffect(vis, eid, name, tvs, _, sp) => {
            let eexp2 = match is_public(vis) {
                true => Cons(ID.EffectExport(name, eid, tvs, Nil, sp), eexp)
                false => eexp
            }
            let acc2 = ExportAcc(ns, cs, ms, imps, bs, csigs, nexp, cexp, iexp, mexp, eexp2, gexp, lexp)
            (env, acc2)
        }
        R.RDeclImpl(vis, imp_id, tvs, app, reqs, methods, _, _) => {
            let R.ResolvedInterfaceApp(iid, arg_rtys, _) = app
            let args = U.resolved_list_to_ty(arg_rtys)
            let rcs = reqs_to_constraints(reqs)
            let (h, r, o) = find_impl_rank((imp_id, eff_impls))
            let mbinds = collect_impl_method_binds(methods)
            let ii = E.ImplInfo(imp_id, iid, tvs, args, rcs, h, r, o, mbinds)
            let env1 = E.env_add_impl((env, ii))
            let imps2 = match is_public(vis) {
                true => Cons(ii, imps)
                false => imps
            }
            let acc2 = ExportAcc(ns, cs, ms, imps2, bs, csigs, nexp, cexp, iexp, mexp, eexp, gexp, lexp)
            (env1, acc2)
        }
        R.RDeclGlobal(vis, _, bid, name, tvs, rty, reqs, _, _, _, sp) => {
            let (qual_cs, declared_ty) = U.split_resolved_qualified(rty)
            let all_cs = append((qual_cs, reqs_to_constraints(reqs)))
            let body_ty = U.form_scheme_authority((tvs, all_cs, declared_ty))
            let sch = T.Scheme(tvs, all_cs, body_ty)
            let env1 = E.env_bind((env, bid, sch))
            let pub_f = is_public(vis)
            let bs2 = match pub_f {
                true => Cons((bid, sch), bs)
                false => bs
            }
            let gexp2 = match pub_f {
                true => Cons(ID.GlobalExport(name, bid, sp), gexp)
                false => gexp
            }
            let acc2 = ExportAcc(ns, cs, ms, imps, bs2, csigs, nexp, cexp, iexp, mexp, eexp, gexp2, lexp)
            (env1, acc2)
        }
        R.RDeclForeignLibrary(vis, _, _, syms, _) => collect_foreign_library_exports((is_public(vis), syms, env, acc))
        R.RDeclForeignAbstract(vis, _, nid, name, tvs, _, sp) => {
            let ni = E.NominalInfo(nid, false, tvs, Nil)
            let env1 = E.env_add_nominal((env, ni))
            let pub_f = is_public(vis)
            let nexp2 = match pub_f {
                true => Cons(ID.NominalExport(name, nid, true, tvs, Nil, ID.OrdinaryNominal, sp), nexp)
                false => nexp
            }
            let ns2 = match pub_f {
                true => Cons(ni, ns)
                false => ns
            }
            let acc2 = ExportAcc(ns2, cs, ms, imps, bs, csigs, nexp2, cexp, iexp, mexp, eexp, gexp, lexp)
            (env1, acc2)
        }
        R.RDeclIndex(vis, nid, name, is_event, sp) => {
            let ni = E.NominalInfo(nid, false, Nil, Nil)
            let env1 = E.env_add_nominal((env, ni))
            let pub_f = is_public(vis)
            let nexp2 = match pub_f {
                true => Cons(ID.NominalExport(name, nid, true, Nil, Nil, match is_event {
                    true => ID.EventNominal
                    false => ID.UnitNominal
                    }, sp), nexp)
                false => nexp
            }
            let acc2 = ExportAcc(ns, cs, ms, imps, bs, csigs, nexp2, cexp, iexp, mexp, eexp, gexp, lexp)
            (env1, acc2)
        }
        R.RDeclLaw(vis, lid, name, _, _, _, sp) => {
            let lexp2 = match is_public(vis) {
                true => Cons(ID.LawExport(name, lid, sp), lexp)
                false => lexp
            }
            let acc2 = ExportAcc(ns, cs, ms, imps, bs, csigs, nexp, cexp, iexp, mexp, eexp, gexp, lexp2)
            (env, acc2)
        }
        R.RDeclLawProof(_, _, _, _, _, _) => (env, acc)
        R.RDeclReexport(rn, rc, ri, rm, re, rg) => {
            let acc2 = ExportAcc(ns, cs, ms, imps, bs, csigs, append((rn, nexp)), append((rc, cexp)), append((ri, iexp)), append((rm, mexp)), append((re, eexp)), append((rg, gexp)), lexp)
            (env, acc2)
        }
        R.RDeclOther(_) => (env, acc)
    }
}

collect_foreign_library_exports : (Bool, List<R.ResolvedForeignSymbol>, E.TypeEnv, ExportAcc) -> (E.TypeEnv, ExportAcc)
collect_foreign_library_exports (pub_f, syms, env, acc) = match syms {
    Nil => (env, acc)
    Cons(sym, rest) => {
        let R.ResolvedForeignSymbol(eid, sym_name, tvs, rty, _, callable_opt, sym_sp) = sym
        let ExportAcc(ns, cs, ms, imps, bs, csigs, nexp, cexp, iexp, mexp, eexp, gexp, lexp) = acc
        let eexp2 = match pub_f {
            true => Cons(ID.EffectExport(sym_name, eid, tvs, Cons(ID.OperationExport("call", ID.OperationId(eid, 0), eid, sym_sp), Nil), sym_sp), eexp)
            false => eexp
        }
        let (env1, bs2, gexp2) = bind_foreign_callable((pub_f, eid, tvs, rty, callable_opt, sym_sp, env, bs, gexp))
        let acc2 = ExportAcc(ns, cs, ms, imps, bs2, csigs, nexp, cexp, iexp, mexp, eexp2, gexp2, lexp)
        collect_foreign_library_exports((pub_f, rest, env1, acc2))
    }
}

bind_foreign_callable : (Bool, ID.EffectId, List<ID.TypeVarRecord>, R.ResolvedType, Option<(ID.BinderId, String)>, ByteSpan, E.TypeEnv, List<(ID.BinderId, T.Scheme)>, List<ID.GlobalExport>) -> (E.TypeEnv, List<(ID.BinderId, T.Scheme)>, List<ID.GlobalExport>)
bind_foreign_callable (pub_f, eid, tvs, rty, callable_opt, sym_sp, env, bs, gexp) = match callable_opt {
    None => (env, bs, gexp)
    Some((bid, cname)) => {
        let (sch, _, _, _) = FR.symbol_callable_scheme((eid, tvs, rty))
        let env1 = E.env_bind((env, bid, sch))
        match pub_f {
            true => (env1, Cons((bid, sch), bs), Cons(ID.GlobalExport(cname, bid, sym_sp), gexp))
            false => (env1, bs, gexp)
        }
    }
}

// --- Pass 2: Elaborate global & impl method bodies ---

clear_wanted : E.CheckState -> E.CheckState
clear_wanted st = {
    let E.CheckState(mid, sub, nm, nb, _, ds, ua, effects) = st
    let (native, _, ctors, _) = effects
    E.CheckState(mid, sub, nm, nb, Nil, ds, ua, (native, Nil, ctors, Nil))
}

close_wanted : (E.TypeEnv, E.CheckState, List<T.ConstraintTy>, Option<SV.CurrentEvidence>) -> (E.CheckState, List<SV.EvidenceEntry>)
close_wanted (env, st, givens, current) = match E.state_diags(st) {
    Nil => {
        let (checked, _) = E.close_index_restrictions(st)
        match E.state_diags(checked) {
            Nil => SV.solve_constraints_in_scope((env, checked, givens, current, E.state_wanted(checked)))
            Cons(_, _) => (checked, Nil)
        }
    }
    Cons(_, _) => (st, Nil)
}

alloc_ev_params_for_methods : (ID.InterfaceId, List<T.Ty>, List<E.MethodInfo>, E.CheckState, List<EvParam>) -> (List<EvParam>, E.CheckState)
alloc_ev_params_for_methods (iid, cargs, ms, st, acc) = match ms {
    Nil => (reverse(acc), st)
    Cons(mi, rest) => {
        let E.MethodInfo(mid, _, _, _, _, _) = mi
        let inst_mty = evidence_method_type((E.state_subst(st), mi, cargs))
        let (ev_bid, st1) = E.fresh_synth_binder(st)
        alloc_ev_params_for_methods((iid, cargs, rest, st1, Cons(EvParam(iid, cargs, mid, ev_bid, inst_mty), acc)))
    }
}

alloc_ev_params_for_constraints : (E.TypeEnv, List<T.ConstraintTy>, E.CheckState) -> (List<EvParam>, E.CheckState)
alloc_ev_params_for_constraints (env, cs, st) = match cs {
    Nil => (Nil, st)
    Cons(c, rest) => {
        let T.ConstraintTy(iid, cargs, _) = c
        let ms = E.methods_for_interface((env, iid))
        let (cur, st1) = alloc_ev_params_for_methods((iid, cargs, ms, st, Nil))
        let (more, st2) = alloc_ev_params_for_constraints((env, rest, st1))
        (append((cur, more)), st2)
    }
}

wrap_ev_lambdas : (List<EvParam>, C.CoreExpr, T.Ty, C.CoreProvenance) -> (C.CoreExpr, T.Ty)
wrap_ev_lambdas (ps, body, body_ty, prov) = match ps {
    Nil => (body, body_ty)
    Cons(p, rest) => {
        let EvParam(_, _, _, ev_bid, ev_ty) = p
        let (inner_expr, inner_ty) = wrap_ev_lambdas((rest, body, body_ty, prov))
        let lam_ty = T.ty_fun_pure((ev_ty, inner_ty))
        (C.CExprVal(C.CValLambda(ev_bid, "$ev", ev_ty, inner_expr, lam_ty, prov)), lam_ty)
    }
}

elaborate_decls : (E.TypeEnv, E.CheckState, List<ID.NominalId>, List<R.ResolvedDecl>, List<C.CoreGlobal>) -> (List<C.CoreGlobal>, E.CheckState)
elaborate_decls (env, st, fa_ids, decls, acc_g) = match decls {
    Nil => (reverse(acc_g), st)
    Cons(d, rest) => match d {
        R.RDeclGlobal(_, pres, bid, name, tvs, rty, reqs, fixed_opt, _, eqs, sp) => {
            let (qual_cs, declared_ty) = U.split_resolved_qualified(rty)
            let givens = append((qual_cs, reqs_to_constraints(reqs)))
            let body_ty = U.form_scheme_authority((tvs, givens, declared_ty))
            let st0 = clear_wanted(st)
            let expanded_givens = SV.expand_constraints((env, U.empty_subst (), givens))
            let body_env = E.env_with_evidence_scope((env, expanded_givens, None))
            let (raw_body, core_body_ty, st1) = elaborate_global_body((body_env, st0, pres, fixed_opt, eqs, body_ty, sp))
            let (slot_body, closed) = EH.close_slots((D.close((body_env, E.discharge_indices(st1))), raw_body))
            let (st2, evs) = close_wanted((env, closed, givens, None))
            let (ev_params, st3) = alloc_ev_params_for_constraints((env, expanded_givens, EL.check_nominal_boundaries(st2)))
            let ctx = LowerCtx(env, evs, expanded_givens, ev_params, E.state_subst(st3), None)
            let z_body = zonk_expr((ctx, slot_body))
            let origin = match pres {
                A.EquationalPresentation => C.OriginEquationalClause
                A.InlineOperationalPresentation => C.OriginInlineOperational
            }
            let prov = C.CoreProvenance(sp, origin)
            let (wrapped_body, wrapped_ty) = wrap_ev_lambdas((ev_params, z_body, core_body_ty, prov))
            let cg = C.CoreGlobal(bid, name, T.Scheme(tvs, Nil, wrapped_ty), wrapped_body, E.state_uses_assume(st3), prov)
            elaborate_decls((env, st3, fa_ids, rest, Cons(cg, acc_g)))
        }
        R.RDeclImpl(_, impl_id, impl_tvs, app, reqs, methods, _, _) => {
            let head_constraint = U.resolved_iface_to_constraint(app)
            let givens = reqs_to_constraints(reqs)
            let (acc_g2, st1) = elaborate_impl_methods((env, st, impl_tvs, impl_id, head_constraint, givens, methods, acc_g))
            elaborate_decls((env, st1, fa_ids, rest, acc_g2))
        }
        R.RDeclForeignLibrary(_, _, profiles, syms, sp) => {
            let (acc_g2, st1) = FR.elaborate_foreign_library((st, profiles, syms, fa_ids, sp, acc_g))
            elaborate_decls((env, st1, fa_ids, rest, acc_g2))
        }
        R.RDeclForeignAbstract(_, _, _, _, _, _, _) => {
            elaborate_decls((env, st, fa_ids, rest, acc_g))
        }
        _ => elaborate_decls((env, st, fa_ids, rest, acc_g))
    }
}

zip_tv_args : (List<ID.TypeVarRecord>, List<T.Ty>) -> List<(ID.TypeVariableId, T.Ty)>
zip_tv_args (tvs, args) = match tvs {
    Nil => Nil
    Cons(tvr, tr) => match args {
        Nil => Nil
        Cons(a, ar) => {
            let ID.TypeVarRecord(tv, _, _, _) = tvr
            Cons((tv, a), zip_tv_args((tr, ar)))
        }
    }
}

elaborate_impl_methods : (E.TypeEnv, E.CheckState, List<ID.TypeVarRecord>, ID.ImplId, T.ConstraintTy, List<T.ConstraintTy>, List<R.ResolvedImplMethod>, List<C.CoreGlobal>) -> (List<C.CoreGlobal>, E.CheckState)
elaborate_impl_methods (env, st, impl_tvs, impl_id, head_constraint, givens, ms, acc_g) = match ms {
    Nil => (acc_g, st)
    Cons(m, rest) => {
        let R.ResolvedImplMethod(method_id, mid, hidden_bid, eqs, sp) = m
        let T.ConstraintTy(_, head_args, _) = head_constraint
        let (mty, meth_tvs) = match E.lookup_method((env, mid)) {
            None => (T.TyError, Nil)
            Some(mi) => {
                let E.MethodInfo(_, _, _, iface_tvs, mtvs, ty) = mi
                (U.subst_tv_ty_with_support((E.state_subst(st), zip_tv_args((iface_tvs, head_args)), Nil, ty)), mtvs)
            }
        }
        let st0 = clear_wanted(st)
        let expanded_givens = SV.expand_constraints((env, U.empty_subst (), givens))
        let body_env = E.env_with_evidence_scope((env, expanded_givens, Some(head_constraint)))
        let (raw_body, _, st1) = elaborate_global_body((body_env, st0, A.EquationalPresentation, None, eqs, mty, sp))
        let (slot_body, closed) = EH.close_slots((D.close((body_env, E.discharge_indices(st1))), raw_body))
        let current = Some(SV.CurrentEvidence(impl_id, head_constraint))
        let (st2, evs) = close_wanted((env, closed, givens, current))
        let (ev_params, st3) = alloc_ev_params_for_constraints((env, expanded_givens, EL.check_nominal_boundaries(st2)))
        let ctx = LowerCtx(env, evs, expanded_givens, ev_params, E.state_subst(st3), current)
        let z_body = zonk_expr((ctx, slot_body))
        let prov = C.CoreProvenance(sp, C.OriginEquationalClause)
        let (wrapped_body, wrapped_mty) = wrap_ev_lambdas((ev_params, z_body, mty, prov))
        let all_tvs = append((impl_tvs, meth_tvs))
        let cg = C.CoreGlobal(hidden_bid, "_impl_method", T.Scheme(all_tvs, Nil, wrapped_mty), wrapped_body, E.state_uses_assume(st3), prov)
        elaborate_impl_methods((env, st3, impl_tvs, impl_id, head_constraint, givens, rest, Cons(C.CoreImplementationMethod(method_id, cg), acc_g)))
    }
}

add_implies_apps : (ID.InterfaceId, List<ID.TypeVarRecord>, Bool, List<R.ResolvedInterfaceApp>, E.TypeEnv, List<E.InterfaceRule>) -> (E.TypeEnv, List<E.InterfaceRule>)
add_implies_apps (iid, tvs, pub_f, apps, env, acc) = match apps {
    Nil => (env, acc)
    Cons(app, rest) => {
        let info = E.ImpliesInfo(iid, tvs, U.resolved_iface_to_constraint(app))
        let env1 = E.env_add_interface_rule((env, info))
        let acc1 = match pub_f {
            true => Cons(info, acc)
            false => acc
        }
        add_implies_apps((iid, tvs, pub_f, rest, env1, acc1))
    }
}

add_determination : (ID.InterfaceId, Option<List<Bool>>, Bool, E.TypeEnv, List<E.InterfaceRule>) -> (E.TypeEnv, List<E.InterfaceRule>)
add_determination (iid, determination, is_pub, env, acc) = match determination {
    None => (env, acc)
    Some(mask) => {
        let rule = E.Determines(iid, mask)
        let published = match is_pub {
            true => Cons(rule, acc)
            false => acc
        }
        (E.env_add_interface_rule((env, rule)), published)
    }
}

collect_interface_rules : (List<R.ResolvedDecl>, E.TypeEnv, List<E.InterfaceRule>) -> (E.TypeEnv, List<E.InterfaceRule>)
collect_interface_rules (decls, env, acc) = match decls {
    Nil => (env, reverse(acc))
    Cons(d, rest) => match d {
        R.RDeclInterface(vis, iid, _, tvs, determination, implies_apps, _, _) => {
            let is_pub = is_public(vis)
            let (env1, acc1) = add_implies_apps((iid, tvs, is_pub, implies_apps, env, acc))
            let (env2, acc2) = add_determination((iid, determination, is_pub, env1, acc1))
            collect_interface_rules((rest, env2, acc2))
        }
        _ => collect_interface_rules((rest, env, acc))
    }
}

/// Extracts body-free `ModuleSummary` views from checked dependency exports for `@stage1.resolve.resolve`.
pub extract_summaries : List<E.CheckedModuleExport> -> List<ID.ModuleSummary>
extract_summaries exps = match exps {
    Nil => Nil
    Cons(e, rest) => {
        let E.CheckedModuleExport(_, sum, _, _, _, _, _, _, _, _, _) = e
        Cons(sum, extract_summaries(rest))
    }
}

/// Extracts lowered Core module fragments from checked exports for `@stage1.core.link`.
pub extract_fragments : List<E.CheckedModuleExport> -> List<C.CoreModuleFragment>
extract_fragments exps = match exps {
    Nil => Nil
    Cons(e, rest) => {
        let E.CheckedModuleExport(_, _, _, _, _, _, _, _, _, frag, _) = e
        Cons(frag, extract_fragments(rest))
    }
}

resolved_fixed_slots_to_info : List<R.ResolvedFixedEffectSlot> -> List<E.FixedSlotInfo>
resolved_fixed_slots_to_info xs = match xs {
    Nil => Nil
    Cons(s, rest) => {
        let R.ResolvedFixedEffectSlot(rinst, rhty, _) = s
        let R.ResolvedEffectInstance(eid, arg_rtys, _) = rinst
        Cons(E.FixedSlotInfo(eid, U.resolved_list_to_ty(arg_rtys), U.resolved_to_ty(rhty)), resolved_fixed_slots_to_info(rest))
    }
}

elaborate_global_body : (E.TypeEnv, E.CheckState, A.GlobalPresentation, Option<R.ResolvedFixedEffectContract>, List<R.ResolvedEquation>, T.Ty, ByteSpan) -> (C.CoreExpr, T.Ty, E.CheckState)
elaborate_global_body (env, st, pres, fixed, eqs, ty, sp) = {
    let (body, inferred, checked) = elaborate_global_body_once((env, st, pres, fixed, eqs, ty, sp))
    match EH.predicate_replay_hints((env, checked)) {
        Nil => (body, inferred, checked)
        hints => {
            // A predicate may need a call key fixed by context after the
            // handler. Replay with closed keys, discarding provisional Core,
            // diagnostics and substitutions, then validate the real body.
            let replay = E.env_with_handler_hints((env, hints))
            elaborate_global_body_once((replay, st, pres, fixed, eqs, ty, sp))
        }
    }
}

elaborate_global_body_once : (E.TypeEnv, E.CheckState, A.GlobalPresentation, Option<R.ResolvedFixedEffectContract>, List<R.ResolvedEquation>, T.Ty, ByteSpan) -> (C.CoreExpr, T.Ty, E.CheckState)
elaborate_global_body_once (env, st, pres, fixed_opt, eqs, body_ty, sp) = match fixed_opt {
    None => {
        let (raw_body, st1) = EL.elaborate_equations((env, st, pres, eqs, body_ty, sp))
        (raw_body, body_ty, st1)
    }
    Some(R.ResolvedFixedEffectContract(rslots, rans)) => {
        let fslots = resolved_fixed_slots_to_info(rslots)
        let ans_ty = U.resolved_to_ty(rans)
        EL.elaborate_fixed_equations((env, st, pres, eqs, body_ty, fslots, ans_ty, sp))
    }
}

collect_native_effect_meta : (Bool, List<R.ResolvedForeignSymbol>, E.TypeEnv, List<E.EffectOpInfo>) -> (E.TypeEnv, List<E.EffectOpInfo>)
collect_native_effect_meta (publish, syms, env, acc) = match syms {
    Nil => (env, acc)
    Cons(R.ResolvedForeignSymbol(eid, _, _, _, _, _, _), rest) => {
        let meta = E.ForeignEffectMeta(eid)
        let env1 = E.env_add_eff_op((env, meta))
        let acc1 = match publish {
            true => Cons(meta, acc)
            false => acc
        }
        collect_native_effect_meta((publish, rest, env1, acc1))
    }
}

collect_module_effect_meta : (List<R.ResolvedDecl>, E.TypeEnv, List<E.EffectOpInfo>) -> (E.TypeEnv, List<E.EffectOpInfo>)
collect_module_effect_meta (decls, env, acc) = match decls {
    Nil => (env, reverse(acc))
    Cons(d, rest) => match d {
        R.RDeclEffect(vis, eid, _, tvs, Some(R.ResolvedEffectHandlerSpec(h_tv, a_tv, R.ResolvedInterfaceApp(iid, arg_rtys, _), _)), _) => {
            let meta = E.EffectHandlerMeta(eid, tvs, h_tv, a_tv, iid, U.resolved_list_to_ty(arg_rtys))
            let env1 = E.env_add_eff_op((env, meta))
            let acc1 = match is_public(vis) {
                true => Cons(meta, acc)
                false => acc
            }
            collect_module_effect_meta((rest, env1, acc1))
        }
        R.RDeclGlobal(vis, _, bid, _, tvs, _, _, Some(R.ResolvedFixedEffectContract(rslots, rans)), _, _, _) => {
            let meta = E.FixedCallableMeta(bid, tvs, resolved_fixed_slots_to_info(rslots), U.resolved_to_ty(rans))
            let env1 = E.env_add_eff_op((env, meta))
            let acc1 = match is_public(vis) {
                true => Cons(meta, acc)
                false => acc
            }
            collect_module_effect_meta((rest, env1, acc1))
        }
        R.RDeclForeignLibrary(vis, _, _, syms, _) => {
            let (env1, acc1) = collect_native_effect_meta((is_public(vis), syms, env, acc))
            collect_module_effect_meta((rest, env1, acc1))
        }
        _ => collect_module_effect_meta((rest, env, acc))
    }
}

check_effect_declarations : (E.TypeEnv, E.CheckState, List<R.ResolvedDecl>) -> E.CheckState
check_effect_declarations (env, st, decls) = match decls {
    Nil => st
    Cons(decl, rest) => match decl {
        R.RDeclEffect(_, _, _, _, spec, sp) => check_effect_declarations((env, check_effect_declaration((env, st, spec, sp)), rest))
        _ => check_effect_declarations((env, st, rest))
    }
}

check_effect_declaration : (E.TypeEnv, E.CheckState, Option<R.ResolvedEffectHandlerSpec>, ByteSpan) -> E.CheckState
check_effect_declaration (env, st, spec, sp) = match spec {
    None => st
    Some(hspec) => {
        let R.ResolvedEffectHandlerSpec(h_var, a_var, app, _) = hspec
        let ID.TypeVarRecord(h, _, _, _) = h_var
        let ID.TypeVarRecord(a, _, _, _) = a_var
        let R.ResolvedInterfaceApp(iid, args, _) = app
        check_backing_methods((st, T.TyVar(h), T.TyVar(a), U.resolved_list_to_ty(args), E.methods_for_interface((env, iid)), sp))
    }
}

nominal_payloads : List<R.ResolvedConstructor> -> List<T.Ty>
nominal_payloads ctors = match ctors {
    Nil => Nil
    Cons(R.ResolvedConstructor(_, _, Some(ty), _), rest) => Cons(U.resolved_to_ty(ty), nominal_payloads(rest))
    Cons(_, rest) => nominal_payloads(rest)
}

collect_nominal_meta : List<R.ResolvedDecl> -> List<C.CoreNominalMeta>
collect_nominal_meta decls = match decls {
    Nil => Nil
    Cons(d, rest) => match d {
        R.RDeclType(_, usage, nid, _, tvs, ctors, _) => Cons(C.CoreNominalMeta(nid, Q.usage_from_ast(usage), tvs, nominal_payloads(ctors), None, ID.OrdinaryNominal), collect_nominal_meta(rest))
        R.RDeclNewtype(_, usage, nid, _, _, tvs, rep, _) => Cons(C.CoreNominalMeta(nid, Q.usage_from_ast(usage), tvs, Cons(U.resolved_to_ty(rep), Nil), None, ID.OrdinaryNominal), collect_nominal_meta(rest))
        R.RDeclForeignAbstract(_, usage, nid, _, tvs, rep, _) => Cons(C.CoreNominalMeta(nid, Q.usage_from_ast(usage), tvs, Nil, Some(U.resolved_to_ty(rep)), ID.OrdinaryNominal), collect_nominal_meta(rest))
        R.RDeclIndex(_, nid, _, is_event, _) => {
            let category = match is_event {
                true => ID.EventNominal
                false => ID.UnitNominal
            }
            Cons(C.CoreNominalMeta(nid, Q.UUnrestricted, Nil, Nil, None, category), collect_nominal_meta(rest))
        }
        _ => collect_nominal_meta(rest)
    }
}

lexical_nominal_meta : (U.Subst, List<C.CoreCtorSig>) -> List<C.CoreNominalMeta>
lexical_nominal_meta (sub, ctors) = match ctors {
    Nil => Nil
    Cons(sig, rest) => {
        let C.CoreCtorSig(_, nid, payload, _) = sig
        let fields = match payload {
            None => Nil
            Some(ty) => Cons(ty, Nil)
        }
        Cons(C.CoreNominalMeta(nid, Q.UUnrestricted, U.nominal_parameters((sub, nid)), fields, None, ID.OrdinaryNominal), lexical_nominal_meta((sub, rest)))
    }
}

dependency_index_restrictions : List<E.CheckedModuleExport> -> List<ID.TypeVariableId>
dependency_index_restrictions deps = match deps {
    Nil => Nil
    Cons(exp, rest) => {
        let E.CheckedModuleExport(_, _, _, _, _, _, _, _, _, _, vars) = exp
        append((vars, dependency_index_restrictions(rest)))
    }
}

dependency_nominal_meta : List<E.CheckedModuleExport> -> List<C.CoreNominalMeta>
dependency_nominal_meta deps = match deps {
    Nil => Nil
    Cons(exp, rest) => {
        let E.CheckedModuleExport(_, _, _, _, _, _, _, _, _, fragment, _) = exp
        let C.CoreModuleFragment(_, _, _, _, _, _, metadata, _) = fragment
        append((metadata, dependency_nominal_meta(rest)))
    }
}

check_raw_support : (E.CheckState, R.ResolvedType, ByteSpan) -> E.CheckState
check_raw_support (st, ty, sp) = {
    let (_, checked) = E.checked_resolved_ty((st, ty, sp))
    checked
}

check_ctor_raw_support : (E.CheckState, List<R.ResolvedConstructor>) -> E.CheckState
check_ctor_raw_support (st, ctors) = match ctors {
    Nil => st
    Cons(ctor, rest) => {
        let R.ResolvedConstructor(_, _, payload, sp) = ctor
        let next = match payload {
            None => st
            Some(ty) => check_raw_support((st, ty, sp))
        }
        check_ctor_raw_support((next, rest))
    }
}

check_method_raw_support : (E.CheckState, List<R.ResolvedMethod>) -> E.CheckState
check_method_raw_support (st, methods) = match methods {
    Nil => st
    Cons(m, rest) => {
        let R.ResolvedMethod(_, _, params, ty, sp) = m
        let checked = E.require_method_indices((st, params))
        check_method_raw_support((check_raw_support((checked, ty, sp)), rest))
    }
}

check_symbol_raw_support : (E.CheckState, List<R.ResolvedForeignSymbol>) -> E.CheckState
check_symbol_raw_support (st, symbols) = match symbols {
    Nil => st
    Cons(sym, rest) => {
        let R.ResolvedForeignSymbol(_, _, _, ty, _, _, sp) = sym
        check_symbol_raw_support((check_raw_support((st, ty, sp)), rest))
    }
}

check_interface_usage : (E.CheckState, R.ResolvedInterfaceApp) -> E.CheckState
check_interface_usage (st, app) = {
    let R.ResolvedInterfaceApp(_, args, sp) = app
    let checked = E.require_index_free((st, U.resolved_list_to_ty(args), sp))
    match U.valid_interface_actuals((E.state_subst(st), U.resolved_list_to_ty(args))) {
        true => checked
        false => E.add_diag((checked, T.diag_simple(("type.value-usage", sp, "An unrestricted interface formal cannot receive an affine or linear actual"))))
    }
}

check_interface_usage_list : (E.CheckState, List<R.ResolvedInterfaceApp>) -> E.CheckState
check_interface_usage_list (st, apps) = match apps {
    Nil => st
    Cons(app, rest) => check_interface_usage_list((check_interface_usage((st, app)), rest))
}

check_requirement_usage : (E.CheckState, List<R.ResolvedRequirement>) -> E.CheckState
check_requirement_usage (st, requirements) = match requirements {
    Nil => st
    Cons(req, rest) => {
        let R.ResolvedRequirement(_, app, _) = req
        check_requirement_usage((check_interface_usage((st, app)), rest))
    }
}

check_decl_raw_support : (E.CheckState, R.ResolvedDecl) -> E.CheckState
check_decl_raw_support (st, decl) = match decl {
    R.RDeclType(_, _, _, _, _, ctors, _) => check_ctor_raw_support((st, ctors))
    R.RDeclNewtype(_, _, _, _, _, _, rep, sp) => check_raw_support((st, rep, sp))
    R.RDeclForeignAbstract(_, _, _, _, _, rep, sp) => check_raw_support((st, rep, sp))
    R.RDeclGlobal(_, _, _, _, _, ty, requirements, _, _, _, sp) => check_requirement_usage((check_raw_support((st, ty, sp)), requirements))
    R.RDeclInterface(_, _, _, _, _, prerequisites, methods, _) => check_interface_usage_list((check_method_raw_support((st, methods)), prerequisites))
    R.RDeclImpl(_, _, _, head, requirements, _, _, _) => check_requirement_usage((check_interface_usage((st, head)), requirements))
    R.RDeclForeignLibrary(_, _, _, symbols, _) => check_symbol_raw_support((st, symbols))
    _ => st
}

check_decl_usage : (List<C.CoreNominalMeta>, E.CheckState, List<R.ResolvedDecl>) -> E.CheckState
check_decl_usage (metadata, st, decls) = match decls {
    Nil => st
    Cons(d, rest) => {
        let checked = check_decl_raw_support((st, d))
        let st1 = match d {
            R.RDeclType(_, usage, _, _, _, ctors, sp) => check_payload_permissions((metadata, Q.usage_from_ast(usage), nominal_payloads(ctors), sp, checked))
            R.RDeclNewtype(_, usage, _, _, _, _, rep, sp) => check_payload_permissions((metadata, Q.usage_from_ast(usage), Cons(U.resolved_to_ty(rep), Nil), sp, checked))
            R.RDeclForeignAbstract(_, usage, _, _, tvs, rep, sp) => check_foreign_rep((metadata, Q.usage_from_ast(usage), tvs, U.resolved_to_ty(rep), sp, checked))
            _ => checked
        }
        check_decl_usage((metadata, st1, rest))
    }
}

check_payload_permissions : (List<C.CoreNominalMeta>, Q.ValueUsage, List<T.Ty>, ByteSpan, E.CheckState) -> E.CheckState
check_payload_permissions (metadata, usage, payloads, sp, st) = match payloads {
    Nil => st
    Cons(ty, rest) => match Q.usage_le((CQ.effective_ty_usage((metadata, ty)), usage)) {
        true => check_payload_permissions((metadata, usage, rest, sp, st))
        false => E.add_diag((st, T.diag_simple(("type.value-usage", sp, "Nominal payload does not support its declaration's value usage permissions"))))
    }
}

check_foreign_rep : (List<C.CoreNominalMeta>, Q.ValueUsage, List<ID.TypeVarRecord>, T.Ty, ByteSpan, E.CheckState) -> E.CheckState
check_foreign_rep (metadata, usage, tvs, rep, sp, st) = {
    let st1 = check_payload_permissions((metadata, usage, Cons(rep, Nil), sp, st))
    match CQ.valid_foreign_rep((tvs, rep)) {
        true => st1
        false => E.add_diag((st1, T.diag_simple(("type.value-usage", sp, "Unsupported foreign abstract representation"))))
    }
}

add_qual_diags : (E.CheckState, List<CQ.QualError>) -> E.CheckState
add_qual_diags (st, errs) = match errs {
    Nil => st
    Cons(CQ.QualError(code, sp, msg), rest) => add_qual_diags((E.add_diag((st, T.diag_simple((code, sp, msg)))), rest))
}

decls_have_qualification : List<R.ResolvedDecl> -> Bool
decls_have_qualification decls = match decls {
    Nil => false
    Cons(d, rest) => match decl_has_qualification(d) {
        true => true
        false => decls_have_qualification(rest)
    }
}

decl_has_qualification : R.ResolvedDecl -> Bool
decl_has_qualification d = match d {
    R.RDeclGlobal(_, _, _, _, tvs, rty, _, _, _, _, _) => type_decl_has_qualification((tvs, rty))
    R.RDeclInterface(_, _, _, tvs, _, _, methods, _) => match N.params_have_scope(tvs) {
        true => true
        false => methods_have_qualification(methods)
    }
    R.RDeclForeignLibrary(_, _, _, syms, _) => foreign_has_qualification(syms)
    R.RDeclEffect(_, _, _, tvs, _, _) => N.params_have_scope(tvs)
    R.RDeclImpl(_, _, tvs, _, _, _, _, _) => N.params_have_scope(tvs)
    _ => false
}

type_decl_has_qualification : (List<ID.TypeVarRecord>, R.ResolvedType) -> Bool
type_decl_has_qualification (tvs, rty) = match N.params_have_scope(tvs) {
    true => true
    false => N.type_has_qualification(U.resolved_to_ty(rty))
}

methods_have_qualification : List<R.ResolvedMethod> -> Bool
methods_have_qualification methods = match methods {
    Nil => false
    Cons(m, rest) => {
        let R.ResolvedMethod(_, _, tvs, ty, _) = m
        match type_decl_has_qualification((tvs, ty)) {
            true => true
            false => methods_have_qualification(rest)
        }
    }
}

foreign_has_qualification : List<R.ResolvedForeignSymbol> -> Bool
foreign_has_qualification syms = match syms {
    Nil => false
    Cons(sym, rest) => {
        let R.ResolvedForeignSymbol(_, _, tvs, rty, _, _, _) = sym
        match type_decl_has_qualification((tvs, rty)) {
            true => true
            false => foreign_has_qualification(rest)
        }
    }
}

/// Checks a resolved module against verified dependency exports and publishes its live `CheckedModuleExport`.
pub check_resolved_module : (H.CanonicalModulePath, R.ResolvedModule, List<E.CheckedModuleExport>) -> CheckOutcome
check_resolved_module (mod_path, rmod, deps) = check_resolved_module_with_syntax((mod_path, rmod, deps, Nil, false))

/// Checks definition-context references against verified syntax owners.
pub check_resolved_module_with_syntax : (H.CanonicalModulePath, R.ResolvedModule, List<E.CheckedModuleExport>, List<ID.ModuleId>, Bool) -> CheckOutcome
check_resolved_module_with_syntax (mod_path, rmod, deps, owners, publishes_syntax) = {
    let R.ResolvedModule(mod_id, decls, eff_impls, pub_impls, _, _) = rmod
    let metadata = E.install_exports((E.with_builtin_env(E.empty_env ()), deps, owners))
    let env0 = E.install_selected_impls((metadata, deps, eff_impls))
    let (env_imp, pub_interface_rules) = collect_interface_rules((decls, env0, Nil))
    let (env_eff, pub_eff_meta) = collect_module_effect_meta((decls, env_imp, Nil))
    let (env1, acc) = collect_decls((decls, eff_impls, env_eff, empty_export_acc ()))
    let local_nominal_meta = collect_nominal_meta(decls)
    let nominal_meta = append((local_nominal_meta, dependency_nominal_meta(deps)))
    let initial = E.init_state(mod_id)
    let enabled = match CQ.metadata_has_qualification(nominal_meta) {
        true => true
        false => decls_have_qualification(decls)
    }
    let source_sub = U.add_index_restrictions((U.enable_qualification((E.state_subst(initial), enabled)), dependency_index_restrictions(deps)))
    let seeded = E.set_subst((initial, U.with_nominal_support((source_sub, CQ.nominal_support_templates(nominal_meta)))))
    let st0 = check_decl_usage((nominal_meta, check_effect_declarations((env1, seeded, decls)), decls))
    let fa_ids = CQ.foreign_address_ids(nominal_meta)
    let (core_globals, st1) = elaborate_decls((env1, st0, fa_ids, decls, Nil))
    let st2 = E.check_instantiation_usage(CT.check_module_contracts((env1, core_globals, decls, st1)))
    let lexical_meta = lexical_nominal_meta((E.state_subst(st2), E.state_lexical_ctors(st2)))
    let complete_metadata = append((lexical_meta, nominal_meta))
    let st3 = add_qual_diags((st2, CQ.check_globals((complete_metadata, FR.collect_foreign_symbols(decls), core_globals))))
    let (st4, closed_indices) = match E.state_diags(st3) {
        Nil => E.close_index_restrictions(st3)
        _ => (st3, Nil)
    }
    let diags = reverse(E.state_diags(st4))
    match diags {
        Cons(_, _) => CheckFailed(diags)
        Nil => {
            let ExportAcc(ns, cs, ms, imps, bs, csigs, nexp, cexp, iexp, mexp, eexp, gexp, lexp) = acc
            let summary = ID.ModuleSummary(mod_id, mod_path, reverse(nexp), reverse(cexp), reverse(iexp), reverse(mexp), reverse(eexp), reverse(gexp), reverse(lexp), pub_impls)
            let dialect = match E.state_uses_effects(st3) {
                true => C.DialectEffectful
                false => C.DialectPure
            }
            let core_ctors = append((reverse(csigs), E.state_lexical_ctors(st2)))
            let frag = C.CoreModuleFragment(mod_id, dialect, core_ctors, core_globals, E.state_uses_assume(st2), FR.collect_foreign_symbols(decls), append((local_nominal_meta, lexical_meta)), C.CoreIndexMetadata(closed_indices, U.published_local_index_schemes(E.state_subst(st4))))
            let definition = match publishes_syntax {
                true => Some(E.definition_typing((env1, mod_id)))
                false => None
            }
            let export = E.CheckedModuleExport(mod_id, summary, reverse(ns), (reverse(cs), definition), reverse(ms), pub_interface_rules, reverse(imps), pub_eff_meta, reverse(bs), frag, closed_indices)
            Checked(export)
        }
    }
}
