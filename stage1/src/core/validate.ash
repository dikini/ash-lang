//! Independent typed Core validator, identity traversal, and validated local transform (AD-0007).
import @builtin.integer as I
import @builtin.string as S
import @std.core.option (Option, None, Some)
import @std.core.result (Result, Ok, Err)
import @std.core.ord (Ordering, Lt, compare_int)
import @std.data.list (List, Nil, Cons, append, reverse)
import @stage1.source (ByteSpan)
import @stage1.surface.ast as A
import @stage1.resolve.ids as ID
import @stage1.types.ty as T
import @stage1.types.compiler_syntax as Syntax
import @stage1.types.machine_u32 as U32
import @stage1.types.machine_scalars as MS
import @stage1.types.foreign as FR
import @stage1.types.unify as U
import @stage1.core.core as C

/// Structured Core validation failure.
pub type CoreValidationError = CoreValidationError(String, ByteSpan, String)

/// Witness wrapper produced only by `validate_program`.
pub type ValidatedCore = ValidatedCore(C.CoreProgram)

/// Outcome of independent Core validation.
pub type ValidationOutcome =
    Validated(ValidatedCore)
    | ValidationFailed(List<CoreValidationError>)

type ValEnv = ValEnv(C.CoreDialect, Bool, List<C.CoreCtorSig>, List<(ID.BinderId, T.Scheme)>, List<(ID.BinderId, ID.ImplMethodId)>, List<C.CoreForeignSymbol>)

lookup_binder : (ID.BinderId, List<(ID.BinderId, T.Scheme)>) -> Option<T.Scheme>
lookup_binder (bid, xs) = {
    let ID.BinderId(mid, ordinal) = bid
    match ID.module_id_equal((mid, ID.syntax_module_id ())) {
        true => Syntax.scheme(ordinal)
        false => lookup_regular_binder((bid, xs))
    }
}

lookup_regular_binder : (ID.BinderId, List<(ID.BinderId, T.Scheme)>) -> Option<T.Scheme>
lookup_regular_binder (bid, xs) = match xs {
    Nil => None
    Cons(pair, rest) => {
        let (k, sch) = pair
        match ID.binder_id_equal((k, bid)) {
            true => Some(sch)
            false => lookup_regular_binder((bid, rest))
        }
    }
}

lookup_ctor : (ID.ConstructorId, List<C.CoreCtorSig>) -> Option<C.CoreCtorSig>
lookup_ctor (cid, xs) = {
    let ID.ConstructorId(owner, ordinal) = cid
    let ID.NominalId(mid, owner_num, lexical) = owner
    match ID.module_id_equal((mid, ID.syntax_module_id ())) {
        true => match lexical {
            false => Syntax.constructor((owner_num, ordinal))
            true => None
        }
        false => lookup_regular_ctor((cid, xs))
    }
}

lookup_regular_ctor : (ID.ConstructorId, List<C.CoreCtorSig>) -> Option<C.CoreCtorSig>
lookup_regular_ctor (cid, xs) = match xs {
    Nil => None
    Cons(sig, rest) => {
        let C.CoreCtorSig(other, _, _, _) = sig
        match ID.constructor_id_equal((other, cid)) {
            true => Some(sig)
            false => lookup_regular_ctor((cid, rest))
        }
    }
}

int_lt : (Int, Int) -> Bool
int_lt (a, b) = match compare_int((a, b)) {
    Lt => true
    _ => false
}

check_prov : (C.CoreProvenance, List<CoreValidationError>) -> List<CoreValidationError>
check_prov (prov, errs) = {
    let C.CoreProvenance(sp, _) = prov
    let ByteSpan(s, e) = sp
    match int_lt((e, s)) {
        true => Cons(CoreValidationError("core.invalid-provenance", sp, "Core node span end precedes start"), errs)
        false => match int_lt((s, 0)) {
            true => Cons(CoreValidationError("core.invalid-provenance", sp, "Core node span start is negative"), errs)
            false => errs
        }
    }
}

check_ty_eq : (T.Ty, T.Ty, ByteSpan, String, String, List<CoreValidationError>) -> List<CoreValidationError>
check_ty_eq (expected, found, sp, code, msg, errs) = match U.ty_equal((expected, found)) {
    true => errs
    false => Cons(CoreValidationError(code, sp, msg), errs)
}

position_error : (ByteSpan, List<CoreValidationError>) -> List<CoreValidationError>
position_error (sp, errs) = Cons(CoreValidationError("core.evidence-position", sp, "Nested method scheme is outside a generated evidence position"), errs)

ordinary_types : List<T.Ty> -> Bool
ordinary_types Nil = true
ordinary_types (Cons(ty, rest)) = match ordinary_type(ty) {
    true => ordinary_types(rest)
    false => false
}

ordinary_instances : List<T.EffectInstanceTy> -> Bool
ordinary_instances Nil = true
ordinary_instances (Cons(T.EffectInstanceTy(_, args), rest)) = match ordinary_types(args) {
    true => ordinary_instances(rest)
    false => false
}

ordinary_type : T.Ty -> Bool
ordinary_type (T.TyEvidence(_, _, _, _)) = false
ordinary_type (T.TyNominal(_, args)) = ordinary_types(args)
ordinary_type (T.TyTuple(items)) = ordinary_types(items)
ordinary_type (T.TyApp(head, args)) = ordinary_types(Cons(head, args))
ordinary_type (T.TySupport(_, ty)) = ordinary_type(ty)
ordinary_type (T.TyFun(dom, cod, T.EffectRowTy(instances, _))) = match ordinary_types(Cons(dom, Cons(cod, Nil))) {
    true => ordinary_instances(instances)
    false => false
}
ordinary_type _ = true

check_ordinary_type : (T.Ty, ByteSpan, List<CoreValidationError>) -> List<CoreValidationError>
check_ordinary_type (ty, sp, errs) = match ordinary_type(ty) {
    true => errs
    false => position_error((sp, errs))
}

// Hidden evidence domains occur on the function's outer application spine.
valid_evidence_spine : T.Ty -> Bool
valid_evidence_spine (T.TyFun(dom, cod, T.EffectRowTy(instances, _))) = {
    let domain_ok = match dom {
        T.TyEvidence(_, args, Cons(_, _), body) => ordinary_types(Cons(body, args))
        _ => ordinary_type(dom)
    }
    match domain_ok {
        false => false
        true => match ordinary_instances(instances) {
            false => false
            true => valid_evidence_spine(cod)
        }
    }
}
valid_evidence_spine ty = ordinary_type(ty)

zip_ctor_tv_args : (List<T.Ty>, List<T.Ty>) -> List<(ID.TypeVariableId, T.Ty)>
zip_ctor_tv_args (res_args, scrut_args) = match res_args {
    Nil => Nil
    Cons(ra, rrest) => match scrut_args {
        Nil => Nil
        Cons(sa, srest) => match ra {
            T.TyVar(tv) => Cons((tv, sa), zip_ctor_tv_args((rrest, srest)))
            _ => zip_ctor_tv_args((rrest, srest))
        }
    }
}

instantiate_ctor_payload : (T.Ty, Option<T.Ty>, T.Ty) -> Option<T.Ty>
instantiate_ctor_payload (res_ty, payload_opt, scrut_ty) = match payload_opt {
    None => None
    Some(pty) => match res_ty {
        T.TyNominal(_, res_args) => match scrut_ty {
            T.TyNominal(_, scrut_args) => Some(U.subst_tv_ty((zip_ctor_tv_args((res_args, scrut_args)), Nil, pty)))
            _ => Some(pty)
        }
        _ => Some(pty)
    }
}

collect_pat_binders : (ValEnv, C.CorePattern, T.Ty, List<(ID.BinderId, T.Scheme)>, List<CoreValidationError>) -> (List<(ID.BinderId, T.Scheme)>, List<CoreValidationError>)
collect_pat_binders (env, pat, expected_ty, binds, errs) = {
    let prov = C.core_pat_prov(pat)
    let sp = C.prov_span(prov)
    let pty = C.core_pat_ty(pat)
    let errs1 = check_ordinary_type((pty, sp, check_prov((prov, errs))))
    let errs2 = check_ty_eq((expected_ty, pty, sp, "core.pattern-type", "Pattern type disagrees with expected scrutinee type", errs1))
    match pat {
        C.CPatWildcard(_, _) => (binds, errs2)
        C.CPatBool(_, _, _) => (binds, check_ty_eq((T.ty_bool (), pty, sp, "core.pattern-type", "Bool pattern must have Bool type", errs2)))
        C.CPatUnit(_, _) => (binds, check_ty_eq((T.ty_unit (), pty, sp, "core.pattern-type", "Unit pattern must have Unit type", errs2)))
        C.CPatVar(bid, _, _, _) => (Cons((bid, T.mono_scheme(pty)), binds), errs2)
        C.CPatTuple(ps, _, _) => match pty {
            T.TyTuple(elem_tys) => collect_pat_list((env, ps, elem_tys, sp, binds, errs2))
            _ => (binds, Cons(CoreValidationError("core.pattern-type", sp, "Tuple pattern must have tuple type"), errs2))
        }
        C.CPatConstructor(cid, subpats, _, _) => {
            let ValEnv(_, _, ctors, _, _, _) = env
            match lookup_ctor((cid, ctors)) {
                None => (binds, Cons(CoreValidationError("core.unknown-constructor", sp, "Constructor is not registered in Core program"), errs2))
                Some(sig) => {
                    let C.CoreCtorSig(_, _, payload_opt, res_ty) = sig
                    let inst_payload = instantiate_ctor_payload((res_ty, payload_opt, pty))
                    let errs3 = check_syntax_ctor_type((cid, None, res_ty, pty, sp, errs2))
                    validate_ctor_subpats((env, subpats, inst_payload, sp, binds, errs3))
                }
            }
        }
    }
}

validate_ctor_subpats : (ValEnv, List<C.CorePattern>, Option<T.Ty>, ByteSpan, List<(ID.BinderId, T.Scheme)>, List<CoreValidationError>) -> (List<(ID.BinderId, T.Scheme)>, List<CoreValidationError>)
validate_ctor_subpats (env, subpats, payload_opt, sp, binds, errs) = match payload_opt {
    None => match subpats {
        Nil => (binds, errs)
        Cons(_, _) => (binds, Cons(CoreValidationError("core.pattern-type", sp, "Nullary constructor pattern carries unexpected payload"), errs))
    }
    Some(payload_ty) => validate_ctor_payload_pats((env, subpats, payload_ty, sp, binds, errs))
}

validate_ctor_payload_pats : (ValEnv, List<C.CorePattern>, T.Ty, ByteSpan, List<(ID.BinderId, T.Scheme)>, List<CoreValidationError>) -> (List<(ID.BinderId, T.Scheme)>, List<CoreValidationError>)
validate_ctor_payload_pats (env, subpats, payload_ty, sp, binds, errs) = match subpats {
    Nil => (binds, Cons(CoreValidationError("core.pattern-type", sp, "Constructor pattern missing payload"), errs))
    Cons(p, rest) => match rest {
        Nil => collect_pat_binders((env, p, payload_ty, binds, errs))
        Cons(_, _) => match payload_ty {
            T.TyTuple(elem_tys) => collect_pat_list((env, subpats, elem_tys, sp, binds, errs))
            _ => (binds, Cons(CoreValidationError("core.pattern-type", sp, "Constructor pattern payload arity mismatch"), errs))
        }
    }
}

collect_pat_list : (ValEnv, List<C.CorePattern>, List<T.Ty>, ByteSpan, List<(ID.BinderId, T.Scheme)>, List<CoreValidationError>) -> (List<(ID.BinderId, T.Scheme)>, List<CoreValidationError>)
collect_pat_list (env, ps, tys, sp, binds, errs) = match ps {
    Nil => match tys {
        Nil => (binds, errs)
        Cons(_, _) => (binds, Cons(CoreValidationError("core.pattern-type", sp, "Tuple pattern arity mismatch"), errs))
    }
    Cons(p, pr) => match tys {
        Nil => (binds, Cons(CoreValidationError("core.pattern-type", sp, "Tuple pattern arity mismatch"), errs))
        Cons(t, tr) => {
            let (b2, e2) = collect_pat_binders((env, p, t, binds, errs))
            collect_pat_list((env, pr, tr, sp, b2, e2))
        }
    }
}

ty_list_has_error_or_meta : List<T.Ty> -> Bool
ty_list_has_error_or_meta xs = match xs {
    Nil => false
    Cons(x, rest) => match ty_has_error_or_meta(x) {
        true => true
        false => ty_list_has_error_or_meta(rest)
    }
}

row_has_meta : T.EffectRowTy -> Bool
row_has_meta (T.EffectRowTy(_, tail)) = match tail {
    Some(T.TailMeta(_)) => true
    _ => false
}

ty_has_error_or_meta : T.Ty -> Bool
ty_has_error_or_meta ty = match ty {
    T.TyTrace(atoms) => U.trace_has_meta(atoms)
    T.TyError => true
    T.TyMeta(_) => true
    T.TyNominal(_, args) => ty_list_has_error_or_meta(args)
    T.TyApp(f, args) => match ty_has_error_or_meta(f) {
        true => true
        false => ty_list_has_error_or_meta(args)
    }
    T.TyTuple(elems) => ty_list_has_error_or_meta(elems)
    T.TyFun(dom, cod, eff) => match ty_has_error_or_meta(dom) {
        true => true
        false => match ty_has_error_or_meta(cod) {
            true => true
            false => row_has_meta(eff)
        }
    }
    T.TySupport(_, inner) => ty_has_error_or_meta(inner)
    T.TyEvidence(_, args, _, body) => match ty_list_has_error_or_meta(args) {
        true => true
        false => ty_has_error_or_meta(body)
    }
    _ => false
}

check_scheme_instance : (T.Scheme, T.Ty, ByteSpan, List<CoreValidationError>) -> List<CoreValidationError>
check_scheme_instance (sch, found, sp, errs) = {
    let T.Scheme(tvs, _, body_ty) = sch
    match tvs {
        Nil => check_bound_type((body_ty, found, sp, errs))
        Cons(_, _) => match ty_has_error_or_meta(found) {
            true => Cons(CoreValidationError("core.type-mismatch", sp, "Polymorphic binder reference type cannot contain TyError or unzonked TyMeta"), errs)
            false => {
                let (inst_ty, _, _) = U.instantiate_scheme((sch, 1000000))
                match U.unify((U.empty_subst (), inst_ty, found)) {
                    U.UnifyOk(_) => errs
                    _ => Cons(CoreValidationError("core.type-mismatch", sp, "Binder reference type is not an instance of binder scheme"), errs)
                }
            }
        }
    }
}

check_bound_type : (T.Ty, T.Ty, ByteSpan, List<CoreValidationError>) -> List<CoreValidationError>
check_bound_type (bound, found, sp, errs) = match bound {
    T.TyEvidence(mid, args, tvs, body) => match found {
        T.TyEvidence(other, actual, other_tvs, other_body) => check_forwarded_evidence((mid, args, tvs, body, other, actual, other_tvs, other_body, sp, errs))
        _ => check_scheme_instance((T.Scheme(tvs, Nil, body), found, sp, errs))
    }
    _ => check_ty_eq((bound, found, sp, "core.type-mismatch", "Binder reference type disagrees with binder definition", errs))
}

evidence_renaming : (List<ID.TypeVarRecord>, List<ID.TypeVarRecord>, List<(ID.TypeVariableId, T.Ty)>, List<(ID.TypeVariableId, T.EffectTailTy)>) -> Option<(List<(ID.TypeVariableId, T.Ty)>, List<(ID.TypeVariableId, T.EffectTailTy)>)>
evidence_renaming (from, to, ts, rs) = match (from, to) {
    (Nil, Nil) => Some((ts, rs))
    (Cons(ID.TypeVarRecord(src, _, kind, _), rest), Cons(ID.TypeVarRecord(dst, _, other, _), more)) => match ID.kind_equal((kind, other)) {
        false => None
        true => match kind {
            ID.RKindEffectRow => evidence_renaming((rest, more, ts, Cons((src, T.TailRigid(dst)), rs)))
            _ => evidence_renaming((rest, more, Cons((src, T.TyVar(dst)), ts), rs))
        }
    }
    _ => None
}

check_forwarded_evidence : (ID.MethodId, List<T.Ty>, List<ID.TypeVarRecord>, T.Ty, ID.MethodId, List<T.Ty>, List<ID.TypeVarRecord>, T.Ty, ByteSpan, List<CoreValidationError>) -> List<CoreValidationError>
check_forwarded_evidence (mid, args, tvs, body, other, actual, other_tvs, other_body, sp, errs) = {
    let mismatch = Cons(CoreValidationError("core.type-mismatch", sp, "Forwarded evidence disagrees with binder scheme"), errs)
    match (ID.method_id_equal((mid, other)), U.ty_list_equal((args, actual))) {
        (true, true) => match evidence_renaming((other_tvs, tvs, Nil, Nil)) {
            None => mismatch
            Some((ts, rs)) => check_ty_eq((body, U.subst_tv_ty((ts, rs, other_body)), sp, "core.type-mismatch", "Forwarded evidence disagrees with binder scheme", errs))
        }
        _ => mismatch
    }
}

validate_val : (ValEnv, C.CoreValue, List<CoreValidationError>) -> List<CoreValidationError>
validate_val (env, v, errs) = {
    let prov = C.core_val_prov(v)
    let sp = C.prov_span(prov)
    let errs1 = check_prov((prov, errs))
    match v {
        C.CValInt(_, ty, _) => check_ty_eq((T.ty_int (), ty, sp, "core.type-mismatch", "Int literal node must have Int type", errs1))
        C.CValFloat(_, _, _) => errs1
        C.CValString(_, ty, _) => check_ty_eq((T.ty_string (), ty, sp, "core.type-mismatch", "String literal node must have String type", errs1))
        C.CValBool(_, ty, _) => check_ty_eq((T.ty_bool (), ty, sp, "core.type-mismatch", "Bool literal node must have Bool type", errs1))
        C.CValUnit(ty, _) => check_ty_eq((T.ty_unit (), ty, sp, "core.type-mismatch", "Unit literal node must have Unit type", errs1))
        C.CValVar(bid, ty, _) => {
            let ValEnv(_, _, _, binds, _, _) = env
            match lookup_binder((bid, binds)) {
                None => Cons(CoreValidationError("core.unbound-binder", sp, "Reference to unbound Core binder"), errs1)
                Some(sch) => check_scheme_instance((sch, ty, sp, errs1))
            }
        }
        C.CValConstructor(cid, ty, _) => {
            let ValEnv(_, _, ctors, _, _, _) = env
            match lookup_ctor((cid, ctors)) {
                None => Cons(CoreValidationError("core.unknown-constructor", sp, "Reference to unregistered constructor"), errs1)
                Some(C.CoreCtorSig(_, _, payload, result)) => check_syntax_ctor_type((cid, payload, result, ty, sp, errs1))
            }
        }
        C.CValLambda(param_bid, param_name, param_ty, body, lam_ty, _) => validate_lambda((env, param_bid, param_name, param_ty, body, lam_ty, sp, errs1))
    }
}

check_syntax_ctor_type : (ID.ConstructorId, Option<T.Ty>, T.Ty, T.Ty, ByteSpan, List<CoreValidationError>) -> List<CoreValidationError>
check_syntax_ctor_type (cid, payload, result, actual, sp, errs) = {
    let ID.ConstructorId(ID.NominalId(mid, _, _), _) = cid
    match ID.module_id_equal((mid, ID.syntax_module_id ())) {
        true => {
            let expected = match payload {
                None => result
                Some(arg) => T.ty_fun_pure((arg, result))
            }
            check_ty_eq((expected, actual, sp, "core.type-mismatch", "Syntax constructor type disagrees with its canonical signature", errs))
        }
        false => errs
    }
}

validate_lambda : (ValEnv, ID.BinderId, String, T.Ty, C.CoreExpr, T.Ty, ByteSpan, List<CoreValidationError>) -> List<CoreValidationError>
validate_lambda (env, param_bid, param_name, param_ty, body, lam_ty, sp, errs) = {
    let ValEnv(d, da, ctors, binds, methods, symbols) = env
    let param_sch = T.mono_scheme(param_ty)
    let env2 = ValEnv(d, da, ctors, Cons((param_bid, param_sch), binds), methods, symbols)
    let errs1 = match S.equal((param_name, "$ev")) {
        true => validate_global_body((env2, body, errs))
        false => validate_expr((env2, body, check_ordinary_type((param_ty, sp, errs))))
    }
    let body_ty = C.core_expr_ty(body)
    match lam_ty {
        T.TyFun(dom, cod, _) => {
            let errs2 = check_ty_eq((dom, param_ty, sp, "core.type-mismatch", "Lambda parameter type disagrees with function domain", errs1))
            check_ty_eq((cod, body_ty, sp, "core.type-mismatch", "Lambda body type disagrees with function codomain", errs2))
        }
        _ => Cons(CoreValidationError("core.type-mismatch", sp, "Lambda node must have function type"), errs1)
    }
}

validate_expr_list : (ValEnv, List<C.CoreExpr>, List<CoreValidationError>) -> (List<T.Ty>, List<CoreValidationError>)
validate_expr_list (env, xs, errs) = match xs {
    Nil => (Nil, errs)
    Cons(x, rest) => {
        let errs1 = validate_expr((env, x, errs))
        let (tys, errs2) = validate_expr_list((env, rest, errs1))
        (Cons(C.core_expr_ty(x), tys), errs2)
    }
}

validate_arms : (ValEnv, T.Ty, T.Ty, List<C.CoreMatchArm>, List<CoreValidationError>) -> List<CoreValidationError>
validate_arms (env, scrut_ty, res_ty, arms, errs) = match arms {
    Nil => errs
    Cons(arm, rest) => {
        let C.CoreMatchArm(pat, body, prov) = arm
        let ValEnv(d, da, ctors, binds, methods, symbols) = env
        let sp = C.prov_span(prov)
        let errs1 = check_prov((prov, errs))
        let (binds2, errs2) = collect_pat_binders((env, pat, scrut_ty, binds, errs1))
        let errs3 = validate_expr((ValEnv(d, da, ctors, binds2, methods, symbols), body, errs2))
        let errs4 = check_ty_eq((res_ty, C.core_expr_ty(body), sp, "core.type-mismatch", "Match arm body type disagrees with match result type", errs3))
        validate_arms((env, scrut_ty, res_ty, rest, errs4))
    }
}

collect_rec_binds : (List<C.CoreRecDef>, List<(ID.BinderId, T.Scheme)>) -> List<(ID.BinderId, T.Scheme)>
collect_rec_binds (defs, acc) = match defs {
    Nil => acc
    Cons(def, rest) => {
        let C.CoreRecDef(bid, _, ty, _, _) = def
        collect_rec_binds((rest, Cons((bid, T.mono_scheme(ty)), acc)))
    }
}

validate_rec_defs : (ValEnv, List<C.CoreRecDef>, List<CoreValidationError>) -> List<CoreValidationError>
validate_rec_defs (env, defs, errs) = match defs {
    Nil => errs
    Cons(def, rest) => {
        let C.CoreRecDef(_, _, ty, rhs, prov) = def
        let sp = C.prov_span(prov)
        let errs1 = check_prov((prov, errs))
        let errs2 = validate_expr((env, rhs, errs1))
        let errs3 = check_ty_eq((ty, C.core_expr_ty(rhs), sp, "core.type-mismatch", "Recursive binding body disagrees with declared type", errs2))
        validate_rec_defs((env, rest, errs3))
    }
}

validate_app : (ValEnv, C.CoreExpr, C.CoreExpr, T.Ty, ByteSpan, List<CoreValidationError>) -> List<CoreValidationError>
validate_app (env, callee, arg, res_ty, sp, errs) = {
    let errs1 = validate_callee((env, callee, errs))
    match C.core_expr_ty(callee) {
        T.TyFun(dom, cod, _) => {
            let errs2 = match dom {
                T.TyEvidence(_, _, _, _) => validate_evidence_argument((env, arg, errs1))
                _ => validate_expr((env, arg, errs1))
            }
            let errs3 = check_ty_eq((dom, C.core_expr_ty(arg), sp, "core.application-type", "Application argument type disagrees with callee domain", errs2))
            check_ty_eq((cod, res_ty, sp, "core.application-type", "Application result type disagrees with callee codomain", errs3))
        }
        _ => Cons(CoreValidationError("core.application-type", sp, "Application callee does not have a function type"), validate_expr((env, arg, errs1)))
    }
}

validate_evidence_callee : (ValEnv, C.CoreExpr, List<CoreValidationError>) -> List<CoreValidationError>
validate_evidence_callee (env, expr, errs) = match expr {
    C.CExprVal(C.CValVar(bid, _, prov)) => {
        let ValEnv(_, _, _, binds, _, _) = env
        match lookup_binder((bid, binds)) {
            Some(T.Scheme(_, _, bound)) => match ordinary_type(bound) {
                true => validate_node((env, expr, position_error((C.prov_span(prov), errs))))
                false => validate_node((env, expr, errs))
            }
            None => validate_expr((env, expr, errs))
        }
    }
    C.CExprApp(_, _, _, _) => validate_node((env, expr, errs))
    _ => validate_expr((env, expr, errs))
}

validate_callee : (ValEnv, C.CoreExpr, List<CoreValidationError>) -> List<CoreValidationError>
validate_callee (env, expr, errs) = {
    let ty = C.core_expr_ty(expr)
    match ordinary_type(ty) {
        true => validate_node((env, expr, errs))
        false => match valid_evidence_spine(ty) {
            false => validate_expr((env, expr, errs))
            true => validate_evidence_callee((env, expr, errs))
        }
    }
}

validate_evidence_argument : (ValEnv, C.CoreExpr, List<CoreValidationError>) -> List<CoreValidationError>
validate_evidence_argument (env, expr, errs) = {
    let ValEnv(_, _, _, binds, _, _) = env
    match expr {
        C.CExprEvidence(_, _, _, _) => validate_node((env, expr, errs))
        C.CExprVal(C.CValVar(bid, _, _)) => match lookup_binder((bid, binds)) {
            Some(T.Scheme(Nil, Nil, T.TyEvidence(_, _, _, _))) => validate_node((env, expr, errs))
            _ => validate_expr((env, expr, errs))
        }
        _ => validate_expr((env, expr, errs))
    }
}

validate_global_body : (ValEnv, C.CoreExpr, List<CoreValidationError>) -> List<CoreValidationError>
validate_global_body (env, expr, errs) = match expr {
    C.CExprVal(C.CValLambda(_, name, _, _, ty, prov)) => match S.equal((name, "$ev")) {
        true => match valid_evidence_spine(ty) {
            true => validate_node((env, expr, errs))
            false => validate_node((env, expr, position_error((C.prov_span(prov), errs))))
        }
        false => validate_expr((env, expr, errs))
    }
    _ => validate_expr((env, expr, errs))
}

foreign_error : (ByteSpan, List<CoreValidationError>) -> List<CoreValidationError>
foreign_error (sp, errs) = Cons(CoreValidationError("core.foreign-contract", sp, "Invalid passive foreign symbol or request"), errs)

valid_symbol_slots : (String, String, T.Ty, T.Ty) -> Bool
valid_symbol_slots (profile, link, dom, res) = match S.equal((profile, FR.supported_profile ())) {
    false => false
    true => match FR.is_valid_link_name(link) {
        false => false
        true => match FR.is_valid_foreign_domain((dom, false, Nil)) {
            false => false
            true => FR.is_valid_foreign_result((res, false, Nil))
        }
    }
}

validate_foreign_symbols : (List<C.CoreForeignSymbol>, List<C.CoreForeignSymbol>, List<CoreValidationError>) -> List<CoreValidationError>
validate_foreign_symbols (symbols, seen, errs) = match symbols {
    Nil => errs
    Cons(sym, rest) => {
        let C.CoreForeignSymbol(eid, _, profile, link, dom, res, prov) = sym
        let sp = C.prov_span(prov)
        let next = match valid_symbol_slots((profile, link, dom, res)) {
            false => foreign_error((sp, errs))
            true => match FR.lookup_foreign_symbol((eid, seen)) {
                None => errs
                Some(_) => foreign_error((sp, errs))
            }
        }
        validate_foreign_symbols((rest, Cons(sym, seen), next))
    }
}

valid_foreign_operation : (ID.EffectId, ID.OperationId) -> Bool
valid_foreign_operation (eid, ID.OperationId(owner, ord)) = match ID.effect_id_equal((eid, owner)) {
    true => I.equal((ord, 0))
    false => false
}

validate_foreign_request : (ValEnv, ID.EffectId, ID.OperationId, C.CoreExpr, T.Ty, ByteSpan, List<CoreValidationError>) -> List<CoreValidationError>
validate_foreign_request (env, eid, oid, arg, result, sp, errs) = {
    let ValEnv(_, _, _, _, _, symbols) = env
    let errs1 = validate_expr((env, arg, errs))
    match FR.lookup_foreign_symbol((eid, symbols)) {
        None => foreign_error((sp, errs1))
        Some(C.CoreForeignSymbol(_, _, _, _, dom, res, _)) => match valid_foreign_operation((eid, oid)) {
            false => foreign_error((sp, errs1))
            true => {
                let errs2 = check_ty_eq((dom, C.core_expr_ty(arg), sp, "core.foreign-contract", "Foreign request argument does not match ABI", errs1))
                check_ty_eq((res, result, sp, "core.foreign-contract", "Foreign request result does not match ABI", errs2))
            }
        }
    }
}

validate_effect_request : (ValEnv, ID.EffectId, List<T.Ty>, Option<C.CoreExpr>, ByteSpan, List<CoreValidationError>) -> List<CoreValidationError>
validate_effect_request (env, eid, args, arg_opt, sp, errs) = {
    let ValEnv(_, _, _, _, _, symbols) = env
    let errs1 = match FR.lookup_foreign_symbol((eid, symbols)) {
        None => errs
        Some(_) => foreign_error((sp, errs))
    }
    let errs2 = match ordinary_types(args) {
        true => errs1
        false => position_error((sp, errs1))
    }
    match arg_opt {
        None => errs2
        Some(arg) => validate_expr((env, arg, errs2))
    }
}

validate_op : (ValEnv, C.CoreOpFamily, T.Ty, ByteSpan, List<CoreValidationError>) -> List<CoreValidationError>
validate_op (env, op, result, sp, errs) = {
    let ValEnv(dialect, _, _, _, _, _) = env
    let errs1 = match dialect {
        C.DialectPure => Cons(CoreValidationError("core.dialect-violation", sp, "Effect operation node is not permitted in DialectPure"), errs)
        C.DialectEffectful => errs
    }
    match op {
        C.OpEffectRequest(eid, args, _, arg_opt) => validate_effect_request((env, eid, args, arg_opt, sp, errs1))
        C.OpForeignRequest(eid, oid, arg) => validate_foreign_request((env, eid, oid, arg, result, sp, errs1))
    }
}

method_at_binder : (ID.BinderId, ID.ImplMethodId, List<(ID.BinderId, ID.ImplMethodId)>) -> Bool
method_at_binder (bid, method, methods) = match methods {
    Nil => false
    Cons((owner, installed), rest) => match ID.binder_id_equal((owner, bid)) {
        true => impl_method_equal((method, installed))
        false => method_at_binder((bid, method, rest))
    }
}

impl_method_equal : (ID.ImplMethodId, ID.ImplMethodId) -> Bool
impl_method_equal (ID.ImplMethodId(impl_id, mid), ID.ImplMethodId(other, other_mid)) = match ID.impl_id_equal((impl_id, other)) {
    true => ID.method_id_equal((mid, other_mid))
    false => false
}

evidence_producer : C.CoreExpr -> Option<ID.BinderId>
evidence_producer (C.CExprVal(C.CValVar(bid, _, _))) = Some(bid)
evidence_producer (C.CExprApp(callee, _, _, _)) = evidence_producer(callee)
evidence_producer _ = None

check_evidence_producer : (ValEnv, ID.ImplMethodId, C.CoreExpr, ByteSpan, List<CoreValidationError>) -> List<CoreValidationError>
check_evidence_producer (ValEnv(_, _, _, _, methods, _), method, expr, sp, errs) = match evidence_producer(expr) {
    Some(bid) => match method_at_binder((bid, method, methods)) {
        true => errs
        false => Cons(CoreValidationError("core.evidence-producer", sp, "Adapter references a different implementation method"), errs)
    }
    None => Cons(CoreValidationError("core.evidence-producer", sp, "Adapter must apply prerequisites to a checked implementation method"), errs)
}

validate_evidence : (ValEnv, ID.ImplMethodId, C.CoreExpr, T.Ty, ByteSpan, List<CoreValidationError>) -> List<CoreValidationError>
validate_evidence (env, method, expr, ty, sp, errs) = {
    let ID.ImplMethodId(_, mid) = method
    let errs1 = validate_expr((env, expr, errs))
    let errs2 = check_evidence_producer((env, method, expr, sp, errs1))
    match ty {
        T.TyEvidence(expected, _, Cons(_, _), body) => match ID.method_id_equal((mid, expected)) {
            true => check_ty_eq((body, C.core_expr_ty(expr), sp, "core.type-mismatch", "Evidence abstraction body disagrees with its method scheme", errs2))
            false => Cons(CoreValidationError("core.evidence-producer", sp, "Evidence abstracts the wrong method"), errs2)
        }
        _ => Cons(CoreValidationError("core.type-mismatch", sp, "Evidence abstraction requires a polymorphic method scheme"), errs2)
    }
}

validate_lexical_method : (ValEnv, ID.MethodId, ID.BinderId, T.Ty, C.CoreExpr, C.CoreExpr, T.Ty, ByteSpan, List<CoreValidationError>) -> List<CoreValidationError>
validate_lexical_method (env, mid, bid, bound, rhs, body, ty, sp, errs) = {
    let ValEnv(d, da, ctors, binds, methods, symbols) = env
    let errs1 = validate_expr((env, rhs, errs))
    let errs2 = match bound {
        T.TyEvidence(method, args, Cons(_, _), inner) => match (ID.method_id_equal((mid, method)), ordinary_types(Cons(inner, args))) {
            (true, true) => check_ty_eq((inner, C.core_expr_ty(rhs), sp, "core.type-mismatch", "Lexical method body disagrees with its evidence type", errs1))
            _ => Cons(CoreValidationError("core.evidence-producer", sp, "Lexical evidence binder declares the wrong method or an invalid evidence type"), errs1)
        }
        _ => check_ty_eq((bound, C.core_expr_ty(rhs), sp, "core.type-mismatch", "Lexical method body disagrees with its binding type", check_ordinary_type((bound, sp, errs1))))
    }
    let errs3 = match lookup_binder((bid, binds)) {
        None => errs2
        Some(_) => Cons(CoreValidationError("core.duplicate-binder", sp, "Lexical method binder is already in scope"), errs2)
    }
    let next = ValEnv(d, da, ctors, Cons((bid, T.mono_scheme(bound)), binds), methods, symbols)
    let errs4 = validate_expr((next, body, errs3))
    check_ty_eq((ty, C.core_expr_ty(body), sp, "core.type-mismatch", "Lexical method let type disagrees with its body", errs4))
}

pub validate_expr : (ValEnv, C.CoreExpr, List<CoreValidationError>) -> List<CoreValidationError>
validate_expr (env, e, errs) = {
    let sp = C.prov_span(C.core_expr_prov(e))
    validate_node((env, e, check_ordinary_type((C.core_expr_ty(e), sp, errs))))
}

validate_node : (ValEnv, C.CoreExpr, List<CoreValidationError>) -> List<CoreValidationError>
validate_node (env, e, errs) = {
    let prov = C.core_expr_prov(e)
    let sp = C.prov_span(prov)
    let errs1 = check_prov((prov, errs))
    match e {
        C.CExprVal(v) => validate_val((env, v, errs))
        C.CExprTuple(elems, ty, _) => {
            let (elem_tys, errs2) = validate_expr_list((env, elems, errs1))
            check_ty_eq((T.TyTuple(elem_tys), ty, sp, "core.type-mismatch", "Tuple expression type disagrees with element types", errs2))
        }
        C.CExprApp(callee, arg, ty, _) => validate_app((env, callee, arg, ty, sp, errs1))
        C.CExprEvidence(method, body, ty, _) => validate_evidence((env, method, body, ty, sp, errs1))
        C.CExprInfix(_, lhs, rhs, _, _) => validate_expr((env, rhs, validate_expr((env, lhs, errs1))))
        C.CExprLet(pat, rhs, body, ty, _) => {
            let ValEnv(d, da, ctors, binds, methods, symbols) = env
            let errs2 = validate_expr((env, rhs, errs1))
            let (binds2, errs3) = collect_pat_binders((env, pat, C.core_expr_ty(rhs), binds, errs2))
            let errs4 = validate_expr((ValEnv(d, da, ctors, binds2, methods, symbols), body, errs3))
            check_ty_eq((ty, C.core_expr_ty(body), sp, "core.type-mismatch", "Let expression type disagrees with body type", errs4))
        }
        C.CExprLetMethod(_, mid, bid, bound, rhs, body, ty, _) => validate_lexical_method((env, mid, bid, bound, rhs, body, ty, sp, errs1))
        C.CExprLetRec(defs, body, ty, _) => {
            let ValEnv(d, da, ctors, binds, methods, symbols) = env
            let env2 = ValEnv(d, da, ctors, collect_rec_binds((defs, binds)), methods, symbols)
            let errs2 = validate_rec_defs((env2, defs, errs1))
            let errs3 = validate_expr((env2, body, errs2))
            check_ty_eq((ty, C.core_expr_ty(body), sp, "core.type-mismatch", "Let-rec expression type disagrees with body type", errs3))
        }
        C.CExprMatch(scrut, arms, ty, _) => {
            let errs2 = validate_expr((env, scrut, errs1))
            validate_arms((env, C.core_expr_ty(scrut), ty, arms, errs2))
        }
        C.CExprScope(_, body, ty, _) => {
            let errs2 = validate_expr((env, body, errs1))
            check_ty_eq((ty, C.core_expr_ty(body), sp, "core.type-mismatch", "Scope expression type disagrees with body type", errs2))
        }
        C.CExprMethodCall(_, _, args, _, _) => {
            let (_, errs2) = validate_expr_list((env, args, errs1))
            errs2
        }
        C.CExprHole(_, _, _) => errs1
        C.CExprAssume(_, _) => {
            let ValEnv(_, deny_assumed, _, _, _, _) = env
            match deny_assumed {
                true => Cons(CoreValidationError("core.assumed-denied", sp, "Explicit assumption is rejected under deny_assumed admission"), errs1)
                false => errs1
            }
        }
        C.CExprOp(op, result, _) => validate_op((env, op, result, sp, errs1))
    }
}

collect_global_methods : (List<C.CoreGlobal>, List<(ID.BinderId, ID.ImplMethodId)>) -> List<(ID.BinderId, ID.ImplMethodId)>
collect_global_methods (globals, acc) = match globals {
    Nil => acc
    Cons(C.CoreImplementationMethod(method, global), rest) => {
        let C.GlobalFields(bid, _, _, _, _, _) = C.global_fields(global)
        collect_global_methods((rest, Cons((bid, method), acc)))
    }
    Cons(_, rest) => collect_global_methods((rest, acc))
}

collect_global_binds : (List<C.CoreGlobal>, List<(ID.BinderId, T.Scheme)>) -> List<(ID.BinderId, T.Scheme)>
collect_global_binds (gs, acc) = match gs {
    Nil => acc
    Cons(g, rest) => {
        let C.GlobalFields(bid, _, sch, _, _, _) = C.global_fields(g)
        collect_global_binds((rest, Cons((bid, sch), acc)))
    }
}

validate_globals : (ValEnv, List<C.CoreGlobal>, List<CoreValidationError>) -> List<CoreValidationError>
validate_globals (env, gs, errs) = match gs {
    Nil => errs
    Cons(g, rest) => {
        let C.GlobalFields(_, _, sch, body, _, prov) = C.global_fields(g)
        let T.Scheme(_, _, ty) = sch
        let sp = C.prov_span(prov)
        let errs1 = check_prov((prov, errs))
        let errs2 = validate_global_body((env, body, errs1))
        let errs3 = check_ty_eq((ty, C.core_expr_ty(body), sp, "core.type-mismatch", "Global body type disagrees with declared scheme body", errs2))
        validate_globals((env, rest, errs3))
    }
}

builtin_core_ctors : Unit -> List<C.CoreCtorSig>
builtin_core_ctors () = {
    let int_t = T.ty_int ()
    let str_t = T.ty_string ()
    let bytes_t = T.ty_bytes ()
    let int_pair = T.TyTuple(Cons(int_t, Cons(int_t, Nil)))
    let int_mid = ID.ModuleId(100)
    let split_nid = ID.NominalId(int_mid, 1, false)
    let split_ty = T.TyNominal(split_nid, Nil)
    let bytes_mid = ID.ModuleId(101)
    let app_nid = ID.NominalId(bytes_mid, 1, false)
    let app_ty = T.TyNominal(app_nid, Nil)
    let rd_nid = ID.NominalId(bytes_mid, 2, false)
    let rd_ty = T.TyNominal(rd_nid, Nil)
    let str_mid = ID.ModuleId(102)
    let dec_nid = ID.NominalId(str_mid, 1, false)
    let dec_ty = T.TyNominal(dec_nid, Nil)
    Cons(
        C.CoreCtorSig(ID.ConstructorId(split_nid, 0), split_nid, Some(int_pair), split_ty),
        Cons(
        C.CoreCtorSig(ID.ConstructorId(split_nid, 1), split_nid, None, split_ty),
        Cons(
        C.CoreCtorSig(ID.ConstructorId(app_nid, 0), app_nid, Some(bytes_t), app_ty),
        Cons(
        C.CoreCtorSig(ID.ConstructorId(app_nid, 1), app_nid, None, app_ty),
        Cons(
        C.CoreCtorSig(ID.ConstructorId(rd_nid, 0), rd_nid, Some(int_t), rd_ty),
        Cons(
        C.CoreCtorSig(ID.ConstructorId(rd_nid, 1), rd_nid, None, rd_ty),
        Cons(
        C.CoreCtorSig(ID.ConstructorId(dec_nid, 0), dec_nid, Some(str_t), dec_ty),
        Cons(
        C.CoreCtorSig(ID.ConstructorId(dec_nid, 1), dec_nid, None, dec_ty),
        Nil
        )
        )
        )
        )
        )
        )
        )
    )
}

machine_core_ctors : Unit -> List<C.CoreCtorSig>
machine_core_ctors () = {
    let m_mid = ID.ModuleId(104)
    let i32_t = T.TyNominal(ID.NominalId(m_mid, 5, false), Nil)
    let conv_nid = ID.NominalId(m_mid, 16, false)
    let conv_ty = T.TyNominal(conv_nid, Nil)
    let arith_nid = ID.NominalId(m_mid, 17, false)
    let arith_ty = T.TyNominal(arith_nid, Nil)
    Cons(
        C.CoreCtorSig(ID.ConstructorId(conv_nid, 0), conv_nid, Some(i32_t), conv_ty),
        Cons(
        C.CoreCtorSig(ID.ConstructorId(conv_nid, 1), conv_nid, None, conv_ty),
        Cons(
        C.CoreCtorSig(ID.ConstructorId(arith_nid, 0), arith_nid, Some(i32_t), arith_ty),
        Cons(
        C.CoreCtorSig(ID.ConstructorId(arith_nid, 1), arith_nid, None, arith_ty),
        Cons(C.CoreCtorSig(ID.ConstructorId(arith_nid, 2), arith_nid, None, arith_ty), append((U32.ctor_sigs (), MS.ctor_sigs ())))
        )
        )
        )
    )
}

machine_core_binds : Unit -> List<(ID.BinderId, T.Scheme)>
machine_core_binds () = {
    let int_t = T.ty_int ()
    let unit_t = T.ty_unit ()
    let m_mid = ID.ModuleId(104)
    let i32_t = T.TyNominal(ID.NominalId(m_mid, 5, false), Nil)
    let i32_pair = T.TyTuple(Cons(i32_t, Cons(i32_t, Nil)))
    let conv_ty = T.TyNominal(ID.NominalId(m_mid, 16, false), Nil)
    let arith_ty = T.TyNominal(ID.NominalId(m_mid, 17, false), Nil)
    let fail_row = T.EffectRowTy(Cons(T.EffectInstanceTy(ID.EffectId(m_mid, 1), Nil), Nil), None)
    let tail = Cons(
        (ID.BinderId(m_mid, 6), T.mono_scheme(T.ty_fun_pure((i32_pair, i32_t)))),
        Cons(
        (ID.BinderId(m_mid, 7), T.mono_scheme(T.TyFun(i32_pair, i32_t, fail_row))),
        Cons(
        (ID.BinderId(m_mid, 8), T.mono_scheme(T.TyFun(i32_pair, i32_t, fail_row))),
        Cons(
        (ID.BinderId(m_mid, 9), T.mono_scheme(T.TyFun(i32_pair, i32_t, fail_row))),
        Cons((ID.BinderId(m_mid, 10), T.mono_scheme(T.ty_fun_pure((T.TyFun(unit_t, i32_t, fail_row), arith_ty)))), append((U32.schemes (), append((MS.schemes (), MS.foreign_schemes ())))))
        )
        )
        )
    )
    Cons(
        (ID.BinderId(m_mid, 1), T.mono_scheme(T.ty_fun_pure((int_t, conv_ty)))),
        Cons(
        (ID.BinderId(m_mid, 2), T.mono_scheme(T.ty_fun_pure((i32_t, int_t)))),
        Cons(
        (ID.BinderId(m_mid, 3), T.mono_scheme(T.ty_fun_pure((i32_pair, arith_ty)))),
        Cons(
        (ID.BinderId(m_mid, 4), T.mono_scheme(T.ty_fun_pure((i32_pair, arith_ty)))),
        Cons((ID.BinderId(m_mid, 5), T.mono_scheme(T.ty_fun_pure((i32_pair, arith_ty)))), tail)
        )
        )
        )
    )
}

builtin_core_binds : Unit -> List<(ID.BinderId, T.Scheme)>
builtin_core_binds () = {
    let int_t = T.ty_int ()
    let bool_t = T.ty_bool ()
    let unit_t = T.ty_unit ()
    let str_t = T.ty_string ()
    let bytes_t = T.ty_bytes ()
    let int_pair = T.TyTuple(Cons(int_t, Cons(int_t, Nil)))
    let bytes_pair = T.TyTuple(Cons(bytes_t, Cons(bytes_t, Nil)))
    let bytes_int = T.TyTuple(Cons(bytes_t, Cons(int_t, Nil)))
    let str_pair = T.TyTuple(Cons(str_t, Cons(str_t, Nil)))
    let int_mid = ID.ModuleId(100)
    let split_ty = T.TyNominal(ID.NominalId(int_mid, 1, false), Nil)
    let bytes_mid = ID.ModuleId(101)
    let app_ty = T.TyNominal(ID.NominalId(bytes_mid, 1, false), Nil)
    let rd_ty = T.TyNominal(ID.NominalId(bytes_mid, 2, false), Nil)
    let str_mid = ID.ModuleId(102)
    let dec_ty = T.TyNominal(ID.NominalId(str_mid, 1, false), Nil)
    let str_binds = Cons(
        (ID.BinderId(str_mid, 1), T.mono_scheme(T.ty_fun_pure((str_t, bytes_t)))),
        Cons(
        (ID.BinderId(str_mid, 2), T.mono_scheme(T.ty_fun_pure((bytes_t, dec_ty)))),
        Cons(
        (ID.BinderId(str_mid, 3), T.mono_scheme(T.ty_fun_pure((str_t, int_t)))),
        Cons((ID.BinderId(str_mid, 4), T.mono_scheme(T.ty_fun_pure((str_pair, bool_t)))), machine_core_binds ())
        )
        )
    )
    let bytes_binds = Cons(
        (ID.BinderId(bytes_mid, 1), T.mono_scheme(T.ty_fun_pure((unit_t, bytes_t)))),
        Cons(
        (ID.BinderId(bytes_mid, 2), T.mono_scheme(T.ty_fun_pure((bytes_t, int_t)))),
        Cons(
        (ID.BinderId(bytes_mid, 3), T.mono_scheme(T.ty_fun_pure((bytes_pair, bool_t)))),
        Cons(
        (ID.BinderId(bytes_mid, 4), T.mono_scheme(T.ty_fun_pure((bytes_int, app_ty)))),
        Cons((ID.BinderId(bytes_mid, 5), T.mono_scheme(T.ty_fun_pure((bytes_int, rd_ty)))), str_binds)
        )
        )
        )
    )
    Cons(
        (ID.BinderId(int_mid, 1), T.mono_scheme(T.ty_fun_pure((int_t, split_ty)))),
        Cons(
        (ID.BinderId(int_mid, 2), T.mono_scheme(T.ty_fun_pure((int_pair, int_t)))),
        Cons(
        (ID.BinderId(int_mid, 3), T.mono_scheme(T.ty_fun_pure((int_pair, int_t)))),
        Cons((ID.BinderId(int_mid, 4), T.mono_scheme(T.ty_fun_pure((int_pair, bool_t)))), bytes_binds)
        )
        )
    )
}

has_assumed_error : List<CoreValidationError> -> Bool
has_assumed_error errs = match errs {
    Nil => false
    Cons(CoreValidationError(code, _, _), rest) => match S.equal((code, "core.assumed-denied")) {
        true => true
        false => has_assumed_error(rest)
    }
}

/// Independently validates a linked Core program (AD-0007).
pub validate_program : (C.CoreProgram, Bool) -> ValidationOutcome
validate_program (prog, deny_assumed) = {
    let C.CoreProgram(dialect, ctors, globals, uses_assume, symbols) = prog
    let all_ctors = append((ctors, append((builtin_core_ctors (), machine_core_ctors ()))))
    let binds = append((collect_global_binds((globals, Nil)), builtin_core_binds ()))
    let methods = collect_global_methods((globals, Nil))
    let env = ValEnv(dialect, deny_assumed, all_ctors, binds, methods, symbols)
    let errs0 = validate_foreign_symbols((symbols, Nil, Nil))
    let errs1 = reverse(validate_globals((env, globals, errs0)))
    let errs = match (deny_assumed, uses_assume, has_assumed_error(errs1)) {
        (true, true, false) => Cons(CoreValidationError("contract.assumed", ByteSpan(0, 0), "Explicit assumption is rejected under deny_assumed admission"), errs1)
        _ => errs1
    }
    match errs {
        Nil => Validated(ValidatedCore(prog))
        Cons(_, _) => ValidationFailed(errs)
    }
}


/// Checks the production Unit application against the independently validated binder table.
validate_entry_call : (ValidatedCore, ID.BinderId, T.Ty, T.EffectRowTy, ByteSpan) -> Result<List<CoreValidationError>, C.CoreExpr>
validate_entry_call (vc, bid, result_ty, row, sp) = {
    let ValidatedCore(program) = vc
    let C.CoreProgram(dialect, ctors, globals, _, symbols) = program
    let all_ctors = append((ctors, append((builtin_core_ctors (), machine_core_ctors ()))))
    let binds = append((collect_global_binds((globals, Nil)), builtin_core_binds ()))
    let env = ValEnv(dialect, false, all_ctors, binds, collect_global_methods((globals, Nil)), symbols)
    let prov = C.CoreProvenance(sp, C.OriginSynthetic)
    let unit_ty = T.ty_unit ()
    let main_ty = T.TyFun(unit_ty, result_ty, row)
    let main_ref = C.CExprVal(C.CValVar(bid, main_ty, prov))
    let arg = C.CExprVal(C.CValUnit(unit_ty, prov))
    let entry = C.CExprApp(main_ref, arg, result_ty, prov)
    let errs0 = match FR.native_entry_row((row, symbols)) {
        true => Nil
        false => foreign_error((sp, Nil))
    }
    match reverse(validate_expr((env, entry, errs0))) {
        Nil => Ok(entry)
        errs => Err(errs)
    }
}


find_linked_main : (List<C.CoreGlobal>, ID.ModuleId) -> Option<C.CoreGlobal>
find_linked_main (globals, mid) = match globals {
    Nil => None
    Cons(g, rest) => {
        let C.GlobalFields(bid, name, _, _, _, _) = C.global_fields(g)
        let ID.BinderId(owner, _) = bid
        match ID.module_id_equal((owner, mid)) {
            false => find_linked_main((rest, mid))
            true => match S.equal((name, "main")) {
                true => Some(g)
                false => find_linked_main((rest, mid))
            }
        }
    }
}

/// Produces the validated Unit application used by the native run path.
pub validate_module_entry : (ValidatedCore, ID.ModuleId) -> Result<List<CoreValidationError>, C.CoreExpr>
validate_module_entry (vc, mid) = {
    let ValidatedCore(program) = vc
    let C.CoreProgram(_, _, globals, _, _) = program
    match find_linked_main((globals, mid)) {
        None => Err(Cons(CoreValidationError("core.missing-entry", ByteSpan(0, 0), "The admitted main binder is absent"), Nil))
        Some(g) => validate_linked_main((vc, g))
    }
}

validate_linked_main : (ValidatedCore, C.CoreGlobal) -> Result<List<CoreValidationError>, C.CoreExpr>
validate_linked_main (vc, g) = {
    let C.GlobalFields(bid, _, scheme, _, _, prov) = C.global_fields(g)
    let sp = C.prov_span(prov)
    match scheme {
        T.Scheme(Nil, Nil, T.TyFun(_, cod, row)) => validate_entry_call((vc, bid, cod, row, sp))
        _ => Err(Cons(CoreValidationError("core.type-mismatch", sp, "The admitted main must be an ordinary monomorphic function"), Nil))
    }
}
