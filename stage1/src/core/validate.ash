//! Independent typed Core validator, identity traversal, and validated local transform (AD-0007).
import @builtin.integer as I
import @builtin.string as S
import @std.core.option (Option, None, Some)
import @std.core.ord (Ordering, Lt, compare_int)
import @std.data.list (List, Nil, Cons, append, reverse)
import @stage1.source (ByteSpan)
import @stage1.surface.ast as A
import @stage1.resolve.ids as ID
import @stage1.types.ty as T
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

type ValEnv = ValEnv(C.CoreDialect, Bool, List<C.CoreCtorSig>, List<(ID.BinderId, T.Scheme)>)

lookup_binder : (ID.BinderId, List<(ID.BinderId, T.Scheme)>) -> Option<T.Scheme>
lookup_binder (bid, xs) = match xs {
    Nil => None
    Cons(pair, rest) => {
        let (k, sch) = pair
        match ID.binder_id_equal((k, bid)) {
            true => Some(sch)
            false => lookup_binder((bid, rest))
        }
    }
}

lookup_ctor : (ID.ConstructorId, List<C.CoreCtorSig>) -> Option<C.CoreCtorSig>
lookup_ctor (cid, xs) = match xs {
    Nil => None
    Cons(sig, rest) => {
        let C.CoreCtorSig(other, _, _, _) = sig
        match ID.constructor_id_equal((other, cid)) {
            true => Some(sig)
            false => lookup_ctor((cid, rest))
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
    let errs1 = check_prov((prov, errs))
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
            let ValEnv(_, _, ctors, _) = env
            match lookup_ctor((cid, ctors)) {
                None => (binds, Cons(CoreValidationError("core.unknown-constructor", sp, "Constructor is not registered in Core program"), errs2))
                Some(sig) => {
                    let C.CoreCtorSig(_, _, payload_opt, res_ty) = sig
                    let inst_payload = instantiate_ctor_payload((res_ty, payload_opt, pty))
                    validate_ctor_subpats((env, subpats, inst_payload, sp, binds, errs2))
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
    _ => false
}

check_scheme_instance : (T.Scheme, T.Ty, ByteSpan, List<CoreValidationError>) -> List<CoreValidationError>
check_scheme_instance (sch, found, sp, errs) = {
    let T.Scheme(tvs, _, body_ty) = sch
    match tvs {
        Nil => check_ty_eq((body_ty, found, sp, "core.type-mismatch", "Binder reference type disagrees with binder definition", errs))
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
            let ValEnv(_, _, _, binds) = env
            match lookup_binder((bid, binds)) {
                None => Cons(CoreValidationError("core.unbound-binder", sp, "Reference to unbound Core binder"), errs1)
                Some(sch) => check_scheme_instance((sch, ty, sp, errs1))
            }
        }
        C.CValConstructor(cid, _, _) => {
            let ValEnv(_, _, ctors, _) = env
            match lookup_ctor((cid, ctors)) {
                None => Cons(CoreValidationError("core.unknown-constructor", sp, "Reference to unregistered constructor"), errs1)
                Some(_) => errs1
            }
        }
        C.CValLambda(param_bid, param_name, param_ty, body, lam_ty, _) => validate_lambda((env, param_bid, param_name, param_ty, body, lam_ty, sp, errs1))
    }
}

collect_ev_tvs : (T.Ty, List<ID.TypeVarRecord>) -> List<ID.TypeVarRecord>
collect_ev_tvs (ty, acc) = match ty {
    T.TyVar(tv) => Cons(ID.TypeVarRecord(tv, "", ID.RKindType, ByteSpan(0, 0)), acc)
    T.TyNominal(_, args) => collect_ev_tvs_list((args, acc))
    T.TyApp(f, args) => collect_ev_tvs_list((args, collect_ev_tvs((f, acc))))
    T.TyTuple(xs) => collect_ev_tvs_list((xs, acc))
    T.TyFun(d, c, _) => collect_ev_tvs((c, collect_ev_tvs((d, acc))))
    T.TySupport(_, inner) => collect_ev_tvs((inner, acc))
    _ => acc
}

collect_ev_tvs_list : (List<T.Ty>, List<ID.TypeVarRecord>) -> List<ID.TypeVarRecord>
collect_ev_tvs_list (xs, acc) = match xs {
    Nil => acc
    Cons(x, rest) => collect_ev_tvs_list((rest, collect_ev_tvs((x, acc))))
}

validate_lambda : (ValEnv, ID.BinderId, String, T.Ty, C.CoreExpr, T.Ty, ByteSpan, List<CoreValidationError>) -> List<CoreValidationError>
validate_lambda (env, param_bid, param_name, param_ty, body, lam_ty, sp, errs) = {
    let ValEnv(d, da, ctors, binds) = env
    let param_sch = match S.equal((param_name, "$ev")) {
        true => T.Scheme(collect_ev_tvs((param_ty, Nil)), Nil, param_ty)
        false => T.mono_scheme(param_ty)
    }
    let env2 = ValEnv(d, da, ctors, Cons((param_bid, param_sch), binds))
    let errs1 = validate_expr((env2, body, errs))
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
        let ValEnv(d, da, ctors, binds) = env
        let sp = C.prov_span(prov)
        let errs1 = check_prov((prov, errs))
        let (binds2, errs2) = collect_pat_binders((env, pat, scrut_ty, binds, errs1))
        let errs3 = validate_expr((ValEnv(d, da, ctors, binds2), body, errs2))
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
    let errs1 = validate_expr((env, callee, errs))
    let errs2 = validate_expr((env, arg, errs1))
    match C.core_expr_ty(callee) {
        T.TyFun(dom, cod, _) => {
            let errs3 = check_ty_eq((dom, C.core_expr_ty(arg), sp, "core.application-type", "Application argument type disagrees with callee domain", errs2))
            check_ty_eq((cod, res_ty, sp, "core.application-type", "Application result type disagrees with callee codomain", errs3))
        }
        _ => Cons(CoreValidationError("core.application-type", sp, "Application callee does not have a function type"), errs2)
    }
}

validate_op : (ValEnv, C.CoreOpFamily, ByteSpan, List<CoreValidationError>) -> List<CoreValidationError>
validate_op (env, op, sp, errs) = {
    let ValEnv(dialect, _, _, _) = env
    let errs1 = match dialect {
        C.DialectPure => Cons(CoreValidationError("core.dialect-violation", sp, "Effect operation node is not permitted in DialectPure"), errs)
        C.DialectEffectful => errs
    }
    let C.OpEffectRequest(_, _, _, arg_opt) = op
    match arg_opt {
        None => errs1
        Some(arg) => validate_expr((env, arg, errs1))
    }
}

pub validate_expr : (ValEnv, C.CoreExpr, List<CoreValidationError>) -> List<CoreValidationError>
validate_expr (env, e, errs) = {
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
        C.CExprInfix(_, lhs, rhs, _, _) => validate_expr((env, rhs, validate_expr((env, lhs, errs1))))
        C.CExprLet(pat, rhs, body, ty, _) => {
            let ValEnv(d, da, ctors, binds) = env
            let errs2 = validate_expr((env, rhs, errs1))
            let (binds2, errs3) = collect_pat_binders((env, pat, C.core_expr_ty(rhs), binds, errs2))
            let errs4 = validate_expr((ValEnv(d, da, ctors, binds2), body, errs3))
            check_ty_eq((ty, C.core_expr_ty(body), sp, "core.type-mismatch", "Let expression type disagrees with body type", errs4))
        }
        C.CExprLetRec(defs, body, ty, _) => {
            let ValEnv(d, da, ctors, binds) = env
            let env2 = ValEnv(d, da, ctors, collect_rec_binds((defs, binds)))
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
            let ValEnv(_, deny_assumed, _, _) = env
            match deny_assumed {
                true => Cons(CoreValidationError("core.assumed-denied", sp, "Explicit assumption is rejected under deny_assumed admission"), errs1)
                false => errs1
            }
        }
        C.CExprOp(op, _, _) => validate_op((env, op, sp, errs1))
    }
}

collect_global_binds : (List<C.CoreGlobal>, List<(ID.BinderId, T.Scheme)>) -> List<(ID.BinderId, T.Scheme)>
collect_global_binds (gs, acc) = match gs {
    Nil => acc
    Cons(g, rest) => {
        let C.CoreGlobal(bid, _, sch, _, _, _) = g
        collect_global_binds((rest, Cons((bid, sch), acc)))
    }
}

validate_globals : (ValEnv, List<C.CoreGlobal>, List<CoreValidationError>) -> List<CoreValidationError>
validate_globals (env, gs, errs) = match gs {
    Nil => errs
    Cons(g, rest) => {
        let C.CoreGlobal(_, _, sch, body, _, prov) = g
        let T.Scheme(_, _, ty) = sch
        let sp = C.prov_span(prov)
        let errs1 = check_prov((prov, errs))
        let errs2 = validate_expr((env, body, errs1))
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
        Cons(C.CoreCtorSig(ID.ConstructorId(arith_nid, 2), arith_nid, None, arith_ty), Nil)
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
        Cons((ID.BinderId(m_mid, 10), T.mono_scheme(T.ty_fun_pure((T.TyFun(unit_t, i32_t, fail_row), arith_ty)))), Nil)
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

/// Independently validates a linked Core program (AD-0007).
pub validate_program : (C.CoreProgram, Bool) -> ValidationOutcome
validate_program (prog, deny_assumed) = {
    let C.CoreProgram(dialect, ctors, globals, _) = prog
    let all_ctors = append((ctors, append((builtin_core_ctors (), machine_core_ctors ()))))
    let binds = append((collect_global_binds((globals, Nil)), builtin_core_binds ()))
    let env = ValEnv(dialect, deny_assumed, all_ctors, binds)
    let errs = reverse(validate_globals((env, globals, Nil)))
    match errs {
        Nil => Validated(ValidatedCore(prog))
        Cons(_, _) => ValidationFailed(errs)
    }
}
