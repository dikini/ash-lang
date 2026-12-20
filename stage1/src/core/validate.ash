//! Independent typed Core validator, identity traversal, and validated local transform (AD-0007).
import @builtin.integer as I
import @builtin.string as S
import @std.core.option (Option, None, Some)
import @std.core.result (Result, Ok, Err)
import @std.core.ord (Ordering, Lt, compare_int)
import @std.data.list (List, Nil, Cons, append, reverse, length)
import @stage1.source (ByteSpan)
import @stage1.surface.ast as A
import @stage1.resolve.ids as ID
import @stage1.types.ty as T
import @stage1.types.qual as Q
import @stage1.types.compiler_syntax as Syntax
import @stage1.types.machine_scalars as MS
import @stage1.types.float_literal as Float
import @std.text.format (parse_int, int_to_string)
import @stage1.types.foreign as FR
import @stage1.types.unify as U
import @stage1.core.core as C
import @stage1.core.qualified as CQ
import @stage1.core.names as N
import @stage1.core.transform as X

/// Structured Core validation failure.
pub type CoreValidationError = CoreValidationError(String, ByteSpan, String)

/// Witness wrapper produced only by `validate_program`.
pub type ValidatedCore = ValidatedCore(C.CoreProgram)

/// Outcome of independent Core validation.
pub type ValidationOutcome =
    Validated(ValidatedCore)
    | ValidationFailed(List<CoreValidationError>)

type ValEnv = ValEnv(C.CoreDialect, Bool, List<C.CoreCtorSig>, List<(ID.BinderId, T.Scheme)>, List<(ID.BinderId, ID.ImplMethodId)>, List<C.CoreForeignSymbol>, U.Subst)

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
ordinary_type (T.TyQualified(ty, _, _)) = ordinary_type(ty)
ordinary_type (T.TyFun(dom, cod, T.EffectRowTy(instances, _), _)) = match ordinary_types(Cons(dom, Cons(cod, Nil))) {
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
valid_evidence_spine (T.TyFun(dom, cod, T.EffectRowTy(instances, _), _)) = {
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

instantiate_ctor_payload : (U.Subst, T.Ty, Option<T.Ty>, T.Ty) -> Option<T.Ty>
instantiate_ctor_payload (sub, res_ty, payload_opt, scrut_ty) = match payload_opt {
    None => None
    Some(pty) => match res_ty {
        T.TyNominal(_, res_args) => match T.unqualify_ty(scrut_ty) {
            T.TyNominal(_, scrut_args) => Some(U.subst_tv_ty_with_support((sub, zip_ctor_tv_args((res_args, scrut_args)), Nil, pty)))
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
    let errs1 = check_ordinary_type((pty, sp, check_registered_type((env, pty, sp, check_prov((prov, errs))))))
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
            let ValEnv(_, _, ctors, _, _, _, sub) = env
            match lookup_ctor((cid, ctors)) {
                None => (binds, Cons(CoreValidationError("core.unknown-constructor", sp, "Constructor is not registered in Core program"), errs2))
                Some(sig) => {
                    let C.CoreCtorSig(_, _, payload_opt, res_ty) = sig
                    let inst_payload = instantiate_ctor_payload((sub, res_ty, payload_opt, pty))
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
row_has_meta (T.EffectRowTy(instances, tail)) = match tail {
    Some(T.TailMeta(_)) => true
    _ => instances_have_meta(instances)
}

instances_have_meta : List<T.EffectInstanceTy> -> Bool
instances_have_meta instances = match instances {
    Nil => false
    Cons(inst, rest) => {
        let T.EffectInstanceTy(_, args) = inst
        match ty_list_has_error_or_meta(args) {
            true => true
            false => instances_have_meta(rest)
        }
    }
}

scope_has_meta : Q.ScopeAtom -> Bool
scope_has_meta scope = match scope {
    Q.ScopeMeta(_) => true
    _ => false
}

support_has_meta : List<Q.SupportAtom> -> Bool
support_has_meta support = match support {
    Nil => false
    Cons(atom, rest) => match atom {
        Q.SupTypeMeta(_) => true
        Q.SupScope(scope) => match scope_has_meta(scope) {
            true => true
            false => support_has_meta(rest)
        }
        _ => support_has_meta(rest)
    }
}

steps_have_meta : List<Q.AuthorityStep> -> Bool
steps_have_meta steps = match steps {
    Nil => false
    Cons(step, rest) => {
        let Q.AuthorityStep(scope, _, _) = step
        match scope_has_meta(scope) {
            true => true
            false => steps_have_meta(rest)
        }
    }
}

pairs_have_meta : List<(Q.ScopeAtom, Q.ScopeAtom)> -> Bool
pairs_have_meta pairs = match pairs {
    Nil => false
    Cons((left, right), rest) => match (scope_has_meta(left), scope_has_meta(right)) {
        (false, false) => pairs_have_meta(rest)
        _ => true
    }
}

authority_has_meta : Q.AuthorityContract -> Bool
authority_has_meta (Q.AuthorityContract(steps, pairs)) = match steps_have_meta(steps) {
    true => true
    false => pairs_have_meta(pairs)
}

ty_has_error_or_meta : T.Ty -> Bool
ty_has_error_or_meta ty = match ty {
    T.TyTrace(atoms) => U.trace_has_meta(atoms)
    T.TyDimension(terms) => U.dimension_has_meta(terms)
    T.TyError => true
    T.TyMeta(_) => true
    T.TyNominal(_, args) => ty_list_has_error_or_meta(args)
    T.TyApp(f, args) => match ty_has_error_or_meta(f) {
        true => true
        false => ty_list_has_error_or_meta(args)
    }
    T.TyTuple(elems) => ty_list_has_error_or_meta(elems)
    T.TyFun(dom, cod, eff, auth) => function_has_meta((dom, cod, eff, auth))
    T.TyQualified(inner, _, sup) => match support_has_meta(sup) {
        true => true
        false => ty_has_error_or_meta(inner)
    }
    T.TyEvidence(_, args, _, body) => match ty_list_has_error_or_meta(args) {
        true => true
        false => ty_has_error_or_meta(body)
    }
    _ => false
}

function_has_meta : (T.Ty, T.Ty, T.EffectRowTy, Q.AuthorityContract) -> Bool
function_has_meta (dom, cod, row, auth) = match ty_list_has_error_or_meta(Cons(dom, Cons(cod, Nil))) {
    true => true
    false => match row_has_meta(row) {
        true => true
        false => authority_has_meta(auth)
    }
}

check_instantiation_usage : (U.Subst, ByteSpan, List<CoreValidationError>) -> List<CoreValidationError>
check_instantiation_usage (sub, sp, errs) = match U.restricted_instantiation_spans(sub) {
    Nil => match U.index_instance_valid(sub) {
        true => errs
        false => Cons(CoreValidationError("core.validation.node-type", sp, "Indexed actual instantiates an index-free formal"), errs)
    }
    Cons(_, _) => Cons(CoreValidationError("core.validation.node-type", sp, "Restricted type actual instantiates an unrestricted formal"), errs)
}

check_poly_instance : (U.Subst, T.Scheme, T.Ty, ByteSpan, List<CoreValidationError>) -> List<CoreValidationError>
check_poly_instance (sub, sch, found, sp, errs) = {
    let (inst_ty, _, _) = U.instantiate_scheme((sch, 1000000))
    let T.Scheme(tvs, _, _) = sch
    let checked_sub = U.require_formal_indices((U.require_unrestricted_formals((sub, tvs, 1000000, sp)), tvs, 1000000, sp))
    match U.unify_at((checked_sub, inst_ty, found, sp)) {
        U.UnifyOk(next) => check_poly_index_equations((next, sp, errs))
        U.UnifyIndexResource => Cons(CoreValidationError("internal.resource.type-work", sp, "Algebraic index structural work limit exceeded"), errs)
        _ => match U.safe_value_restriction((checked_sub, inst_ty, found)) {
            Some(next) => check_instantiation_usage((next, sp, errs))
            None => Cons(CoreValidationError("core.type-mismatch", sp, "Binder reference type is not an instance of binder scheme"), errs)
        }
    }
}

check_poly_index_equations : (U.Subst, ByteSpan, List<CoreValidationError>) -> List<CoreValidationError>
check_poly_index_equations (sub, sp, errs) = {
    let (settled, failures) = U.discharge_indices(sub)
    match failures {
        Nil => check_instantiation_usage((settled, sp, errs))
        Cons(T.TypeDiagnostic(code, origin, _, _, _, help), _) => Cons(CoreValidationError(code, origin, help), errs)
    }
}

check_scheme_instance : (U.Subst, T.Scheme, T.Ty, ByteSpan, List<CoreValidationError>) -> List<CoreValidationError>
check_scheme_instance (sub, sch, found, sp, errs) = {
    let T.Scheme(tvs, _, body_ty) = sch
    match tvs {
        Nil => check_bound_type((sub, body_ty, found, sp, errs))
        Cons(_, _) => match ty_has_error_or_meta(found) {
            true => Cons(CoreValidationError("core.type-mismatch", sp, "Polymorphic binder reference type cannot contain TyError or unzonked TyMeta"), errs)
            false => check_poly_instance((sub, sch, found, sp, errs))
        }
    }
}

check_bound_type : (U.Subst, T.Ty, T.Ty, ByteSpan, List<CoreValidationError>) -> List<CoreValidationError>
check_bound_type (sub, bound, found, sp, errs) = match bound {
    T.TyEvidence(mid, args, tvs, body) => match found {
        T.TyEvidence(other, actual, other_tvs, other_body) => check_forwarded_evidence((sub, mid, args, tvs, body, other, actual, other_tvs, other_body, sp, errs))
        _ => check_scheme_instance((U.require_method_indices((sub, tvs)), T.Scheme(tvs, Nil, body), found, sp, errs))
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

check_forwarded_evidence : (U.Subst, ID.MethodId, List<T.Ty>, List<ID.TypeVarRecord>, T.Ty, ID.MethodId, List<T.Ty>, List<ID.TypeVarRecord>, T.Ty, ByteSpan, List<CoreValidationError>) -> List<CoreValidationError>
check_forwarded_evidence (sub, mid, args, tvs, body, other, actual, other_tvs, other_body, sp, errs) = {
    let mismatch = Cons(CoreValidationError("core.type-mismatch", sp, "Forwarded evidence disagrees with binder scheme"), errs)
    match (ID.method_id_equal((mid, other)), U.ty_list_equal((args, actual))) {
        (true, true) => match evidence_renaming((other_tvs, tvs, Nil, Nil)) {
            None => mismatch
            Some((ts, rs)) => check_ty_eq((body, U.subst_tv_ty_with_support((sub, ts, rs, other_body)), sp, "core.type-mismatch", "Forwarded evidence disagrees with binder scheme", errs))
        }
        _ => mismatch
    }
}


validate_float_bits : (String, T.Ty, ByteSpan, List<CoreValidationError>) -> List<CoreValidationError>
validate_float_bits (bits, ty, sp, errs) = match (Float.float_tag(ty), parse_int(bits)) {
    (Some(tag), Some(n)) => {
        let limit = match I.equal((tag, 11)) {
            true => 2139095040
            _ => 9218868437227405312
        }
        match (compare_int((n, 0)), compare_int((n, limit)), S.equal((bits, int_to_string(n)))) {
            (Lt, _, _) => Cons(CoreValidationError("core.invalid-literal", sp, "Float literal bits must encode a finite nonnegative value"), errs)
            (_, Lt, true) => errs
            _ => Cons(CoreValidationError("core.invalid-literal", sp, "Float literal bits must encode a finite nonnegative value"), errs)
        }
    }
    _ => Cons(CoreValidationError("core.invalid-literal", sp, "Float literal requires canonical width and exact bits"), errs)
}

validate_val : (ValEnv, C.CoreValue, List<CoreValidationError>) -> List<CoreValidationError>
validate_val (env, v, errs) = {
    let prov = C.core_val_prov(v)
    let sp = C.prov_span(prov)
    let errs1 = check_prov((prov, errs))
    match v {
        C.CValInt(_, ty, _) => check_ty_eq((T.ty_int (), ty, sp, "core.type-mismatch", "Int literal node must have Int type", errs1))
        C.CValFloat(bits, ty, _) => validate_float_bits((bits, ty, sp, errs1))
        C.CValString(_, ty, _) => check_ty_eq((T.ty_string (), ty, sp, "core.type-mismatch", "String literal node must have String type", errs1))
        C.CValBool(_, ty, _) => check_ty_eq((T.ty_bool (), ty, sp, "core.type-mismatch", "Bool literal node must have Bool type", errs1))
        C.CValUnit(ty, _) => check_ty_eq((T.ty_unit (), ty, sp, "core.type-mismatch", "Unit literal node must have Unit type", errs1))
        C.CValVar(bid, ty, _) => {
            let ValEnv(_, _, _, binds, _, _, sub) = env
            match lookup_binder((bid, binds)) {
                None => Cons(CoreValidationError("core.unbound-binder", sp, "Reference to unbound Core binder"), errs1)
                Some(sch) => check_scheme_instance((sub, sch, ty, sp, errs1))
            }
        }
        C.CValConstructor(cid, ty, _) => {
            let ValEnv(_, _, ctors, _, _, _, sub) = env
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
    let ValEnv(d, da, ctors, binds, methods, symbols, sub) = env
    let param_sch = T.mono_scheme(param_ty)
    let env2 = ValEnv(d, da, ctors, Cons((param_bid, param_sch), binds), methods, symbols, sub)
    let errs1 = match S.equal((param_name, "$ev")) {
        true => validate_global_body((env2, body, errs))
        false => validate_expr((env2, body, check_ordinary_type((param_ty, sp, errs))))
    }
    let body_ty = C.core_expr_ty(body)
    match T.unqualify_ty(lam_ty) {
        T.TyFun(dom, cod, _, _) => {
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
        let ValEnv(d, da, ctors, binds, methods, symbols, sub) = env
        let sp = C.prov_span(prov)
        let errs1 = check_prov((prov, errs))
        let (binds2, errs2) = collect_pat_binders((env, pat, scrut_ty, binds, errs1))
        let errs3 = validate_expr((ValEnv(d, da, ctors, binds2, methods, symbols, sub), body, errs2))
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
    match T.unqualify_ty(C.core_expr_ty(callee)) {
        T.TyFun(dom, cod, _, _) => {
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
        let ValEnv(_, _, _, binds, _, _, sub) = env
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
    let ValEnv(_, _, _, binds, _, _, sub) = env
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

foreign_scope_params : List<ID.TypeVarRecord> -> Bool
foreign_scope_params ps = match ps {
    Nil => true
    Cons(p, rest) => {
        let ID.TypeVarRecord(_, _, kind, _) = p
        match ID.kind_equal((kind, ID.RKindScope)) {
            true => foreign_scope_params(rest)
            false => false
        }
    }
}

foreign_name_declared : (ID.TypeVariableId, List<ID.TypeVarRecord>) -> Bool
foreign_name_declared (tv, ps) = match ps {
    Nil => false
    Cons(p, rest) => {
        let ID.TypeVarRecord(other, _, _, _) = p
        match ID.type_var_id_equal((tv, other)) {
            true => true
            false => foreign_name_declared((tv, rest))
        }
    }
}

foreign_names_declared : (List<Q.SupportAtom>, List<ID.TypeVarRecord>) -> Bool
foreign_names_declared (names, ps) = match names {
    Nil => true
    Cons(name, rest) => match name {
        Q.SupTypeParam(tv) => match foreign_name_declared((tv, ps)) {
            true => foreign_names_declared((rest, ps))
            false => false
        }
        _ => false
    }
}

foreign_symbol_authority_valid : (List<ID.TypeVarRecord>, T.Ty, T.Ty, Q.AuthorityContract) -> Bool
foreign_symbol_authority_valid (ps, dom, res, auth) = {
    let ty = T.TyFun(dom, res, T.pure_row (), auth)
    match (foreign_scope_params(ps), foreign_names_declared((N.type_names((false, ty)), ps))) {
        (true, true) => match CQ.authority_contract_valid(auth) {
            true => U.ty_equal((ty, U.form_authority_type((ps, ty))))
            false => false
        }
        _ => false
    }
}

valid_symbol_slots : (List<ID.NominalId>, String, String, List<ID.TypeVarRecord>, T.Ty, T.Ty, Q.AuthorityContract) -> Bool
valid_symbol_slots (abs_ids, profile, link, tvs, dom, res, auth) = {
    let has_scopes = match tvs {
        Nil => match Q.is_empty_authority(auth) {
            true => false
            false => true
        }
        Cons(_, _) => true
    }
    match (S.equal((profile, FR.supported_profile ())), foreign_symbol_authority_valid((tvs, dom, res, auth))) {
        (true, true) => match FR.is_valid_link_name(link) {
            false => false
            true => match FR.is_valid_foreign_domain((dom, has_scopes, abs_ids)) {
                false => false
                true => FR.is_valid_foreign_result((res, has_scopes, abs_ids))
            }
        }
        _ => false
    }
}

validate_foreign_symbols : (List<ID.NominalId>, List<C.CoreForeignSymbol>, List<C.CoreForeignSymbol>, List<CoreValidationError>) -> List<CoreValidationError>
validate_foreign_symbols (abs_ids, symbols, seen, errs) = match symbols {
    Nil => errs
    Cons(sym, rest) => {
        let C.CoreForeignSymbol(eid, _, profile, link, tvs, dom, res, auth, prov) = sym
        let sp = C.prov_span(prov)
        let next = match valid_symbol_slots((abs_ids, profile, link, tvs, dom, res, auth)) {
            false => foreign_error((sp, errs))
            true => match FR.lookup_foreign_symbol((eid, seen)) {
                None => errs
                Some(_) => foreign_error((sp, errs))
            }
        }
        validate_foreign_symbols((abs_ids, rest, Cons(sym, seen), next))
    }
}

valid_foreign_operation : (ID.EffectId, ID.OperationId) -> Bool
valid_foreign_operation (eid, ID.OperationId(owner, ord)) = match ID.effect_id_equal((eid, owner)) {
    true => I.equal((ord, 0))
    false => false
}

scope_actuals_match : (List<ID.TypeVarRecord>, List<T.Ty>) -> Bool
scope_actuals_match (params, actuals) = match params {
    Nil => match actuals {
        Nil => true
        Cons(_, _) => false
    }
    Cons(param, rest) => match actuals {
        Nil => false
        Cons(ty, more) => match scope_actual_valid((param, ty)) {
            true => scope_actuals_match((rest, more))
            false => false
        }
    }
}

scope_actual_valid : (ID.TypeVarRecord, T.Ty) -> Bool
scope_actual_valid (param, ty) = {
    let ID.TypeVarRecord(_, _, kind, _) = param
    match kind {
        ID.RKindScope => match ty {
            T.TyVar(_) => true
            T.TyNominal(nid, Nil) => {
                let ID.NominalId(_, _, lexical) = nid
                lexical
            }
            _ => false
        }
        _ => false
    }
}

validate_foreign_request : (ValEnv, ID.EffectId, List<T.Ty>, ID.OperationId, C.CoreExpr, T.Ty, ByteSpan, List<CoreValidationError>) -> List<CoreValidationError>
validate_foreign_request (env, eid, actuals, oid, arg, result, sp, errs) = {
    let ValEnv(_, _, _, _, _, symbols, sub) = env
    let errs1 = validate_expr((env, arg, errs))
    match FR.lookup_foreign_symbol((eid, symbols)) {
        None => foreign_error((sp, errs1))
        Some(sym) => match valid_foreign_operation((eid, oid)) {
            false => foreign_error((sp, errs1))
            true => validate_foreign_actuals((sub, sym, actuals, arg, result, sp, errs1))
        }
    }
}

validate_foreign_actuals : (U.Subst, C.CoreForeignSymbol, List<T.Ty>, C.CoreExpr, T.Ty, ByteSpan, List<CoreValidationError>) -> List<CoreValidationError>
validate_foreign_actuals (sub, sym, actuals, arg, result, sp, errs) = {
    let C.CoreForeignSymbol(_, _, _, _, params, dom, res, _, _) = sym
    match scope_actuals_match((params, actuals)) {
        false => foreign_error((sp, errs))
        true => {
            let mapping = CQ.scope_actual_map((params, actuals))
            let domain = U.subst_tv_ty_with_support((sub, mapping, Nil, dom))
            let codomain = U.subst_tv_ty_with_support((sub, mapping, Nil, res))
            let errs1 = check_ty_eq((domain, C.core_expr_ty(arg), sp, "core.foreign-contract", "Foreign request argument does not match ABI", errs))
            check_ty_eq((codomain, result, sp, "core.foreign-contract", "Foreign request result does not match ABI", errs1))
        }
    }
}

validate_effect_request : (ValEnv, ID.EffectId, List<T.Ty>, Option<C.CoreExpr>, ByteSpan, List<CoreValidationError>) -> List<CoreValidationError>
validate_effect_request (env, eid, args, arg_opt, sp, errs) = {
    let ValEnv(_, _, _, _, _, symbols, sub) = env
    let errs1 = match FR.lookup_foreign_symbol((eid, symbols)) {
        None => errs
        Some(_) => foreign_error((sp, errs))
    }
    let errs2 = match ordinary_types(args) {
        true => errs1
        false => position_error((sp, errs1))
    }
    let errs3 = match U.core_index_key_valid((sub, args)) {
        true => errs2
        false => Cons(CoreValidationError("core.validation.registry", sp, "Effect argument is not index-free"), errs2)
    }
    match arg_opt {
        None => errs3
        Some(arg) => validate_expr((env, arg, errs3))
    }
}

validate_op : (ValEnv, C.CoreOpFamily, T.Ty, ByteSpan, List<CoreValidationError>) -> List<CoreValidationError>
validate_op (env, op, result, sp, errs) = {
    let ValEnv(dialect, _, _, _, _, _, _) = env
    let errs1 = match dialect {
        C.DialectPure => Cons(CoreValidationError("core.dialect-violation", sp, "Effect operation node is not permitted in DialectPure"), errs)
        C.DialectEffectful => errs
    }
    match op {
        C.OpEffectRequest(eid, args, _, arg_opt) => validate_effect_request((env, eid, args, arg_opt, sp, errs1))
        C.OpForeignRequest(eid, actuals, oid, arg) => validate_foreign_request((env, eid, actuals, oid, arg, result, sp, errs1))
        C.OpNativeInterpret(_, body) => validate_expr((env, body, Cons(CoreValidationError("core.validation.scope", sp, "Native interpretation is not directly owned by its lexical Scope"), errs1)))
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
check_evidence_producer (ValEnv(_, _, _, _, methods, _, _), method, expr, sp, errs) = match evidence_producer(expr) {
    Some(bid) => match method_at_binder((bid, method, methods)) {
        true => errs
        false => Cons(CoreValidationError("core.evidence-producer", sp, "Adapter references a different implementation method"), errs)
    }
    None => Cons(CoreValidationError("core.evidence-producer", sp, "Adapter must apply prerequisites to a checked implementation method"), errs)
}

validate_evidence : (ValEnv, ID.ImplMethodId, C.CoreExpr, T.Ty, ByteSpan, List<CoreValidationError>) -> List<CoreValidationError>
validate_evidence (env, method, expr, ty, sp, errs) = {
    let ID.ImplMethodId(_, mid) = method
    let scoped = match ty {
        T.TyEvidence(_, _, params, _) => extend_val_method_rigids((env, params))
        _ => env
    }
    let errs1 = validate_expr((scoped, expr, errs))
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
    let ValEnv(d, da, ctors, binds, methods, symbols, sub) = env
    let scoped = match bound {
        T.TyEvidence(_, _, params, _) => extend_val_method_rigids((env, params))
        _ => env
    }
    let errs1 = validate_expr((scoped, rhs, errs))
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
    let next = ValEnv(d, da, ctors, Cons((bid, T.mono_scheme(bound)), binds), methods, symbols, sub)
    let errs4 = validate_expr((next, body, errs3))
    check_ty_eq((ty, C.core_expr_ty(body), sp, "core.type-mismatch", "Lexical method let type disagrees with its body", errs4))
}

pub validate_let : (ValEnv, C.CorePattern, C.CoreExpr, C.CoreExpr, T.Ty, ByteSpan, List<CoreValidationError>) -> List<CoreValidationError>
validate_let (env, pat, rhs, body, ty, sp, errs) = {
    let ValEnv(d, da, ctors, binds, methods, symbols, sub) = env
    let (binds2, errs2) = validate_let_binding((env, pat, rhs, binds, errs))
    let errs3 = validate_expr((ValEnv(d, da, ctors, binds2, methods, symbols, sub), body, errs2))
    check_ty_eq((ty, C.core_expr_ty(body), sp, "core.type-mismatch", "Let expression type disagrees with body type", errs3))
}

validate_let_binding : (ValEnv, C.CorePattern, C.CoreExpr, List<(ID.BinderId, T.Scheme)>, List<CoreValidationError>) -> (List<(ID.BinderId, T.Scheme)>, List<CoreValidationError>)
validate_let_binding (env, pat, rhs, binds, errs) = match pat {
    C.CPatVar(bid, _, _, _) => {
        let ValEnv(_, _, _, _, _, _, sub) = env
        match lookup_binder((bid, U.local_index_schemes(sub))) {
            Some(scheme) => validate_generalized_binding((env, bid, scheme, pat, rhs, binds, errs))
            None => ordinary_let_binding((env, pat, rhs, binds, errs))
        }
    }
    _ => ordinary_let_binding((env, pat, rhs, binds, errs))
}

ordinary_let_binding : (ValEnv, C.CorePattern, C.CoreExpr, List<(ID.BinderId, T.Scheme)>, List<CoreValidationError>) -> (List<(ID.BinderId, T.Scheme)>, List<CoreValidationError>)
ordinary_let_binding (env, pat, rhs, binds, errs) = collect_pat_binders((env, pat, C.core_expr_ty(rhs), binds, validate_expr((env, rhs, errs))))

validate_generalized_binding : (ValEnv, ID.BinderId, T.Scheme, C.CorePattern, C.CoreExpr, List<(ID.BinderId, T.Scheme)>, List<CoreValidationError>) -> (List<(ID.BinderId, T.Scheme)>, List<CoreValidationError>)
validate_generalized_binding (env, bid, scheme, pat, rhs, binds, errs) = {
    let T.Scheme(params, constraints, ty) = scheme
    let ValEnv(_, _, _, _, _, _, sub) = env
    let valid_shape = generalized_binding_shape((sub, params, constraints, rhs, ty))
    let sp = C.prov_span(C.core_pat_prov(pat))
    let checked = match valid_shape {
        true => errs
        false => Cons(CoreValidationError("core.validation.node-type", sp, "Invalid local index scheme"), errs)
    }
    let scoped = extend_val_rigids((env, params))
    let (_, checked_rhs) = ordinary_let_binding((scoped, pat, rhs, binds, checked))
    let checked_ty = check_ty_eq((ty, C.core_pat_ty(pat), sp, "core.type-mismatch", "Local scheme disagrees with binding type", checked_rhs))
    (Cons((bid, scheme), binds), checked_ty)
}

generalized_binding_shape : (U.Subst, List<ID.TypeVarRecord>, List<T.ConstraintTy>, C.CoreExpr, T.Ty) -> Bool
generalized_binding_shape (sub, params, constraints, rhs, ty) = match constraints {
    Cons(_, _) => false
    Nil => match rhs {
        C.CExprVal(C.CValLambda(_, _, _, _, _, _)) => match params {
            Nil => false
            _ => fixed_index_params((sub, params, ty))
        }
        _ => false
    }
}

fixed_index_params : (U.Subst, List<ID.TypeVarRecord>, T.Ty) -> Bool
fixed_index_params (sub, params, ty) = match params {
    Nil => true
    Cons(param, rest) => {
        let ID.TypeVarRecord(tv, _, kind, _) = param
        let present = U.index_parameter_occurs((tv, ty))
        match (is_fixed_index_kind(kind), U.rigid_kind((sub, tv)), present) {
            (true, None, true) => fixed_index_params((U.extend_rigid_kinds((sub, Cons(param, Nil))), rest, ty))
            _ => false
        }
    }
}

validate_expr : (ValEnv, C.CoreExpr, List<CoreValidationError>) -> List<CoreValidationError>
validate_expr (env, e, errs) = {
    let sp = C.prov_span(C.core_expr_prov(e))
    validate_node((env, e, check_ordinary_type((C.core_expr_ty(e), sp, errs))))
}

validate_node : (ValEnv, C.CoreExpr, List<CoreValidationError>) -> List<CoreValidationError>
validate_node (env, e, previous) = {
    let prov = C.core_expr_prov(e)
    let sp = C.prov_span(prov)
    let errs = check_registered_type((env, C.core_expr_ty(e), sp, previous))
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
        C.CExprLet(pat, rhs, body, ty, _) => validate_let((env, pat, rhs, body, ty, sp, errs1))
        C.CExprLetMethod(_, mid, bid, bound, rhs, body, ty, _) => validate_lexical_method((env, mid, bid, bound, rhs, body, ty, sp, errs1))
        C.CExprLetRec(defs, body, ty, _) => {
            let ValEnv(d, da, ctors, binds, methods, symbols, sub) = env
            let env2 = ValEnv(d, da, ctors, collect_rec_binds((defs, binds)), methods, symbols, sub)
            let errs2 = validate_rec_defs((env2, defs, errs1))
            let errs3 = validate_expr((env2, body, errs2))
            check_ty_eq((ty, C.core_expr_ty(body), sp, "core.type-mismatch", "Let-rec expression type disagrees with body type", errs3))
        }
        C.CExprMatch(scrut, arms, ty, _) => {
            let errs2 = validate_expr((env, scrut, errs1))
            validate_arms((env, C.core_expr_ty(scrut), ty, arms, errs2))
        }
        C.CExprScope(sid, body, ty, _) => validate_scope_body((env, sid, body, ty, sp, errs1))
        C.CExprMethodCall(_, _, args, _, _) => {
            let (_, errs2) = validate_expr_list((env, args, errs1))
            errs2
        }
        C.CExprHole(_, _, _) => errs1
        C.CExprAssume(_, _) => {
            let ValEnv(_, deny_assumed, _, _, _, _, _) = env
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

extend_val_rigids : (ValEnv, List<ID.TypeVarRecord>) -> ValEnv
extend_val_rigids (env, params) = {
    let ValEnv(d, da, ctors, binds, methods, symbols, sub) = env
    ValEnv(d, da, ctors, binds, methods, symbols, U.extend_rigid_kinds((sub, params)))
}

extend_val_method_rigids : (ValEnv, List<ID.TypeVarRecord>) -> ValEnv
extend_val_method_rigids (env, params) = {
    let ValEnv(d, da, ctors, binds, methods, symbols, sub) = extend_val_rigids((env, params))
    ValEnv(d, da, ctors, binds, methods, symbols, U.require_method_indices((sub, params)))
}

check_registered_constraints : (ValEnv, List<T.ConstraintTy>, List<CoreValidationError>) -> List<CoreValidationError>
check_registered_constraints (env, constraints, errs) = match constraints {
    Nil => errs
    Cons(T.ConstraintTy(_, args, sp), rest) => {
        let ValEnv(_, _, _, _, _, _, sub) = env
        let checked = match U.core_index_key_valid((sub, args)) {
            true => errs
            false => Cons(CoreValidationError("core.validation.registry", sp, "Interface argument is not index-free"), errs)
        }
        check_registered_constraints((env, rest, checked))
    }
}

validate_globals : (ValEnv, List<C.CoreGlobal>, List<CoreValidationError>) -> List<CoreValidationError>
validate_globals (env, gs, errs) = match gs {
    Nil => errs
    Cons(g, rest) => {
        let C.GlobalFields(_, _, sch, body, _, prov) = C.global_fields(g)
        let T.Scheme(params, constraints, ty) = sch
        let scoped = extend_val_rigids((env, params))
        let sp = C.prov_span(prov)
        let errs1 = check_registered_type((scoped, ty, sp, check_prov((prov, errs))))
        let checked = check_registered_constraints((scoped, constraints, errs1))
        let errs2 = validate_global_body((scoped, body, checked))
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

/// Canonical constructor signatures shared by the independent validator and evaluator.
pub builtin_ctor_sigs : Unit -> List<C.CoreCtorSig>
builtin_ctor_sigs () = append((builtin_core_ctors (), MS.machine_ctor_sigs ()))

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
        Cons((ID.BinderId(str_mid, 4), T.mono_scheme(T.ty_fun_pure((str_pair, bool_t)))), append((MS.machine_schemes (), MS.foreign_schemes ())))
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

qual_errors_to_val : (List<CQ.QualError>, List<CoreValidationError>) -> List<CoreValidationError>
qual_errors_to_val (qerrs, acc) = match qerrs {
    Nil => acc
    Cons(CQ.QualError(code, sp, msg), rest) => {
        let core_code = match S.equal((code, "type.scope-escape")) {
            true => "core.validation.scope"
            false => "core.validation.node-type"
        }
        qual_errors_to_val((rest, Cons(CoreValidationError(core_code, sp, msg), acc)))
    }
}

builtin_nominal_exports : List<ID.NominalExport> -> List<U.NominalSupport>
builtin_nominal_exports exports = match exports {
    Nil => Nil
    Cons(export, rest) => {
        let ID.NominalExport(_, nid, _, params, _, category, _) = export
        Cons(U.NominalSupport(nid, params, Nil, Q.UUnrestricted, category), builtin_nominal_exports(rest))
    }
}

builtin_nominal_templates : List<ID.ModuleSummary> -> List<U.NominalSupport>
builtin_nominal_templates summaries = match summaries {
    Nil => Nil
    Cons(summary, rest) => {
        let ID.ModuleSummary(_, _, nominals, _, _, _, _, _, _, _) = summary
        append((builtin_nominal_exports(nominals), builtin_nominal_templates(rest)))
    }
}

linked_registry_subst : (List<C.CoreNominalMeta>, C.CoreIndexMetadata) -> U.Subst
linked_registry_subst (metadata, indices) = {
    let source = CQ.nominal_support_templates(metadata)
    let core_summaries = Cons(ID.builtin_integer_summary (), Cons(ID.builtin_bytes_summary (), Cons(ID.builtin_string_summary (), Nil)))
    let extra_summaries = Cons(ID.builtin_foreign_summary (), Cons(ID.builtin_machine_summary (), Cons(ID.builtin_syntax_summary (), Nil)))
    let builtin = builtin_nominal_templates(append((core_summaries, extra_summaries)))
    let C.CoreIndexMetadata(vars, schemes) = indices
    let indexed = U.add_index_restrictions((U.empty_subst (), vars))
    let local = U.with_local_index_schemes((indexed, schemes))
    U.with_nominal_support((local, append((source, builtin))))
}

nominal_owner_known : (U.Subst, ID.NominalId) -> Bool
nominal_owner_known (sub, nid) = {
    let ID.NominalId(_, _, lexical) = nid
    match lexical {
        true => true
        false => U.nominal_registered((sub, nid))
    }
}

registered_type : (U.Subst, T.Ty) -> Bool
registered_type (sub, ty) = match ty {
    T.TyNominal(nid, args) => match U.nominal_category((sub, nid)) {
        Some(ID.EventNominal) => false
        Some(ID.UnitNominal) => false
        _ => match nominal_owner_known((sub, nid)) {
            true => registered_nominal_arguments((sub, U.nominal_parameters((sub, nid)), args))
            false => false
        }
    }
    T.TyApp(head, args) => registered_types((sub, Cons(head, args)))
    T.TyTuple(items) => registered_value_types((sub, items))
    T.TyQualified(inner, _, _) => registered_value_type((sub, inner))
    T.TyEvidence(_, args, params, body) => match U.core_index_key_valid((sub, args)) {
        true => match registered_types((sub, args)) {
            true => registered_value_type((U.require_method_indices((U.extend_rigid_kinds((sub, params)), params)), body))
            false => false
        }
        false => false
    }
    T.TyFun(dom, cod, row, _) => registered_fn_type((sub, dom, cod, row))
    T.TyTrace(atoms) => registered_trace((sub, atoms))
    T.TyDimension(terms) => match U.dimension_canonical(terms) {
        true => registered_dimension((sub, terms))
        false => false
    }
    _ => true
}

// Type arguments may be fixed index terms; executable value positions require Type.
registered_value_type : (U.Subst, T.Ty) -> Bool
registered_value_type (sub, ty) = match ty {
    T.TyTrace(_) => false
    T.TyDimension(_) => false
    T.TyVar(tv) => check_rigid_index_kind((sub, tv, ID.RKindType))
    T.TyNominal(nid, args) => match I.equal((length(U.nominal_parameters((sub, nid))), length(args))) {
        true => registered_type((sub, ty))
        false => false
    }
    T.TyApp(head, args) => match application_has_value_kind((sub, head, args)) {
        true => registered_type((sub, ty))
        false => false
    }
    _ => registered_type((sub, ty))
}

registered_value_types : (U.Subst, List<T.Ty>) -> Bool
registered_value_types (sub, types) = match types {
    Nil => true
    Cons(ty, rest) => match registered_value_type((sub, ty)) {
        true => registered_value_types((sub, rest))
        false => false
    }
}

registered_at_parameter_kind : (U.Subst, ID.ResolvedKind, T.Ty) -> Bool
registered_at_parameter_kind (sub, kind, ty) = match kind {
    ID.RKindType => registered_value_type((sub, ty))
    _ => registered_type((sub, ty))
}

application_has_value_kind : (U.Subst, T.Ty, List<T.Ty>) -> Bool
application_has_value_kind (sub, head, args) = match head {
    T.TyVar(tv) => match U.rigid_kind((sub, tv)) {
        Some(kind) => application_kind_valid((sub, kind, args))
        None => true
    }
    T.TyTrace(_) => false
    T.TyDimension(_) => false
    _ => true
}

application_kind_valid : (U.Subst, ID.ResolvedKind, List<T.Ty>) -> Bool
application_kind_valid (sub, kind, args) = match args {
    Nil => ID.kind_equal((kind, ID.RKindType))
    Cons(arg, rest) => match kind {
        ID.RKindArrow(domain, codomain) => match (indexed_argument_kind((sub, domain, arg)), registered_at_parameter_kind((sub, domain, arg))) {
            (true, true) => application_kind_valid((sub, codomain, rest))
            _ => false
        }
        _ => false
    }
}

registered_nominal_arguments : (U.Subst, List<ID.TypeVarRecord>, List<T.Ty>) -> Bool
registered_nominal_arguments (sub, params, args) = match args {
    Nil => true
    Cons(ty, more) => match params {
        Nil => false
        Cons(param, rest) => {
            let ID.TypeVarRecord(tv, _, kind, _) = param
            let valid_kind = indexed_argument_kind((sub, kind, ty))
            let registered = registered_at_parameter_kind((sub, kind, ty))
            match (valid_kind, registered, U.core_index_argument_valid((sub, tv, ty))) {
                (true, true, true) => registered_nominal_arguments((sub, rest, more))
                _ => false
            }
        }
    }
}

indexed_argument_kind : (U.Subst, ID.ResolvedKind, T.Ty) -> Bool
indexed_argument_kind (sub, kind, ty) = match ty {
    T.TyVar(tv) => check_rigid_index_kind((sub, tv, kind))
    T.TyTrace(_) => ID.kind_equal((kind, ID.RKindIndex))
    T.TyDimension(_) => ID.kind_equal((kind, ID.RKindDimension))
    _ => match kind {
        ID.RKindIndex => false
        ID.RKindDimension => false
        _ => true
    }
}

is_fixed_index_kind : ID.ResolvedKind -> Bool
is_fixed_index_kind kind = match kind {
    ID.RKindIndex => true
    ID.RKindDimension => true
    _ => false
}

check_rigid_index_kind : (U.Subst, ID.TypeVariableId, ID.ResolvedKind) -> Bool
check_rigid_index_kind (sub, tv, expected) = match U.rigid_kind((sub, tv)) {
    None => match is_fixed_index_kind(expected) {
        true => false
        false => true
    }
    Some(actual) => match (is_fixed_index_kind(actual), is_fixed_index_kind(expected)) {
        (false, false) => true
        _ => ID.kind_equal((expected, actual))
    }
}

registered_trace : (U.Subst, List<T.TraceAtom>) -> Bool
registered_trace (sub, atoms) = match atoms {
    Nil => true
    Cons(T.TraceEvent(id), rest) => match U.nominal_category((sub, id)) {
        Some(ID.EventNominal) => registered_trace((sub, rest))
        _ => false
    }
    Cons(T.TraceVariable(tv), rest) => match check_rigid_index_kind((sub, tv, ID.RKindIndex)) {
        true => registered_trace((sub, rest))
        false => false
    }
    Cons(T.TraceMeta(_), _) => false
}

registered_dimension : (U.Subst, List<(T.DimensionAtom, Int)>) -> Bool
registered_dimension (sub, terms) = match terms {
    Nil => true
    Cons((atom, exponent), rest) => match I.equal((exponent, 0)) {
        true => false
        false => match dimension_atom_registered((sub, atom)) {
            true => registered_dimension((sub, rest))
            false => false
        }
    }
}

dimension_atom_registered : (U.Subst, T.DimensionAtom) -> Bool
dimension_atom_registered (sub, atom) = match atom {
    T.DimensionMeta(_) => false
    T.DimensionVariable(tv) => check_rigid_index_kind((sub, tv, ID.RKindDimension))
    T.DimensionUnit(id) => match U.nominal_category((sub, id)) {
        Some(ID.UnitNominal) => true
        _ => false
    }
}

registered_types : (U.Subst, List<T.Ty>) -> Bool
registered_types (sub, types) = match types {
    Nil => true
    Cons(ty, rest) => match registered_type((sub, ty)) {
        true => registered_types((sub, rest))
        false => false
    }
}

registered_fn_type : (U.Subst, T.Ty, T.Ty, T.EffectRowTy) -> Bool
registered_fn_type (sub, dom, cod, row) = {
    let T.EffectRowTy(instances, _) = row
    match registered_value_types((sub, Cons(dom, Cons(cod, Nil)))) {
        true => registered_instances((sub, instances))
        false => false
    }
}

registered_instances : (U.Subst, List<T.EffectInstanceTy>) -> Bool
registered_instances (sub, instances) = match instances {
    Nil => true
    Cons(inst, rest) => {
        let T.EffectInstanceTy(_, args) = inst
        let valid = match U.core_index_key_valid((sub, args)) {
            true => registered_types((sub, args))
            false => false
        }
        match valid {
            true => registered_instances((sub, rest))
            false => false
        }
    }
}

check_registered_type : (ValEnv, T.Ty, ByteSpan, List<CoreValidationError>) -> List<CoreValidationError>
check_registered_type (env, ty, sp, errs) = {
    let ValEnv(_, _, _, _, _, _, sub) = env
    match registered_value_type((sub, ty)) {
        true => errs
        false => Cons(CoreValidationError("core.validation.registry", sp, "Type references a nominal absent from the linked registry"), errs)
    }
}

nominal_registry_error : List<CoreValidationError> -> List<CoreValidationError>
nominal_registry_error errs = Cons(CoreValidationError("core.validation.registry", ByteSpan(0, 0), "Nominal declaration disagrees with the linked constructor registry"), errs)

nominal_metadata_find : (ID.NominalId, List<C.CoreNominalMeta>) -> Option<C.CoreNominalMeta>
nominal_metadata_find (nid, metadata) = match metadata {
    Nil => None
    Cons(m, rest) => {
        let C.CoreNominalMeta(other, _, _, _, _, _) = m
        match ID.nominal_id_equal((nid, other)) {
            true => Some(m)
            false => nominal_metadata_find((nid, rest))
        }
    }
}

nominal_parameter_types : List<ID.TypeVarRecord> -> List<T.Ty>
nominal_parameter_types ps = match ps {
    Nil => Nil
    Cons(p, rest) => {
        let ID.TypeVarRecord(tv, _, _, _) = p
        Cons(T.TyVar(tv), nominal_parameter_types(rest))
    }
}

remove_payload : (T.Ty, List<T.Ty>) -> Option<List<T.Ty>>
remove_payload (ty, fields) = match fields {
    Nil => None
    Cons(field, rest) => match U.ty_equal((ty, field)) {
        true => Some(rest)
        false => match remove_payload((ty, rest)) {
            None => None
            Some(more) => Some(Cons(field, more))
        }
    }
}

match_nominal_ctors : (ID.NominalId, T.Ty, List<T.Ty>, List<C.CoreCtorSig>, Bool) -> Bool
match_nominal_ctors (nid, expected, remaining, ctors, foreign) = match ctors {
    Nil => match remaining {
        Nil => true
        Cons(_, _) => false
    }
    Cons(sig, rest) => {
        let C.CoreCtorSig(cid, owner, payload, result) = sig
        match ID.nominal_id_equal((nid, owner)) {
            false => match_nominal_ctors((nid, expected, remaining, rest, foreign))
            true => match foreign {
                true => false
                false => match_nominal_ctor((nid, expected, remaining, cid, payload, result, rest))
            }
        }
    }
}

match_nominal_ctor : (ID.NominalId, T.Ty, List<T.Ty>, ID.ConstructorId, Option<T.Ty>, T.Ty, List<C.CoreCtorSig>) -> Bool
match_nominal_ctor (nid, expected, remaining, cid, payload, result, rest) = {
    let ID.ConstructorId(owner, _) = cid
    match (ID.nominal_id_equal((nid, owner)), U.ty_equal((expected, result)), lookup_regular_ctor((cid, rest))) {
        (true, true, None) => match payload {
            None => match_nominal_ctors((nid, expected, remaining, rest, false))
            Some(field) => match_nominal_payload((nid, expected, field, remaining, rest))
        }
        _ => false
    }
}

match_nominal_payload : (ID.NominalId, T.Ty, T.Ty, List<T.Ty>, List<C.CoreCtorSig>) -> Bool
match_nominal_payload (nid, expected, field, remaining, rest) = match remove_payload((field, remaining)) {
    None => false
    Some(fields) => match_nominal_ctors((nid, expected, fields, rest, false))
}

payload_permissions_valid : (List<C.CoreNominalMeta>, Q.ValueUsage, List<T.Ty>) -> Bool
payload_permissions_valid (metadata, usage, fields) = match fields {
    Nil => true
    Cons(field, rest) => match Q.usage_le((CQ.effective_ty_usage((metadata, field)), usage)) {
        true => payload_permissions_valid((metadata, usage, rest))
        false => false
    }
}

nominal_declaration_valid : (List<C.CoreNominalMeta>, C.CoreNominalMeta, List<C.CoreCtorSig>) -> Bool
nominal_declaration_valid (all, m, ctors) = {
    let C.CoreNominalMeta(nid, usage, params, fields, rep, category) = m
    match category {
        ID.OrdinaryNominal => ordinary_nominal_declaration_valid((all, nid, usage, params, fields, rep, ctors))
        _ => match (usage, params, fields, rep) {
            (Q.UUnrestricted, Nil, Nil, None) => match_nominal_ctors((nid, T.TyNominal(nid, Nil), Nil, ctors, true))
            _ => false
        }
    }
}

ordinary_nominal_declaration_valid : (List<C.CoreNominalMeta>, ID.NominalId, Q.ValueUsage, List<ID.TypeVarRecord>, List<T.Ty>, Option<T.Ty>, List<C.CoreCtorSig>) -> Bool
ordinary_nominal_declaration_valid (all, nid, usage, params, fields, rep, ctors) = {
    let result = T.TyNominal(nid, nominal_parameter_types(params))
    match rep {
        None => match payload_permissions_valid((all, usage, fields)) {
            true => match_nominal_ctors((nid, result, fields, ctors, false))
            false => false
        }
        Some(foreign_rep) => match CQ.valid_foreign_rep((params, foreign_rep)) {
            false => false
            true => foreign_nominal_valid((all, nid, usage, fields, foreign_rep, result, ctors))
        }
    }
}

foreign_nominal_valid : (List<C.CoreNominalMeta>, ID.NominalId, Q.ValueUsage, List<T.Ty>, T.Ty, T.Ty, List<C.CoreCtorSig>) -> Bool
foreign_nominal_valid (all, nid, usage, fields, rep, result, ctors) = match fields {
    Cons(_, _) => false
    Nil => match payload_permissions_valid((all, usage, Cons(rep, Nil))) {
        true => match_nominal_ctors((nid, result, Nil, ctors, true))
        false => false
    }
}

validate_nominal_declarations : (U.Subst, List<C.CoreNominalMeta>, List<C.CoreNominalMeta>, List<C.CoreCtorSig>, List<CoreValidationError>) -> List<CoreValidationError>
validate_nominal_declarations (sub, all, metadata, ctors, errs) = match metadata {
    Nil => errs
    Cons(m, rest) => {
        let C.CoreNominalMeta(nid, _, params, fields, _, _) = m
        let fields_valid = registered_value_types((U.extend_rigid_kinds((sub, params)), fields))
        let next = match nominal_metadata_find((nid, rest)) {
            Some(_) => nominal_registry_error(errs)
            None => match (fields_valid, nominal_declaration_valid((all, m, ctors))) {
                (true, true) => errs
                _ => nominal_registry_error(errs)
            }
        }
        validate_nominal_declarations((sub, all, rest, ctors, next))
    }
}

validate_ctor_nominal_owners : (List<C.CoreNominalMeta>, List<C.CoreCtorSig>, List<CoreValidationError>) -> List<CoreValidationError>
validate_ctor_nominal_owners (metadata, ctors, errs) = match ctors {
    Nil => errs
    Cons(sig, rest) => {
        let C.CoreCtorSig(_, owner, _, _) = sig
        let next = match nominal_metadata_find((owner, metadata)) {
            Some(_) => errs
            None => nominal_registry_error(errs)
        }
        validate_ctor_nominal_owners((metadata, rest, next))
    }
}

/// Independently validates a linked Core program (AD-0007).
pub validate_program : (C.CoreProgram, Bool) -> ValidationOutcome
validate_program (prog, deny_assumed) = {
    let C.CoreProgram(dialect, ctors, globals, uses_assume, symbols, nominal_meta, indices) = prog
    let all_ctors = append((ctors, builtin_ctor_sigs ()))
    let binds = append((collect_global_binds((globals, Nil)), builtin_core_binds ()))
    let methods = collect_global_methods((globals, Nil))
    let registry_sub = linked_registry_subst((nominal_meta, indices))
    let env = ValEnv(dialect, deny_assumed, all_ctors, binds, methods, symbols, registry_sub)
    let registry_errs = validate_ctor_nominal_owners((nominal_meta, ctors, validate_nominal_declarations((registry_sub, nominal_meta, nominal_meta, ctors, Nil))))
    let errs0 = validate_foreign_symbols((CQ.foreign_address_ids(nominal_meta), symbols, Nil, registry_errs))
    let errs1 = qual_errors_to_val((CQ.check_program_qualified(prog), reverse(validate_globals((env, globals, errs0)))))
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
    let C.CoreProgram(dialect, ctors, globals, _, symbols, nominal_meta, indices) = program
    let all_ctors = append((ctors, builtin_ctor_sigs ()))
    let binds = append((collect_global_binds((globals, Nil)), builtin_core_binds ()))
    let registry_sub = linked_registry_subst((nominal_meta, indices))
    let env = ValEnv(dialect, false, all_ctors, binds, collect_global_methods((globals, Nil)), symbols, registry_sub)
    let prov = C.CoreProvenance(sp, C.OriginSynthetic)
    let unit_ty = T.ty_unit ()
    let main_ty = T.TyFun(unit_ty, result_ty, row, Q.empty_authority ())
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
    let C.CoreProgram(_, _, globals, _, _, _, _) = program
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
        T.Scheme(Nil, Nil, T.TyFun(_, cod, row, _)) => validate_entry_call((vc, bid, cod, row, sp))
        _ => Err(Cons(CoreValidationError("core.type-mismatch", sp, "The admitted main must be an ordinary monomorphic function"), Nil))
    }
}

native_instances_authentic : (List<C.CoreForeignSymbol>, List<T.EffectInstanceTy>) -> Bool
native_instances_authentic (syms, xs) = match xs {
    Nil => true
    Cons(inst, rest) => {
        let T.EffectInstanceTy(eid, args) = inst
        match FR.lookup_foreign_symbol((eid, syms)) {
            None => false
            Some(sym) => native_instance_matches((syms, sym, args, rest))
        }
    }
}

native_instance_matches : (List<C.CoreForeignSymbol>, C.CoreForeignSymbol, List<T.Ty>, List<T.EffectInstanceTy>) -> Bool
native_instance_matches (syms, sym, args, rest) = {
    let C.CoreForeignSymbol(_, _, _, _, params, _, _, _, _) = sym
    match scope_actuals_match((params, args)) {
        true => native_instances_authentic((syms, rest))
        false => false
    }
}

validate_scope_body : (ValEnv, ID.NominalId, C.CoreExpr, T.Ty, ByteSpan, List<CoreValidationError>) -> List<CoreValidationError>
validate_scope_body (env, sid, body, ty, sp, errs) = {
    let errs1 = check_ty_eq((ty, C.core_expr_ty(body), sp, "core.type-mismatch", "Scope expression type disagrees with body type", errs))
    match body {
        C.CExprOp(op, op_ty, prov) => validate_scope_op((env, sid, op, op_ty, prov, body, sp, errs1))
        _ => validate_scope_uninterpreted((env, sid, body, sp, errs1))
    }
}

validate_scope_op : (ValEnv, ID.NominalId, C.CoreOpFamily, T.Ty, C.CoreProvenance, C.CoreExpr, ByteSpan, List<CoreValidationError>) -> List<CoreValidationError>
validate_scope_op (env, sid, op, op_ty, prov, body, sp, errs) = match op {
    C.OpNativeInterpret(instances, nested) => validate_scope_native((env, sid, instances, nested, op_ty, prov, sp, errs))
    _ => validate_scope_uninterpreted((env, sid, body, sp, errs))
}

validate_scope_uninterpreted : (ValEnv, ID.NominalId, C.CoreExpr, ByteSpan, List<CoreValidationError>) -> List<CoreValidationError>
validate_scope_uninterpreted (env, sid, body, sp, errs) = {
    let checked = validate_expr((env, body, errs))
    match X.scope_effect_requirements((sid, body)) {
        Nil => checked
        Cons(_, _) => Cons(CoreValidationError("core.validation.scope", sp, "Lexical Scope effect requirements escape without interpretation"), checked)
    }
}

validate_scope_native : (ValEnv, ID.NominalId, List<T.EffectInstanceTy>, C.CoreExpr, T.Ty, C.CoreProvenance, ByteSpan, List<CoreValidationError>) -> List<CoreValidationError>
validate_scope_native (env, sid, instances, nested, ty, prov, sp, errs) = {
    let ValEnv(dialect, _, _, _, _, symbols, _) = env
    let required = X.scope_effect_requirements((sid, nested))
    let errs1 = check_ty_eq((ty, C.core_expr_ty(nested), sp, "core.type-mismatch", "Native interpretation type disagrees with its body", check_prov((prov, errs))))
    let errs2 = match dialect {
        C.DialectEffectful => errs1
        C.DialectPure => Cons(CoreValidationError("core.dialect-violation", sp, "Native interpretation requires effectful Core"), errs1)
    }
    let errs3 = match native_instances_authentic((symbols, instances)) {
        true => errs2
        false => foreign_error((sp, errs2))
    }
    let errs4 = match I.equal((length(required), length(instances))) {
        true => match U.row_equal((T.EffectRowTy(required, None), T.EffectRowTy(instances, None))) {
            true => errs3
            false => Cons(CoreValidationError("core.validation.scope", sp, "Native interpretation requirements are not exact"), errs3)
        }
        false => Cons(CoreValidationError("core.validation.scope", sp, "Native interpretation requirements are not exact"), errs3)
    }
    validate_expr((env, nested, errs4))
}
