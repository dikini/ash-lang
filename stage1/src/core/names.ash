//! Free lexical and parameter names retained in complete typed Core metadata.
import @std.core.option (Option, None, Some)
import @std.data.list (List, Nil, Cons, append)
import @stage1.resolve.ids as ID
import @stage1.types.ty as T
import @stage1.types.qual as Q
import @stage1.core.core as C

// Scope variables and ordinary type/row variables use the same stable parameter IDs.
scope_name : Q.ScopeAtom -> Q.SupportAtom
scope_name scope = match scope {
    Q.ScopeVar(tv) => Q.SupTypeParam(tv)
    _ => Q.SupScope(scope)
}

support_names : (Bool, List<Q.SupportAtom>) -> List<Q.SupportAtom>
support_names (exposed, atoms) = match atoms {
    Nil => Nil
    Cons(a, rest) => match a {
        Q.SupScope(s) => Cons(scope_name(s), support_names((exposed, rest)))
        _ => match exposed {
            true => support_names((exposed, rest))
            false => Cons(a, support_names((exposed, rest)))
        }
    }
}

step_names : List<Q.AuthorityStep> -> List<Q.SupportAtom>
step_names steps = match steps {
    Nil => Nil
    Cons(Q.AuthorityStep(s, _, _), rest) => Cons(scope_name(s), step_names(rest))
}

apart_names : List<(Q.ScopeAtom, Q.ScopeAtom)> -> List<Q.SupportAtom>
apart_names pairs = match pairs {
    Nil => Nil
    Cons((a, b), rest) => Cons(scope_name(a), Cons(scope_name(b), apart_names(rest)))
}

authority_names : Q.AuthorityContract -> List<Q.SupportAtom>
authority_names (Q.AuthorityContract(steps, pairs)) = append((step_names(steps), apart_names(pairs)))

remove_name : (Q.SupportAtom, List<Q.SupportAtom>) -> List<Q.SupportAtom>
remove_name (atom, names) = match names {
    Nil => Nil
    Cons(n, rest) => match Q.support_atom_equal((atom, n)) {
        true => remove_name((atom, rest))
        false => Cons(n, remove_name((atom, rest)))
    }
}

remove_params : (List<ID.TypeVarRecord>, List<Q.SupportAtom>) -> List<Q.SupportAtom>
remove_params (params, names) = match params {
    Nil => names
    Cons(ID.TypeVarRecord(tv, _, _, _), rest) => remove_params((rest, remove_name((Q.SupTypeParam(tv), names))))
}

nominal_name : ID.NominalId -> List<Q.SupportAtom>
nominal_name nid = {
    let ID.NominalId(_, _, lexical) = nid
    match lexical {
        true => Cons(Q.SupScope(Q.ScopeNominal(nid)), Nil)
        false => Nil
    }
}

pub type_names : (Bool, T.Ty) -> List<Q.SupportAtom>
type_names (exposed, ty) = match ty {
    T.TyVar(tv) => Cons(Q.SupTypeParam(tv), Nil)
    T.TyMeta(m) => Cons(Q.SupTypeMeta(m), Nil)
    T.TyNominal(nid, args) => Q.support_union((nominal_name(nid), type_list_names((exposed, args))))
    T.TyApp(head, args) => Q.support_union((type_names((exposed, head)), type_list_names((exposed, args))))
    T.TyTuple(items) => type_list_names((exposed, items))
    T.TyFun(dom, cod, row, auth) => Q.support_union((type_names((exposed, dom)), Q.support_union((type_names((exposed, cod)), Q.support_union((row_names((exposed, row)), authority_names(auth)))))))
    T.TyQualified(inner, _, sup) => Q.support_union((type_names((exposed, inner)), support_names((exposed, sup))))
    T.TyEvidence(_, args, locals, body) => Q.support_union((type_list_names((exposed, args)), remove_params((locals, type_names((exposed, body))))))
    T.TyTrace(atoms) => trace_names(atoms)
    T.TyDimension(terms) => dimension_names(terms)
    _ => Nil
}

trace_names : List<T.TraceAtom> -> List<Q.SupportAtom>
trace_names atoms = match atoms {
    Nil => Nil
    Cons(a, rest) => match a {
        T.TraceEvent(nid) => append((nominal_name(nid), trace_names(rest)))
        T.TraceVariable(tv) => Cons(Q.SupTypeParam(tv), trace_names(rest))
        T.TraceMeta(m) => Cons(Q.SupTypeMeta(m), trace_names(rest))
    }
}

dimension_names : List<(T.DimensionAtom, Int)> -> List<Q.SupportAtom>
dimension_names terms = match terms {
    Nil => Nil
    Cons((T.DimensionUnit(nid), _), rest) => append((nominal_name(nid), dimension_names(rest)))
    Cons((T.DimensionVariable(tv), _), rest) => Cons(Q.SupTypeParam(tv), dimension_names(rest))
    Cons((T.DimensionMeta(id), _), rest) => Cons(Q.SupTypeMeta(id), dimension_names(rest))
}

pub type_list_names : (Bool, List<T.Ty>) -> List<Q.SupportAtom>
type_list_names (exposed, tys) = match tys {
    Nil => Nil
    Cons(ty, rest) => Q.support_union((type_names((exposed, ty)), type_list_names((exposed, rest))))
}

row_names : (Bool, T.EffectRowTy) -> List<Q.SupportAtom>
row_names (exposed, row) = {
    let T.EffectRowTy(instances, tail) = row
    let names = match tail {
        Some(T.TailRigid(tv)) => Cons(Q.SupTypeParam(tv), Nil)
        Some(T.TailMeta(m)) => Cons(Q.SupTypeMeta(m), Nil)
        None => Nil
    }
    Q.support_union((names, effect_names((exposed, instances))))
}

effect_names : (Bool, List<T.EffectInstanceTy>) -> List<Q.SupportAtom>
effect_names (exposed, xs) = match xs {
    Nil => Nil
    Cons(T.EffectInstanceTy(_, args), rest) => Q.support_union((type_list_names((exposed, args)), effect_names((exposed, rest))))
}

pattern_names : C.CorePattern -> List<Q.SupportAtom>
pattern_names pat = {
    let kids = match pat {
        C.CPatTuple(ps, _, _) => pattern_list_names(ps)
        C.CPatConstructor(_, ps, _, _) => pattern_list_names(ps)
        _ => Nil
    }
    Q.support_union((type_names((false, C.core_pat_ty(pat))), kids))
}

pattern_list_names : List<C.CorePattern> -> List<Q.SupportAtom>
pattern_list_names pats = match pats {
    Nil => Nil
    Cons(p, rest) => Q.support_union((pattern_names(p), pattern_list_names(rest)))
}

pub expr_names : C.CoreExpr -> List<Q.SupportAtom>
expr_names expr = {
    let names = type_names((false, C.core_expr_ty(expr)))
    let body_names = match expr {
        C.CExprVal(v) => value_names(v)
        C.CExprTuple(es, _, _) => expr_list_names(es)
        C.CExprApp(f, a, _, _) => Q.support_union((expr_names(f), expr_names(a)))
        C.CExprInfix(_, l, r, _, _) => Q.support_union((expr_names(l), expr_names(r)))
        C.CExprLet(pat, rhs, body, _, _) => Q.support_union((pattern_names(pat), Q.support_union((expr_names(rhs), expr_names(body)))))
        C.CExprMatch(sc, arms, _, _) => Q.support_union((expr_names(sc), arm_names(arms)))
        C.CExprLetMethod(_, _, _, ty, rhs, body, _, _) => Q.support_union((type_names((false, ty)), Q.support_union((expr_names(rhs), expr_names(body)))))
        C.CExprLetRec(defs, body, _, _) => Q.support_union((rec_names(defs), expr_names(body)))
        C.CExprEvidence(_, body, _, _) => expr_names(body)
        C.CExprMethodCall(_, _, args, _, _) => expr_list_names(args)
        C.CExprScope(sid, body, _, _) => remove_name((Q.SupScope(Q.ScopeNominal(sid)), expr_names(body)))
        C.CExprOp(op, _, _) => op_names(op)
        _ => Nil
    }
    Q.support_union((names, body_names))
}

value_names : C.CoreValue -> List<Q.SupportAtom>
value_names v = match v {
    C.CValLambda(_, _, pty, body, _, _) => Q.support_union((type_names((false, pty)), expr_names(body)))
    _ => Nil
}

expr_list_names : List<C.CoreExpr> -> List<Q.SupportAtom>
expr_list_names xs = match xs {
    Nil => Nil
    Cons(e, rest) => Q.support_union((expr_names(e), expr_list_names(rest)))
}

arm_names : List<C.CoreMatchArm> -> List<Q.SupportAtom>
arm_names arms = match arms {
    Nil => Nil
    Cons(arm, rest) => {
        let C.CoreMatchArm(pat, body, _) = arm
        Q.support_union((pattern_names(pat), Q.support_union((expr_names(body), arm_names(rest)))))
    }
}

rec_names : List<C.CoreRecDef> -> List<Q.SupportAtom>
rec_names defs = match defs {
    Nil => Nil
    Cons(def, rest) => {
        let C.CoreRecDef(_, _, ty, rhs, _) = def
        Q.support_union((type_names((false, ty)), Q.support_union((expr_names(rhs), rec_names(rest)))))
    }
}

op_names : C.CoreOpFamily -> List<Q.SupportAtom>
op_names op = match op {
    C.OpNativeInterpret(instances, body) => Q.support_union((effect_names((false, instances)), expr_names(body)))
    C.OpForeignRequest(_, args, _, body) => Q.support_union((type_list_names((false, args)), expr_names(body)))
    C.OpEffectRequest(_, args, _, arg) => {
        let names = match arg {
            None => Nil
            Some(body) => expr_names(body)
        }
        Q.support_union((type_list_names((false, args)), names))
    }
}

pub type_has_qualification : T.Ty -> Bool
type_has_qualification ty = match ty {
    T.TyQualified(_, _, _) => true
    T.TyNominal(_, args) => types_have_qualification(args)
    T.TyTuple(items) => types_have_qualification(items)
    T.TyApp(head, args) => or_bool((type_has_qualification(head), types_have_qualification(args)))
    T.TyFun(dom, cod, row, auth) => or_bool((or_bool((type_has_qualification(dom), type_has_qualification(cod))), or_bool((row_has_qualification(row), not_empty_authority(auth)))))
    T.TyEvidence(_, args, locals, body) => or_bool((params_have_scope(locals), or_bool((types_have_qualification(args), type_has_qualification(body)))))
    _ => false
}

or_bool : (Bool, Bool) -> Bool
or_bool (false, false) = false
or_bool _ = true

not_empty_authority : Q.AuthorityContract -> Bool
not_empty_authority q = match Q.is_empty_authority(q) {
    true => false
    false => true
}

pub params_have_scope : List<ID.TypeVarRecord> -> Bool
params_have_scope params = match params {
    Nil => false
    Cons(param, rest) => {
        let ID.TypeVarRecord(_, _, k, _) = param
        match k {
            ID.RKindScope => true
            _ => params_have_scope(rest)
        }
    }
}

pub types_have_qualification : List<T.Ty> -> Bool
types_have_qualification xs = match xs {
    Nil => false
    Cons(ty, rest) => or_bool((type_has_qualification(ty), types_have_qualification(rest)))
}

row_has_qualification : T.EffectRowTy -> Bool
row_has_qualification (T.EffectRowTy(instances, _)) = effects_have_qualification(instances)

effects_have_qualification : List<T.EffectInstanceTy> -> Bool
effects_have_qualification xs = match xs {
    Nil => false
    Cons(inst, rest) => {
        let T.EffectInstanceTy(_, args) = inst
        or_bool((types_have_qualification(args), effects_have_qualification(rest)))
    }
}

pub expr_has_qualification : C.CoreExpr -> Bool
expr_has_qualification expr = match type_has_qualification(C.core_expr_ty(expr)) {
    true => true
    false => child_has_qualification(expr)
}

child_has_qualification : C.CoreExpr -> Bool
child_has_qualification expr = match expr {
    C.CExprVal(v) => value_has_qualification(v)
    C.CExprTuple(es, _, _) => expr_list_has_qualification(es)
    C.CExprApp(f, a, _, _) => or_bool((expr_has_qualification(f), expr_has_qualification(a)))
    C.CExprInfix(_, l, r, _, _) => or_bool((expr_has_qualification(l), expr_has_qualification(r)))
    C.CExprLet(pat, rhs, body, _, _) => or_bool((pattern_has_qualification(pat), or_bool((expr_has_qualification(rhs), expr_has_qualification(body)))))
    C.CExprMatch(sc, arms, _, _) => or_bool((expr_has_qualification(sc), arms_have_qualification(arms)))
    C.CExprLetMethod(_, _, _, ty, rhs, body, _, _) => or_bool((type_has_qualification(ty), or_bool((expr_has_qualification(rhs), expr_has_qualification(body)))))
    C.CExprLetRec(defs, body, _, _) => or_bool((rec_have_qualification(defs), expr_has_qualification(body)))
    C.CExprEvidence(_, body, _, _) => expr_has_qualification(body)
    C.CExprMethodCall(_, _, args, _, _) => expr_list_has_qualification(args)
    C.CExprScope(_, _, _, _) => true
    C.CExprOp(op, _, _) => op_has_qualification(op)
    _ => false
}

value_has_qualification : C.CoreValue -> Bool
value_has_qualification v = match v {
    C.CValLambda(_, _, pty, body, _, _) => or_bool((type_has_qualification(pty), expr_has_qualification(body)))
    _ => false
}

expr_list_has_qualification : List<C.CoreExpr> -> Bool
expr_list_has_qualification xs = match xs {
    Nil => false
    Cons(e, rest) => or_bool((expr_has_qualification(e), expr_list_has_qualification(rest)))
}

arms_have_qualification : List<C.CoreMatchArm> -> Bool
arms_have_qualification arms = match arms {
    Nil => false
    Cons(arm, rest) => {
        let C.CoreMatchArm(pat, body, _) = arm
        or_bool((pattern_has_qualification(pat), or_bool((expr_has_qualification(body), arms_have_qualification(rest)))))
    }
}

rec_have_qualification : List<C.CoreRecDef> -> Bool
rec_have_qualification defs = match defs {
    Nil => false
    Cons(def, rest) => {
        let C.CoreRecDef(_, _, ty, rhs, _) = def
        or_bool((type_has_qualification(ty), or_bool((expr_has_qualification(rhs), rec_have_qualification(rest)))))
    }
}

op_has_qualification : C.CoreOpFamily -> Bool
op_has_qualification op = match op {
    C.OpNativeInterpret(instances, body) => or_bool((effects_have_qualification(instances), expr_has_qualification(body)))
    C.OpForeignRequest(_, args, _, body) => or_bool((types_have_qualification(args), expr_has_qualification(body)))
    C.OpEffectRequest(_, args, _, arg) => match arg {
        None => types_have_qualification(args)
        Some(body) => or_bool((types_have_qualification(args), expr_has_qualification(body)))
    }
}

/// Referenced binder IDs. Intersect with the enclosing lexical binder table for actual captures.
pub expr_binders : C.CoreExpr -> List<ID.BinderId>
expr_binders expr = match expr {
    C.CExprVal(v) => value_binders(v)
    C.CExprTuple(es, _, _) => expr_list_binders(es)
    C.CExprApp(f, a, _, _) => append((expr_binders(f), expr_binders(a)))
    C.CExprInfix(_, l, r, _, _) => append((expr_binders(l), expr_binders(r)))
    C.CExprLet(_, rhs, body, _, _) => append((expr_binders(rhs), expr_binders(body)))
    C.CExprMatch(sc, arms, _, _) => append((expr_binders(sc), arm_binders(arms)))
    C.CExprLetMethod(_, _, _, _, rhs, body, _, _) => append((expr_binders(rhs), expr_binders(body)))
    C.CExprLetRec(defs, body, _, _) => append((rec_binders(defs), expr_binders(body)))
    C.CExprEvidence(_, body, _, _) => expr_binders(body)
    C.CExprMethodCall(_, _, args, _, _) => expr_list_binders(args)
    C.CExprScope(_, body, _, _) => expr_binders(body)
    C.CExprOp(op, _, _) => op_binders(op)
    _ => Nil
}

value_binders : C.CoreValue -> List<ID.BinderId>
value_binders v = match v {
    C.CValVar(bid, _, _) => Cons(bid, Nil)
    C.CValLambda(_, _, _, body, _, _) => expr_binders(body)
    _ => Nil
}

expr_list_binders : List<C.CoreExpr> -> List<ID.BinderId>
expr_list_binders xs = match xs {
    Nil => Nil
    Cons(e, rest) => append((expr_binders(e), expr_list_binders(rest)))
}

arm_binders : List<C.CoreMatchArm> -> List<ID.BinderId>
arm_binders arms = match arms {
    Nil => Nil
    Cons(arm, rest) => {
        let C.CoreMatchArm(_, body, _) = arm
        append((expr_binders(body), arm_binders(rest)))
    }
}

rec_binders : List<C.CoreRecDef> -> List<ID.BinderId>
rec_binders defs = match defs {
    Nil => Nil
    Cons(def, rest) => {
        let C.CoreRecDef(_, _, _, rhs, _) = def
        append((expr_binders(rhs), rec_binders(rest)))
    }
}

op_binders : C.CoreOpFamily -> List<ID.BinderId>
op_binders op = match op {
    C.OpNativeInterpret(_, body) => expr_binders(body)
    C.OpForeignRequest(_, _, _, body) => expr_binders(body)
    C.OpEffectRequest(_, _, _, arg) => match arg {
        None => Nil
        Some(body) => expr_binders(body)
    }
}

pub binder_referenced : (ID.BinderId, List<ID.BinderId>) -> Bool
binder_referenced (bid, refs) = match refs {
    Nil => false
    Cons(other, rest) => match ID.binder_id_equal((bid, other)) {
        true => true
        false => binder_referenced((bid, rest))
    }
}

pattern_has_qualification : C.CorePattern -> Bool
pattern_has_qualification pat = match type_has_qualification(C.core_pat_ty(pat)) {
    true => true
    false => pattern_children_have_qualification(pat)
}

pattern_children_have_qualification : C.CorePattern -> Bool
pattern_children_have_qualification pat = match pat {
    C.CPatTuple(ps, _, _) => patterns_have_qualification(ps)
    C.CPatConstructor(_, ps, _, _) => patterns_have_qualification(ps)
    _ => false
}

patterns_have_qualification : List<C.CorePattern> -> Bool
patterns_have_qualification ps = match ps {
    Nil => false
    Cons(p, rest) => or_bool((pattern_has_qualification(p), patterns_have_qualification(rest)))
}
