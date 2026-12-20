//! Type, kind, effect-row, support, interface-application, and type-parameter resolution.
import @builtin.string as S
import @builtin.integer as I
import @std.core.ord (negate_int)
import @std.core.option (Option, None, Some)
import @std.data.list (List, Nil, Cons, append, reverse, length)
import @stage1.source (ByteSpan)
import @stage1.surface.ast as A
import @stage1.resolve.ids as ID
import @stage1.resolve.resolved as R
import @stage1.resolve.env as E

/// Resolves a surface kind expression; omitted annotations default to `RKindType`.
pub resolve_kind_opt : Option<A.KindExpr> -> ID.ResolvedKind
resolve_kind_opt opt = match opt {
    None => ID.RKindType
    Some(k) => resolve_kind(k)
}

pub resolve_kind : A.KindExpr -> ID.ResolvedKind
resolve_kind k = match k {
    A.KindType(_) => ID.RKindType
    A.KindEffectRow(_) => ID.RKindEffectRow
    A.KindScope(_) => ID.RKindScope
    A.KindNamed(sn) => resolve_named_kind(sn)
    A.KindArrow(l, r, _) => ID.RKindArrow(resolve_kind(l), resolve_kind(r))
}

resolve_named_kind : A.SpannedName -> ID.ResolvedKind
resolve_named_kind (lookup_name) = {
    let A.SpannedName(name, _, _) = lookup_name
    match S.equal((name, "Trace")) {
        true => ID.RKindIndex
        false => match S.equal((name, "Dimension")) {
            true => ID.RKindDimension
            false => ID.RKindType
        }
    }
}

pub surface_param_kinds : List<A.TypeParam> -> List<ID.ResolvedKind>
surface_param_kinds params = match params {
    Nil => Nil
    Cons(param, rest) => {
        let A.TypeParam(_, kind, _) = param
        Cons(resolve_kind_opt(kind), surface_param_kinds(rest))
    }
}

pub surface_nominal_kind : List<A.TypeParam> -> ID.ResolvedKind
surface_nominal_kind params = ID.nominal_kind(surface_param_kinds(params))

/// Implementation candidates cannot contain explicit value qualifications.
pub check_impl_qualifications : (E.ResolveEnv, List<A.InterfaceApp>) -> E.ResolveEnv
check_impl_qualifications (env, apps) = match apps {
    Nil => env
    Cons(A.InterfaceApp(_, args, _), rest) => {
        let env1 = match restricted_type_span(args) {
            None => env
            Some(sp) => E.add_diag((env, R.ResolveDiagnostic("type.value-usage", sp, Nil, "Implementation head or prerequisite contains an explicit value qualification")))
        }
        check_impl_qualifications((env1, rest))
    }
}

restricted_type_span : List<A.TypeExpr> -> Option<ByteSpan>
restricted_type_span types = match types {
    Nil => None
    Cons(ty, rest) => match ty {
        A.TypeUsage(_, _, sp) => Some(sp)
        A.TypeSupport(_, _, sp) => Some(sp)
        A.TypeNamed(_, args, _) => restricted_type_span(append((args, rest)))
        A.TypeTuple(items, _) => restricted_type_span(append((items, rest)))
        A.TypeFunction(dom, cod, _, _) => restricted_type_span(Cons(dom, Cons(cod, rest)))
        A.TypeQualified(_, inner, _) => restricted_type_span(Cons(inner, rest))
        A.TypeAuthority(_, inner, _) => restricted_type_span(Cons(inner, rest))
        _ => restricted_type_span(rest)
    }
}

/// Binds explicit type parameters in written order, checking duplicates against `forbidden` and one another.
pub bind_explicit_params : (E.ResolveEnv, List<A.TypeParam>, List<A.TypeParam>) -> (List<ID.TypeVarRecord>, E.ResolveEnv)
bind_explicit_params (env, params, forbidden) = {
    let (recs, env1) = bind_explicit_acc((env, params, forbidden, Nil))
    (reverse(recs), env1)
}

bind_explicit_acc : (E.ResolveEnv, List<A.TypeParam>, List<A.TypeParam>, List<ID.TypeVarRecord>) -> (List<ID.TypeVarRecord>, E.ResolveEnv)
bind_explicit_acc (env, params, seen, acc) = match params {
    Nil => (acc, env)
    Cons(tp, rest) => {
        let A.TypeParam(sn, kopt, sp) = tp
        let A.SpannedName(name, nsp, _) = sn
        match contains_param((seen, sn)) {
            true => {
                let env1 = E.add_diag((env, R.ResolveDiagnostic("resolve.duplicate-type-parameter", nsp, Nil, name)))
                bind_explicit_acc((env1, rest, seen, acc))
            }
            false => {
                let kind = resolve_kind_opt(kopt)
                let (tv_rec, env1) = E.alloc_type_var((env, name, kind, sp))
                let ID.TypeVarRecord(tvid, _, _, _) = tv_rec
                let env2 = E.push_named_type((env1, sn, E.TTypeVar(tvid, kind)))
                bind_explicit_acc((env2, rest, Cons(tp, seen), Cons(tv_rec, acc)))
            }
        }
    }
}

/// Discovers implicit type parameters in first-occurrence order from a list of types and requirements.
pub bind_implicit_global_params : (E.ResolveEnv, A.TypeExpr, List<A.InterfaceApp>) -> (List<ID.TypeVarRecord>, E.ResolveEnv)
bind_implicit_global_params (env, ty, reqs) = {
    let cands1 = collect_free_type_vars((env, ty, Nil))
    let cands2 = collect_free_in_apps((env, reqs, cands1))
    let (recs, env1) = alloc_discovered_vars((env, reverse(cands2), Nil))
    (reverse(recs), env1)
}

/// Discovers implicit impl head parameters in first-occurrence order from the head argument vector only.
pub bind_implicit_impl_params : (E.ResolveEnv, A.InterfaceApp) -> (List<ID.TypeVarRecord>, E.ResolveEnv)
bind_implicit_impl_params (env, app) = {
    let A.InterfaceApp(_, args, _) = app
    let cands = collect_free_in_types((env, args, Nil))
    let (recs, env1) = alloc_discovered_vars((env, reverse(cands), Nil))
    (reverse(recs), env1)
}

type FreeCand = FreeCand(A.SpannedName, ID.ResolvedKind)

alloc_discovered_vars : (E.ResolveEnv, List<FreeCand>, List<ID.TypeVarRecord>) -> (List<ID.TypeVarRecord>, E.ResolveEnv)
alloc_discovered_vars (env, cands, acc) = match cands {
    Nil => (acc, env)
    Cons(c, rest) => {
        let FreeCand(sn, kind) = c
        let A.SpannedName(name, sp, _) = sn
        let (tv_rec, env1) = E.alloc_type_var((env, name, kind, sp))
        let ID.TypeVarRecord(tvid, _, _, _) = tv_rec
        let env2 = E.push_named_type((env1, sn, E.TTypeVar(tvid, kind)))
        alloc_discovered_vars((env2, rest, Cons(tv_rec, acc)))
    }
}

collect_free_type_vars : (E.ResolveEnv, A.TypeExpr, List<FreeCand>) -> List<FreeCand>
collect_free_type_vars (env, ty, acc) = match ty {
    A.TypePrimitive(_, _) => acc
    A.TypeTrace(_, _) => acc
    A.TypeTraceConcat(_, _) => acc
    A.TypeDimensionOne(_) => acc
    A.TypeDimensionProduct(_, _) => acc
    A.TypeNamed(head, args, _) => {
        let acc1 = maybe_add_free_head((env, head, ID.RKindType, acc))
        collect_free_in_types((env, args, acc1))
    }
    A.TypeTuple(items, _) => collect_free_in_types((env, items, acc))
    A.TypeFunction(a, r, eff, _) => {
        let acc1 = collect_free_type_vars((env, a, acc))
        let acc2 = collect_free_type_vars((env, r, acc1))
        collect_free_in_eff_opt((env, eff, acc2))
    }
    A.TypeQualified(apps, body, _) => {
        let acc1 = collect_free_in_apps((env, apps, acc))
        collect_free_type_vars((env, body, acc1))
    }
    A.TypeUsage(_, body, _) => collect_free_type_vars((env, body, acc))
    A.TypeSupport(bounds, body, _) => {
        let acc1 = collect_free_in_support((env, bounds, acc))
        collect_free_type_vars((env, body, acc1))
    }
    A.TypeAuthority(steps, body, _) => {
        let acc1 = collect_free_in_authority((env, steps, acc))
        collect_free_type_vars((env, body, acc1))
    }
}

collect_free_in_support : (E.ResolveEnv, List<A.SupportBound>, List<FreeCand>) -> List<FreeCand>
collect_free_in_support (env, bounds, acc) = match bounds {
    Nil => acc
    Cons(b, rest) => {
        let acc1 = match b {
            A.SupportProjection(sn, _) => maybe_add_free_name((env, sn, ID.RKindType, acc))
            A.SupportScope(ref, _) => maybe_add_free_head((env, ref, ID.RKindScope, acc))
        }
        collect_free_in_support((env, rest, acc1))
    }
}

collect_free_in_authority : (E.ResolveEnv, List<A.AuthorityStep>, List<FreeCand>) -> List<FreeCand>
collect_free_in_authority (env, steps, acc) = match steps {
    Nil => acc
    Cons(A.AuthorityStep(ref, _, _, _), rest) => {
        let acc1 = maybe_add_free_head((env, ref, ID.RKindScope, acc))
        collect_free_in_authority((env, rest, acc1))
    }
}

collect_free_in_types : (E.ResolveEnv, List<A.TypeExpr>, List<FreeCand>) -> List<FreeCand>
collect_free_in_types (env, tys, acc) = match tys {
    Nil => acc
    Cons(t, rest) => collect_free_in_types((env, rest, collect_free_type_vars((env, t, acc))))
}

collect_free_in_apps : (E.ResolveEnv, List<A.InterfaceApp>, List<FreeCand>) -> List<FreeCand>
collect_free_in_apps (env, apps, acc) = match apps {
    Nil => acc
    Cons(app, rest) => {
        let A.InterfaceApp(_, args, _) = app
        collect_free_in_apps((env, rest, collect_free_in_types((env, args, acc))))
    }
}

collect_free_in_eff_opt : (E.ResolveEnv, Option<A.EffectRow>, List<FreeCand>) -> List<FreeCand>
collect_free_in_eff_opt (env, opt, acc) = match opt {
    None => acc
    Some(er) => {
        let A.EffectRow(insts, tail, _) = er
        let acc1 = collect_free_in_eff_insts((env, insts, acc))
        match tail {
            Some(sn) => maybe_add_free_name((env, sn, ID.RKindEffectRow, acc1))
            None => acc1
        }
    }
}

collect_free_in_eff_insts : (E.ResolveEnv, List<A.EffectInstance>, List<FreeCand>) -> List<FreeCand>
collect_free_in_eff_insts (env, insts, acc) = match insts {
    Nil => acc
    Cons(inst, rest) => {
        let A.EffectInstance(_, args, _) = inst
        collect_free_in_eff_insts((env, rest, collect_free_in_types((env, args, acc))))
    }
}

maybe_add_free_head : (E.ResolveEnv, A.NameRef, ID.ResolvedKind, List<FreeCand>) -> List<FreeCand>
maybe_add_free_head (env, ref, kind, acc) = match ref {
    A.Qualified(_, _, _) => acc
    A.Unqualified(sn) => maybe_add_free_name((env, sn, kind, acc))
}

maybe_add_free_name : (E.ResolveEnv, A.SpannedName, ID.ResolvedKind, List<FreeCand>) -> List<FreeCand>
maybe_add_free_name (env, sn, kind, acc) = match E.lookup_named_type((env, sn)) {
    Some(_) => acc
    None => match has_free_cand((acc, sn)) {
        true => acc
        false => Cons(FreeCand(sn, kind), acc)
    }
}

has_free_cand : (List<FreeCand>, A.SpannedName) -> Bool
has_free_cand (cands, name) = match cands {
    Nil => false
    Cons(FreeCand(bound, _), rest) => match E.same_name((bound, name)) {
        true => true
        false => has_free_cand((rest, name))
    }
}

/// Checks that every explicit type parameter in `recs` appears in `used_ids`; emits `resolve.unused-type-parameter`.
pub check_unused_params : (E.ResolveEnv, List<ID.TypeVarRecord>, List<ID.TypeVariableId>) -> E.ResolveEnv
check_unused_params (env, recs, used) = match recs {
    Nil => env
    Cons(tv_rec, rest) => {
        let ID.TypeVarRecord(tvid, name, kind, sp) = tv_rec
        let env1 = match contains_tvid((used, tvid)) {
            true => env
            false => E.add_diag((env, R.ResolveDiagnostic(unused_type_reason(kind), sp, Nil, name)))
        }
        check_unused_params((env1, rest, used))
    }
}

unused_type_reason : ID.ResolvedKind -> String
unused_type_reason kind = match kind {
    ID.RKindIndex => "kind.unused-index-parameter"
    ID.RKindDimension => "kind.unused-index-parameter"
    _ => "resolve.unused-type-parameter"
}

/// Resolves a surface type expression under `unknown_reason` (default `"resolve.unknown-type"`),
/// returning the resolved type, collected `TypeVariableId` uses, and updated environment.
pub resolve_type : (E.ResolveEnv, A.TypeExpr, String) -> (R.ResolvedType, List<ID.TypeVariableId>, E.ResolveEnv)
resolve_type (env, ty, unknown_reason) = {
    let (resolved, used, env1) = resolve_type_raw((env, ty, unknown_reason))
    let env2 = match ordinary_index_kind((env1, ty)) {
        Some(kind) => match kind_is_index_free(kind) {
            true => env1
            false => invalid_index_kind((env1, type_expr_span(ty)))
        }
        None => env1
    }
    (resolved, used, env2)
}

charged_trace : (E.ResolveEnv, List<R.TraceAtom>, List<ID.TypeVariableId>, ByteSpan) -> (R.ResolvedType, List<ID.TypeVariableId>, E.ResolveEnv)
charged_trace (env, atoms, used, sp) = {
    let (checked, allowed) = E.charge_index_work((env, length(atoms), sp))
    match allowed {
        true => (R.RTypeTrace(atoms, sp), used, checked)
        false => (R.RTypeTrace(Nil, sp), Nil, checked)
    }
}

resolve_type_raw : (E.ResolveEnv, A.TypeExpr, String) -> (R.ResolvedType, List<ID.TypeVariableId>, E.ResolveEnv)
resolve_type_raw (env, ty, unknown_reason) = match ty {
    A.TypePrimitive(p, sp) => (R.RTypeHead(R.RefPrimitive(p, sp), sp), Nil, env)
    A.TypeTrace(events, sp) => {
        let (atoms, env1) = resolve_trace_events((env, events, Nil))
        charged_trace((env1, atoms, Nil, sp))
    }
    A.TypeTraceConcat(parts, sp) => {
        let (atoms, used, env1) = resolve_trace_parts((env, parts, sp, Nil))
        charged_trace((env1, atoms, used, sp))
    }
    A.TypeDimensionOne(sp) => (R.RTypeDimension(Nil, sp), Nil, env)
    A.TypeDimensionProduct(parts, sp) => {
        let (terms, env1) = resolve_dimension_parts((env, parts, sp, Nil))
        let count = length(terms)
        let (env2, allowed) = E.charge_index_work((env1, I.mul((count, count)), sp))
        match allowed {
            true => (R.RTypeDimension(terms, sp), dimension_variables(terms), env2)
            false => (R.RTypeDimension(Nil, sp), Nil, env2)
        }
    }
    A.TypeNamed(head, args, sp) => resolve_named_type((env, head, args, sp, unknown_reason))
    A.TypeTuple(items, sp) => {
        let (ritems, used, env1) = resolve_value_types((env, items, unknown_reason, Nil, Nil))
        (R.RTypeTuple(reverse(ritems), sp), used, env1)
    }
    A.TypeFunction(a, r, eff, sp) => resolve_fn_type((env, a, r, eff, sp, unknown_reason))
    A.TypeQualified(apps, body, sp) => resolve_qualified_type((env, apps, body, sp, unknown_reason))
    A.TypeUsage(usage, body, sp) => {
        let (rbody, used, env1) = resolve_type((env, body, unknown_reason))
        (R.RTypeUsage(usage, rbody, sp), used, env1)
    }
    A.TypeSupport(bounds, body, sp) => resolve_support_type((env, bounds, body, sp, unknown_reason))
    A.TypeAuthority(steps, body, sp) => resolve_authority_type((env, steps, body, sp, unknown_reason))
}

resolve_trace_events : (E.ResolveEnv, List<A.NameRef>, List<R.TraceAtom>) -> (List<R.TraceAtom>, E.ResolveEnv)
resolve_trace_events (env, events, acc) = match events {
    Nil => (reverse(acc), env)
    Cons(event, rest) => {
        let (atom, env1) = resolve_trace_event((env, event))
        match atom {
            None => resolve_trace_events((env1, rest, acc))
            Some(id) => resolve_trace_events((env1, rest, Cons(R.TraceEvent(id), acc)))
        }
    }
}

resolve_trace_event : (E.ResolveEnv, A.NameRef) -> (Option<ID.NominalId>, E.ResolveEnv)
resolve_trace_event (env, event) = match event {
    A.Unqualified(sn) => {
        let A.SpannedName(name, sp, _) = sn
        match E.lookup_named_type((env, sn)) {
            Some(E.TypeEntry(_, E.TNominal(nid, ID.RKindEvent), _, _, _)) => (Some(nid), env)
            Some(_) => invalid_trace_event((env, name, sp))
            None => (None, E.add_diag((env, R.ResolveDiagnostic("resolve.unknown-type", sp, Nil, name))))
        }
    }
    A.Qualified(al, member, _) => resolve_qualified_trace_event((env, al, member))
}

resolve_qualified_trace_event : (E.ResolveEnv, A.SpannedName, A.SpannedName) -> (Option<ID.NominalId>, E.ResolveEnv)
resolve_qualified_trace_event (env, alias, member) = {
    let A.SpannedName(al, asp, _) = alias
    let A.SpannedName(name, sp, _) = member
    match E.lookup_named_alias((env, alias)) {
        None => (None, E.add_diag((env, R.ResolveDiagnostic("resolve.unknown-type", asp, Nil, al))))
        Some(E.AliasEntry(_, summary, _)) => match E.summary_find_nominal((summary, name)) {
            Some(ID.NominalExport(_, nid, _, _, _, ID.EventNominal, _)) => (Some(nid), env)
            Some(_) => invalid_trace_event((env, name, sp))
            None => (None, E.add_diag((env, R.ResolveDiagnostic("resolve.unavailable-export", sp, Nil, name))))
        }
    }
}

invalid_trace_event : (E.ResolveEnv, String, ByteSpan) -> (Option<ID.NominalId>, E.ResolveEnv)
invalid_trace_event (env, name, sp) = (None, E.add_diag((env, R.ResolveDiagnostic("resolve.type-kind", sp, Nil, name))))

trace_variable_kind : (ID.TypeVariableId, List<ID.TypeVarRecord>) -> Bool
trace_variable_kind (tv, vars) = match vars {
    Nil => false
    Cons(ID.TypeVarRecord(other, _, kind, _), rest) => match ID.type_var_id_equal((tv, other)) {
        true => ID.kind_equal((kind, ID.RKindIndex))
        false => trace_variable_kind((tv, rest))
    }
}

resolve_trace_part : (R.ResolvedType, ByteSpan, E.ResolveEnv) -> (List<R.TraceAtom>, E.ResolveEnv)
resolve_trace_part (resolved, sp, env) = match resolved {
    R.RTypeTrace(atoms, _) => (atoms, env)
    R.RTypeHead(R.RefTypeVar(tv, var_sp), _) => match trace_variable_kind((tv, E.env_type_vars(env))) {
        true => (Cons(R.TraceVariable(tv), Nil), env)
        false => (Nil, E.add_diag((env, R.ResolveDiagnostic("resolve.type-kind", var_sp, Nil, "Trace"))))
    }
    _ => (Nil, E.add_diag((env, R.ResolveDiagnostic("resolve.type-kind", sp, Nil, "Trace"))))
}

resolve_trace_parts : (E.ResolveEnv, List<A.TypeExpr>, ByteSpan, List<ID.TypeVariableId>) -> (List<R.TraceAtom>, List<ID.TypeVariableId>, E.ResolveEnv)
resolve_trace_parts (env, parts, sp, used) = match parts {
    Nil => (Nil, used, env)
    Cons(part, rest) => {
        let (resolved, from_part, env1) = resolve_type_raw((env, part, "resolve.unknown-type"))
        let (atoms, env2) = resolve_trace_part((resolved, sp, env1))
        let (tail, all_used, env3) = resolve_trace_parts((env2, rest, sp, append((used, from_part))))
        (append((atoms, tail)), all_used, env3)
    }
}

resolve_named_type : (E.ResolveEnv, A.NameRef, List<A.TypeExpr>, ByteSpan, String) -> (R.ResolvedType, List<ID.TypeVariableId>, E.ResolveEnv)
resolve_named_type (env, head, args, sp, unknown_reason) = {
    let (rhead, u1, env1) = resolve_type_head((env, head, sp, unknown_reason))
    let (rargs, u2, env2) = resolve_type_list((env1, args, unknown_reason, Nil, u1))
    let root = match (type_head_kind((env, head)), rhead) {
        (Some(ID.RKindDimension), R.RefNominal(nid, _)) => R.RTypeDimension(Cons((R.DimensionUnit(nid), 1), Nil), sp)
        _ => R.RTypeHead(rhead, sp)
    }
    let folded = fold_type_apps((root, reverse(rargs), sp))
    let env3 = match type_head_kind((env, head)) {
        Some(kind) => check_index_arguments((env2, kind, args, sp, kind_is_index_free(kind)))
        None => env2
    }
    (folded, u2, env3)
}

dimension_variables : List<(R.DimensionAtom, Int)> -> List<ID.TypeVariableId>
dimension_variables terms = surviving_dimension_variables((terms, terms))

surviving_dimension_variables : (List<(R.DimensionAtom, Int)>, List<(R.DimensionAtom, Int)>) -> List<ID.TypeVariableId>
surviving_dimension_variables (terms, all) = match terms {
    Nil => Nil
    Cons((R.DimensionVariable(tv), _), rest) => match I.equal((dimension_variable_exponent((tv, all)), 0)) {
        true => surviving_dimension_variables((rest, all))
        false => Cons(tv, surviving_dimension_variables((rest, all)))
    }
    Cons(_, rest) => surviving_dimension_variables((rest, all))
}

dimension_variable_exponent : (ID.TypeVariableId, List<(R.DimensionAtom, Int)>) -> Int
dimension_variable_exponent (tv, terms) = match terms {
    Nil => 0
    Cons((R.DimensionVariable(other), n), rest) => match ID.type_var_id_equal((tv, other)) {
        true => I.add((n, dimension_variable_exponent((tv, rest))))
        false => dimension_variable_exponent((tv, rest))
    }
    Cons(_, rest) => dimension_variable_exponent((tv, rest))
}

dimension_scale : (List<(R.DimensionAtom, Int)>, Int, List<(R.DimensionAtom, Int)>) -> List<(R.DimensionAtom, Int)>
dimension_scale (terms, sign, acc) = match terms {
    Nil => acc
    Cons((a, n), rest) => dimension_scale((rest, sign, Cons((a, I.mul((sign, n))), acc)))
}

resolve_dimension_parts : (E.ResolveEnv, List<(Bool, A.TypeExpr)>, ByteSpan, List<(R.DimensionAtom, Int)>) -> (List<(R.DimensionAtom, Int)>, E.ResolveEnv)
resolve_dimension_parts (env, parts, sp, acc) = match parts {
    Nil => (acc, env)
    Cons((mul, part), rest) => {
        let (resolved, _, env1) = resolve_type_raw((env, part, "resolve.unknown-type"))
        let (terms, env2) = match (ordinary_index_kind((env1, part)), resolved) {
            (Some(ID.RKindDimension), R.RTypeDimension(ds, _)) => (ds, env1)
            (Some(ID.RKindDimension), R.RTypeHead(R.RefTypeVar(tv, _), _)) => (Cons((R.DimensionVariable(tv), 1), Nil), env1)
            _ => (Nil, invalid_index_kind((env1, sp)))
        }
        let sign = match mul {
            true => 1
            false => negate_int(1)
        }
        resolve_dimension_parts((env2, rest, sp, dimension_scale((terms, sign, acc))))
    }
}

invalid_index_kind : (E.ResolveEnv, ByteSpan) -> E.ResolveEnv
invalid_index_kind (env, sp) = E.add_diag((env, R.ResolveDiagnostic("resolve.type-kind", sp, Nil, "algebraic index has the wrong kind")))

ordinary_index_kind : (E.ResolveEnv, A.TypeExpr) -> Option<ID.ResolvedKind>
ordinary_index_kind (env, ty) = match ty {
    A.TypeTrace(_, _) => Some(ID.RKindIndex)
    A.TypeTraceConcat(_, _) => Some(ID.RKindIndex)
    A.TypeDimensionOne(_) => Some(ID.RKindDimension)
    A.TypeDimensionProduct(_, _) => Some(ID.RKindDimension)
    A.TypeNamed(ref, args, _) => ordinary_application_kind((type_head_kind((env, ref)), args))
    _ => Some(ID.RKindType)
}

ordinary_application_kind : (Option<ID.ResolvedKind>, List<A.TypeExpr>) -> Option<ID.ResolvedKind>
ordinary_application_kind (head, args) = match args {
    Nil => head
    Cons(_, rest) => match head {
        Some(ID.RKindArrow(_, result)) => ordinary_application_kind((Some(result), rest))
        _ => None
    }
}

check_index_arguments : (E.ResolveEnv, ID.ResolvedKind, List<A.TypeExpr>, ByteSpan, Bool) -> E.ResolveEnv
check_index_arguments (env, head, args, sp, original_index_free) = match args {
    Nil => env
    Cons(arg, rest) => match head {
        ID.RKindArrow(expected, result) => {
            let env1 = check_index_argument((env, expected, arg, sp))
            check_index_arguments((env1, result, rest, sp, original_index_free))
        }
        _ => match original_index_free {
            true => env
            false => E.add_diag((env, R.ResolveDiagnostic("kind.not-applicable", sp, Nil, "Indexed type constructor is overapplied")))
        }
    }
}

check_index_argument : (E.ResolveEnv, ID.ResolvedKind, A.TypeExpr, ByteSpan) -> E.ResolveEnv
check_index_argument (env, expected, arg, sp) = match ordinary_index_kind((env, arg)) {
    None => env
    Some(actual) => match ID.kind_equal((expected, actual)) {
        true => env
        false => match (kind_is_index_free(expected), kind_is_index_free(actual)) {
            (true, true) => env
            _ => invalid_index_kind((env, sp))
        }
    }
}

fold_type_apps : (R.ResolvedType, List<R.ResolvedType>, ByteSpan) -> R.ResolvedType
fold_type_apps (base, args, sp) = match args {
    Nil => base
    Cons(a, rest) => fold_type_apps((R.RTypeApp(base, a, sp), rest, sp))
}

resolve_type_head : (E.ResolveEnv, A.NameRef, ByteSpan, String) -> (R.ResolvedTypeRef, List<ID.TypeVariableId>, E.ResolveEnv)
resolve_type_head (env, ref, sp, unknown_reason) = match ref {
    A.Unqualified(sn) => resolve_unqualified_type_head((env, sn, unknown_reason))
    A.Qualified(al_sn, mem_sn, qsp) => resolve_qualified_type_head((env, al_sn, mem_sn, qsp))
}

resolve_unqualified_type_head : (E.ResolveEnv, A.SpannedName, String) -> (R.ResolvedTypeRef, List<ID.TypeVariableId>, E.ResolveEnv)
resolve_unqualified_type_head (env, lookup_name, unknown_reason) = {
    let A.SpannedName(w, sp, _) = lookup_name
    match E.lookup_named_type((env, lookup_name)) {
        None => (R.RefPrimitive(A.PrimUnit, sp), Nil, E.add_named_diag((env, unknown_reason, lookup_name, Nil, w)))
        Some(entry) => {
            let E.TypeEntry(_, target, _, _, _) = entry
            classify_type_head((env, target, lookup_name))
        }
    }
}

classify_type_head : (E.ResolveEnv, E.TypeTarget, A.SpannedName) -> (R.ResolvedTypeRef, List<ID.TypeVariableId>, E.ResolveEnv)
classify_type_head (env, target, lookup_name) = {
    let A.SpannedName(w, sp, _) = lookup_name
    match target {
        E.TNominal(nid, _) => (R.RefNominal(nid, sp), Nil, env)
        E.TTypeVar(tvid, kind) => match is_effect_row_kind(kind) {
            true => (R.RefTypeVar(tvid, sp), Cons(tvid, Nil), E.add_named_diag((env, "resolve.type-kind", lookup_name, Nil, w)))
            false => (R.RefTypeVar(tvid, sp), Cons(tvid, Nil), env)
        }
        E.TInterface(_, _) => (R.RefPrimitive(A.PrimUnit, sp), Nil, E.add_named_diag((env, "resolve.type-kind", lookup_name, Nil, w)))
        E.TEffect(_, _) => (R.RefPrimitive(A.PrimUnit, sp), Nil, E.add_named_diag((env, "resolve.type-kind", lookup_name, Nil, w)))
        E.TLaw(_) => (R.RefPrimitive(A.PrimUnit, sp), Nil, E.add_named_diag((env, "resolve.type-kind", lookup_name, Nil, w)))
    }
}

resolve_qualified_type_head : (E.ResolveEnv, A.SpannedName, A.SpannedName, ByteSpan) -> (R.ResolvedTypeRef, List<ID.TypeVariableId>, E.ResolveEnv)
resolve_qualified_type_head (env, lookup_name, member_name, qsp) = {
    let A.SpannedName(al, _, _) = lookup_name
    let A.SpannedName(mem, _, _) = member_name
    match E.lookup_named_alias((env, lookup_name)) {
        None => (R.RefPrimitive(A.PrimUnit, qsp), Nil, E.add_named_diag((env, "resolve.unknown-type", lookup_name, Nil, al)))
        Some(al_entry) => {
            let E.AliasEntry(_, summary, _) = al_entry
            match E.summary_find_nominal((summary, mem)) {
                Some(nom_exp) => {
                    let ID.NominalExport(_, nid, _, _, _, _, _) = nom_exp
                    (R.RefNominal(nid, qsp), Nil, env)
                }
                None => resolve_qualified_non_nominal((env, summary, member_name, qsp))
            }
        }
    }
}

resolve_qualified_non_nominal : (E.ResolveEnv, ID.ModuleSummary, A.SpannedName, ByteSpan) -> (R.ResolvedTypeRef, List<ID.TypeVariableId>, E.ResolveEnv)
resolve_qualified_non_nominal (env, summary, member_name, qsp) = {
    let A.SpannedName(mem, _, _) = member_name
    match E.summary_find_interface((summary, mem)) {
        Some(_) => (R.RefPrimitive(A.PrimUnit, qsp), Nil, E.add_named_diag((env, "resolve.type-kind", member_name, Nil, mem)))
        None => match E.summary_find_effect((summary, mem)) {
            Some(_) => (R.RefPrimitive(A.PrimUnit, qsp), Nil, E.add_named_diag((env, "resolve.type-kind", member_name, Nil, mem)))
            None => (R.RefPrimitive(A.PrimUnit, qsp), Nil, E.add_named_diag((env, "resolve.unavailable-export", member_name, Nil, mem)))
        }
    }
}

resolve_fn_type : (E.ResolveEnv, A.TypeExpr, A.TypeExpr, Option<A.EffectRow>, ByteSpan, String) -> (R.ResolvedType, List<ID.TypeVariableId>, E.ResolveEnv)
resolve_fn_type (env, a, r, eff, sp, unknown_reason) = {
    let (ra, u1, env1) = resolve_type((env, a, unknown_reason))
    let (rr, u2, env2) = resolve_type((env1, r, unknown_reason))
    let (reff, u3, env3) = resolve_effect_row_opt((env2, eff, unknown_reason))
    (R.RTypeFunction(ra, rr, reff, sp), append((u1, append((u2, u3)))), env3)
}

resolve_effect_row_opt : (E.ResolveEnv, Option<A.EffectRow>, String) -> (Option<R.ResolvedEffectRow>, List<ID.TypeVariableId>, E.ResolveEnv)
resolve_effect_row_opt (env, opt, unknown_reason) = match opt {
    None => (None, Nil, env)
    Some(er) => {
        let A.EffectRow(insts, tail, sp) = er
        let (rinsts, u1, env1) = resolve_effect_instances((env, insts, unknown_reason, Nil, Nil))
        let (rtail, u2, env2) = resolve_row_tail((env1, tail, unknown_reason))
        (Some(R.ResolvedEffectRow(reverse(rinsts), rtail, sp)), append((u1, u2)), env2)
    }
}

pub resolve_effect_instances : (E.ResolveEnv, List<A.EffectInstance>, String, List<R.ResolvedEffectInstance>, List<ID.TypeVariableId>) -> (List<R.ResolvedEffectInstance>, List<ID.TypeVariableId>, E.ResolveEnv)
resolve_effect_instances (env, insts, unknown_reason, acc, used) = match insts {
    Nil => (acc, used, env)
    Cons(inst, rest) => {
        let A.EffectInstance(ref, args, sp) = inst
        let (eid, kinds, env1) = resolve_effect_ref((env, ref, sp))
        let (rargs, u1, env2) = resolve_type_list((env1, args, unknown_reason, Nil, used))
        let env3 = match I.equal((length(E.env_diags(env1)), length(E.env_diags(env2)))) {
            false => env2
            true => check_effect_arguments((env2, kinds, args, sp))
        }
        resolve_effect_instances((env3, rest, unknown_reason, Cons(R.ResolvedEffectInstance(eid, reverse(rargs), sp), acc), u1))
    }
}

check_effect_arguments : (E.ResolveEnv, Option<List<ID.ResolvedKind>>, List<A.TypeExpr>, ByteSpan) -> E.ResolveEnv
check_effect_arguments (env, kinds, args, sp) = match kinds {
    None => env
    Some(expected) => match I.equal((length(expected), length(args))) {
        true => check_effect_argument_kinds((env, expected, args, sp))
        false => E.add_diag((env, R.ResolveDiagnostic("kind.arity", sp, Nil, "Wrong number of effect arguments")))
    }
}

check_effect_argument_kinds : (E.ResolveEnv, List<ID.ResolvedKind>, List<A.TypeExpr>, ByteSpan) -> E.ResolveEnv
check_effect_argument_kinds (env, expected, args, sp) = match expected {
    Nil => env
    Cons(kind, ks) => match args {
        Nil => env
        Cons(arg, rest) => {
            let env1 = match type_has_kind((env, arg, kind)) {
                true => env
                false => E.add_diag((env, R.ResolveDiagnostic(index_argument_reason((env, arg)), sp, Nil, "Effect argument does not have the declared parameter kind")))
            }
            check_effect_argument_kinds((env1, ks, rest, sp))
        }
    }
}

surface_has_index : (E.ResolveEnv, A.TypeExpr) -> Bool
surface_has_index (env, ty) = match ty {
    A.TypeTrace(_, _) => true
    A.TypeTraceConcat(_, _) => true
    A.TypeDimensionOne(_) => true
    A.TypeDimensionProduct(_, _) => true
    A.TypeNamed(ref, args, _) => match type_head_kind((env, ref)) {
        Some(kind) => match kind_is_index_free(kind) {
            true => surface_indices((env, args))
            false => true
        }
        None => surface_indices((env, args))
    }
    A.TypeTuple(items, _) => surface_indices((env, items))
    A.TypeFunction(a, r, _, _) => surface_indices((env, Cons(a, Cons(r, Nil))))
    A.TypeQualified(_, inner, _) => surface_has_index((env, inner))
    A.TypeUsage(_, inner, _) => surface_has_index((env, inner))
    A.TypeSupport(_, inner, _) => surface_has_index((env, inner))
    A.TypeAuthority(_, inner, _) => surface_has_index((env, inner))
    _ => false
}

surface_indices : (E.ResolveEnv, List<A.TypeExpr>) -> Bool
surface_indices (env, types) = match types {
    Nil => false
    Cons(ty, rest) => match surface_has_index((env, ty)) {
        true => true
        false => surface_indices((env, rest))
    }
}

index_argument_reason : (E.ResolveEnv, A.TypeExpr) -> String
index_argument_reason (env, ty) = match surface_has_index((env, ty)) {
    true => "kind.index-free-argument"
    false => "kind.argument"
}

type_has_kind : (E.ResolveEnv, A.TypeExpr, ID.ResolvedKind) -> Bool
type_has_kind (env, ty, expected) = match synth_argument_kind((env, ty)) {
    None => false
    Some(found) => ID.kind_equal((found, expected))
}

synth_argument_kind : (E.ResolveEnv, A.TypeExpr) -> Option<ID.ResolvedKind>
synth_argument_kind (env, ty) = match ty {
    A.TypePrimitive(_, _) => Some(ID.RKindType)
    A.TypeTrace(_, _) => None
    A.TypeTraceConcat(_, _) => None
    A.TypeDimensionOne(_) => None
    A.TypeDimensionProduct(_, _) => None
    A.TypeNamed(ref, args, _) => apply_argument_kinds((env, type_head_kind((env, ref)), args))
    A.TypeTuple(items, _) => value_argument_kind((env, items))
    A.TypeFunction(dom, cod, _, _) => value_argument_kind((env, Cons(dom, Cons(cod, Nil))))
    A.TypeQualified(_, inner, _) => value_argument_kind((env, Cons(inner, Nil)))
    A.TypeUsage(_, inner, _) => value_argument_kind((env, Cons(inner, Nil)))
    A.TypeSupport(_, inner, _) => value_argument_kind((env, Cons(inner, Nil)))
    A.TypeAuthority(_, inner, _) => value_argument_kind((env, Cons(inner, Nil)))
}

value_argument_kind : (E.ResolveEnv, List<A.TypeExpr>) -> Option<ID.ResolvedKind>
value_argument_kind (env, types) = match types {
    Nil => Some(ID.RKindType)
    Cons(ty, rest) => match type_has_kind((env, ty, ID.RKindType)) {
        true => value_argument_kind((env, rest))
        false => None
    }
}

apply_argument_kinds : (E.ResolveEnv, Option<ID.ResolvedKind>, List<A.TypeExpr>) -> Option<ID.ResolvedKind>
apply_argument_kinds (env, head, args) = match head {
    None => None
    Some(kind) => match kind_is_index_free(kind) {
        false => None
        true => apply_known_argument_kinds((env, kind, args))
    }
}

kind_is_index_free : ID.ResolvedKind -> Bool
kind_is_index_free kind = match kind {
    ID.RKindIndex => false
    ID.RKindDimension => false
    ID.RKindEvent => false
    ID.RKindArrow(dom, cod) => match kind_is_index_free(dom) {
        false => false
        true => kind_is_index_free(cod)
    }
    _ => true
}

apply_known_argument_kinds : (E.ResolveEnv, ID.ResolvedKind, List<A.TypeExpr>) -> Option<ID.ResolvedKind>
apply_known_argument_kinds (env, head, args) = match args {
    Nil => Some(head)
    Cons(arg, rest) => match head {
        ID.RKindArrow(expected, result) => match type_has_kind((env, arg, expected)) {
            true => apply_known_argument_kinds((env, result, rest))
            false => None
        }
        _ => None
    }
}

type_head_kind : (E.ResolveEnv, A.NameRef) -> Option<ID.ResolvedKind>
type_head_kind (env, ref) = match ref {
    A.Unqualified(sn) => {
        let A.SpannedName(name, _, _) = sn
        match E.lookup_named_type((env, sn)) {
            None => None
            Some(entry) => type_entry_kind(entry)
        }
    }
    A.Qualified(al, member, _) => qualified_nominal_kind((env, al, member))
}

type_entry_kind : E.TypeEntry -> Option<ID.ResolvedKind>
type_entry_kind (E.TypeEntry(_, target, _, _, _)) = match target {
    E.TNominal(_, kind) => Some(kind)
    E.TTypeVar(_, kind) => Some(kind)
    _ => None
}

qualified_nominal_kind : (E.ResolveEnv, A.SpannedName, A.SpannedName) -> Option<ID.ResolvedKind>
qualified_nominal_kind (env, al, member) = {
    let A.SpannedName(name, _, _) = member
    match E.lookup_named_alias((env, al)) {
        None => None
        Some(entry) => {
            let E.AliasEntry(_, summary, _) = entry
            match E.summary_find_nominal((summary, name)) {
                None => None
                Some(nominal) => {
                    let ID.NominalExport(_, _, _, params, _, category, _) = nominal
                    Some(match category {
                        ID.EventNominal => ID.RKindEvent
                        ID.UnitNominal => ID.RKindDimension
                        ID.OrdinaryNominal => ID.nominal_kind(ID.parameter_kinds(params))
                    })
                }
            }
        }
    }
}

resolve_effect_ref : (E.ResolveEnv, A.NameRef, ByteSpan) -> (ID.EffectId, Option<List<ID.ResolvedKind>>, E.ResolveEnv)
resolve_effect_ref (env, ref, sp) = {
    let fallback = ID.EffectId(E.env_module_id(env), 0)
    match ref {
        A.Unqualified(sn) => resolve_unqualified_effect((env, fallback, sn))
        A.Qualified(al_sn, mem_sn, _) => resolve_qualified_effect((env, fallback, al_sn, mem_sn))
    }
}

resolve_unqualified_effect : (E.ResolveEnv, ID.EffectId, A.SpannedName) -> (ID.EffectId, Option<List<ID.ResolvedKind>>, E.ResolveEnv)
resolve_unqualified_effect (env, fallback, lookup_name) = {
    let A.SpannedName(w, _, _) = lookup_name
    match E.lookup_named_type((env, lookup_name)) {
        None => (fallback, None, E.add_named_diag((env, "resolve.unknown-type", lookup_name, Nil, w)))
        Some(entry) => {
            let E.TypeEntry(_, target, _, _, _) = entry
            match target {
                E.TEffect(eid, kinds) => (eid, Some(kinds), env)
                _ => (fallback, None, E.add_named_diag((env, "resolve.type-kind", lookup_name, Nil, w)))
            }
        }
    }
}

resolve_qualified_effect : (E.ResolveEnv, ID.EffectId, A.SpannedName, A.SpannedName) -> (ID.EffectId, Option<List<ID.ResolvedKind>>, E.ResolveEnv)
resolve_qualified_effect (env, fallback, lookup_name, member_name) = {
    let A.SpannedName(al, _, _) = lookup_name
    let A.SpannedName(mem, _, _) = member_name
    match E.lookup_named_alias((env, lookup_name)) {
        None => (fallback, None, E.add_named_diag((env, "resolve.unknown-type", lookup_name, Nil, al)))
        Some(al_entry) => {
            let E.AliasEntry(_, summary, _) = al_entry
            match E.summary_find_effect((summary, mem)) {
                Some(eff_exp) => {
                    let ID.EffectExport(_, eid, params, _, _) = eff_exp
                    (eid, Some(ID.parameter_kinds(params)), env)
                }
                None => (fallback, None, E.add_named_diag((env, "resolve.unavailable-export", member_name, Nil, mem)))
            }
        }
    }
}

resolve_row_tail : (E.ResolveEnv, Option<A.SpannedName>, String) -> (Option<ID.TypeVariableId>, List<ID.TypeVariableId>, E.ResolveEnv)
resolve_row_tail (env, opt, unknown_reason) = match opt {
    None => (None, Nil, env)
    Some(sn) => resolve_row_tail_name((env, sn, unknown_reason))
}

resolve_row_tail_name : (E.ResolveEnv, A.SpannedName, String) -> (Option<ID.TypeVariableId>, List<ID.TypeVariableId>, E.ResolveEnv)
resolve_row_tail_name (env, lookup_name, unknown_reason) = {
    let A.SpannedName(w, _, _) = lookup_name
    match E.lookup_named_type((env, lookup_name)) {
        None => (None, Nil, E.add_named_diag((env, unknown_reason, lookup_name, Nil, w)))
        Some(entry) => {
            let E.TypeEntry(_, target, _, _, _) = entry
            match target {
                E.TTypeVar(tvid, kind) => match is_effect_row_kind(kind) {
                    true => (Some(tvid), Cons(tvid, Nil), env)
                    false => (Some(tvid), Cons(tvid, Nil), E.add_named_diag((env, "resolve.type-kind", lookup_name, Nil, w)))
                }
                _ => (None, Nil, E.add_named_diag((env, "resolve.type-kind", lookup_name, Nil, w)))
            }
        }
    }
}

resolve_qualified_type : (E.ResolveEnv, List<A.InterfaceApp>, A.TypeExpr, ByteSpan, String) -> (R.ResolvedType, List<ID.TypeVariableId>, E.ResolveEnv)
resolve_qualified_type (env, apps, body, sp, unknown_reason) = {
    let (rapps, u1, env1) = resolve_interface_app_list((env, apps, unknown_reason, Nil, Nil))
    let (rbody, u2, env2) = resolve_type((env1, body, unknown_reason))
    (R.RTypeQualified(reverse(rapps), rbody, sp), append((u1, u2)), env2)
}

resolve_support_type : (E.ResolveEnv, List<A.SupportBound>, A.TypeExpr, ByteSpan, String) -> (R.ResolvedType, List<ID.TypeVariableId>, E.ResolveEnv)
resolve_support_type (env, bounds, body, sp, unknown_reason) = {
    let (rbounds, u1, env1) = resolve_support_bounds((env, bounds, Nil, Nil))
    let (rbody, u2, env2) = resolve_type((env1, body, unknown_reason))
    (R.RTypeSupport(reverse(rbounds), rbody, sp), append((u1, u2)), env2)
}

resolve_authority_type : (E.ResolveEnv, List<A.AuthorityStep>, A.TypeExpr, ByteSpan, String) -> (R.ResolvedType, List<ID.TypeVariableId>, E.ResolveEnv)
resolve_authority_type (env, steps, body, sp, unknown_reason) = {
    let (rsteps, u1, env1) = resolve_authority_steps((env, steps, Nil, Nil))
    let (rbody, u2, env2) = resolve_type((env1, body, unknown_reason))
    (R.RTypeAuthority(reverse(rsteps), rbody, sp), append((u1, u2)), env2)
}

resolve_authority_steps : (E.ResolveEnv, List<A.AuthorityStep>, List<R.ResolvedAuthorityStep>, List<ID.TypeVariableId>) -> (List<R.ResolvedAuthorityStep>, List<ID.TypeVariableId>, E.ResolveEnv)
resolve_authority_steps (env, steps, acc, used) = match steps {
    Nil => (acc, used, env)
    Cons(A.AuthorityStep(ref, p1_sn, p2_sn, sp), rest) => {
        let (sref_opt, u1, env1) = resolve_scope_ref((env, ref, sp))
        let (p1_opt, env2) = resolve_scope_phase((env1, p1_sn))
        let (p2_opt, env3) = resolve_scope_phase((env2, p2_sn))
        let next_acc = push_authority_step((sref_opt, p1_opt, p2_opt, sp, acc))
        resolve_authority_steps((env3, rest, next_acc, append((u1, used))))
    }
}

push_authority_step : (Option<R.ResolvedScopeRef>, Option<R.ResolvedScopePhase>, Option<R.ResolvedScopePhase>, ByteSpan, List<R.ResolvedAuthorityStep>) -> List<R.ResolvedAuthorityStep>
push_authority_step (sref_opt, p1_opt, p2_opt, sp, acc) = match sref_opt {
    None => acc
    Some(sref) => match p1_opt {
        None => acc
        Some(p1) => match p2_opt {
            None => acc
            Some(p2) => Cons(R.ResolvedAuthorityStep(sref, p1, p2, sp), acc)
        }
    }
}

resolve_scope_phase : (E.ResolveEnv, A.SpannedName) -> (Option<R.ResolvedScopePhase>, E.ResolveEnv)
resolve_scope_phase (env, sn) = {
    let A.SpannedName(w, sp, _) = sn
    match S.equal((w, "Unissued")) {
        true => (Some(R.RPhaseUnissued), env)
        false => match S.equal((w, "Live")) {
            true => (Some(R.RPhaseLive), env)
            false => match S.equal((w, "Closed")) {
                true => (Some(R.RPhaseClosed), env)
                false => (None, E.add_diag((env, R.ResolveDiagnostic("resolve.unknown-type", sp, Nil, w))))
            }
        }
    }
}

resolve_scope_ref : (E.ResolveEnv, A.NameRef, ByteSpan) -> (Option<R.ResolvedScopeRef>, List<ID.TypeVariableId>, E.ResolveEnv)
resolve_scope_ref (env, ref, sp) = {
    let (rhead, used, env1) = resolve_type_head((env, ref, sp, "resolve.unknown-type"))
    match rhead {
        R.RefNominal(nid, _) => check_scope_nominal((env1, ref, nid, sp, used))
        R.RefTypeVar(tvid, _) => check_scope_tv((env1, ref, tvid, sp, used))
        R.RefPrimitive(_, _) => (None, used, E.add_diag((env1, R.ResolveDiagnostic("resolve.type-kind", sp, Nil, "expected Scope"))))
    }
}

is_scope_kind : ID.ResolvedKind -> Bool
is_scope_kind kind = match kind {
    ID.RKindScope => true
    _ => false
}

check_scope_nominal : (E.ResolveEnv, A.NameRef, ID.NominalId, ByteSpan, List<ID.TypeVariableId>) -> (Option<R.ResolvedScopeRef>, List<ID.TypeVariableId>, E.ResolveEnv)
check_scope_nominal (env, ref, nid, sp, used) = match ref {
    A.Unqualified(sn) => match E.lookup_named_type((env, sn)) {
        Some(E.TypeEntry(_, E.TNominal(_, ID.RKindScope), _, _, _)) => (Some(R.RScopeNominal(nid)), used, env)
        _ => (None, used, E.add_diag((env, R.ResolveDiagnostic("resolve.type-kind", sp, Nil, "expected Scope"))))
    }
    A.Qualified(_, _, _) => (None, used, E.add_diag((env, R.ResolveDiagnostic("resolve.type-kind", sp, Nil, "expected Scope"))))
}

check_scope_tv : (E.ResolveEnv, A.NameRef, ID.TypeVariableId, ByteSpan, List<ID.TypeVariableId>) -> (Option<R.ResolvedScopeRef>, List<ID.TypeVariableId>, E.ResolveEnv)
check_scope_tv (env, ref, tvid, sp, used) = match ref {
    A.Unqualified(sn) => match E.lookup_named_type((env, sn)) {
        Some(E.TypeEntry(_, E.TTypeVar(_, ID.RKindScope), _, _, _)) => (Some(R.RScopeVar(tvid)), used, env)
        _ => (None, used, E.add_diag((env, R.ResolveDiagnostic("resolve.type-kind", sp, Nil, "expected Scope"))))
    }
    A.Qualified(_, _, _) => (None, used, E.add_diag((env, R.ResolveDiagnostic("resolve.type-kind", sp, Nil, "expected Scope"))))
}

resolve_support_bounds : (E.ResolveEnv, List<A.SupportBound>, List<R.ResolvedSupportBound>, List<ID.TypeVariableId>) -> (List<R.ResolvedSupportBound>, List<ID.TypeVariableId>, E.ResolveEnv)
resolve_support_bounds (env, bounds, acc, used) = match bounds {
    Nil => (acc, used, env)
    Cons(b, rest) => match b {
        A.SupportProjection(sn, sp) => resolve_support_proj((env, sn, sp, rest, acc, used))
        A.SupportScope(ref, sp) => {
            let (sref_opt, u1, env1) = resolve_scope_ref((env, ref, sp))
            let next_acc = match sref_opt {
                Some(R.RScopeNominal(nid)) => Cons(R.RSupportScope(nid, sp), acc)
                Some(R.RScopeVar(tvid)) => Cons(R.RSupportScopeVar(tvid, sp), acc)
                None => acc
            }
            resolve_support_bounds((env1, rest, next_acc, append((u1, used))))
        }
    }
}

resolve_support_proj : (E.ResolveEnv, A.SpannedName, ByteSpan, List<A.SupportBound>, List<R.ResolvedSupportBound>, List<ID.TypeVariableId>) -> (List<R.ResolvedSupportBound>, List<ID.TypeVariableId>, E.ResolveEnv)
resolve_support_proj (env, lookup_name, sp, rest, acc, used) = {
    let A.SpannedName(w, _, _) = lookup_name
    match E.lookup_named_type((env, lookup_name)) {
        None => resolve_support_bounds((E.add_named_diag((env, "resolve.unknown-type", lookup_name, Nil, w)), rest, acc, used))
        Some(entry) => {
            let E.TypeEntry(_, target, _, _, _) = entry
            resolve_support_proj_target((env, target, lookup_name, sp, rest, acc, used))
        }
    }
}

resolve_support_proj_target : (E.ResolveEnv, E.TypeTarget, A.SpannedName, ByteSpan, List<A.SupportBound>, List<R.ResolvedSupportBound>, List<ID.TypeVariableId>) -> (List<R.ResolvedSupportBound>, List<ID.TypeVariableId>, E.ResolveEnv)
resolve_support_proj_target (env, target, lookup_name, sp, rest, acc, used) = {
    let A.SpannedName(w, _, _) = lookup_name
    match target {
        E.TTypeVar(tvid, kind) => match is_type_kind(kind) {
            true => resolve_support_bounds((env, rest, Cons(R.RSupportProjection(tvid, sp), acc), Cons(tvid, used)))
            false => resolve_support_bounds((E.add_named_diag((env, "resolve.type-kind", lookup_name, Nil, w)), rest, acc, used))
        }
        _ => resolve_support_bounds((E.add_named_diag((env, "resolve.type-kind", lookup_name, Nil, w)), rest, acc, used))
    }
}

pub resolve_interface_app_list : (E.ResolveEnv, List<A.InterfaceApp>, String, List<R.ResolvedInterfaceApp>, List<ID.TypeVariableId>) -> (List<R.ResolvedInterfaceApp>, List<ID.TypeVariableId>, E.ResolveEnv)
resolve_interface_app_list (env, apps, unknown_reason, acc, used) = match apps {
    Nil => (acc, used, env)
    Cons(app, rest) => {
        let (rapp, u1, env1) = resolve_interface_app((env, app, unknown_reason))
        resolve_interface_app_list((env1, rest, unknown_reason, Cons(rapp, acc), append((u1, used))))
    }
}

pub resolve_interface_app : (E.ResolveEnv, A.InterfaceApp, String) -> (R.ResolvedInterfaceApp, List<ID.TypeVariableId>, E.ResolveEnv)
resolve_interface_app (env, app, unknown_reason) = {
    let A.InterfaceApp(target, args, sp) = app
    let (iid, _, env1) = resolve_interface_ref((env, target, sp))
    let (rargs, used, env2) = resolve_type_list((env1, args, unknown_reason, Nil, Nil))
    (R.ResolvedInterfaceApp(iid, reverse(rargs), sp), used, env2)
}

pub resolve_lexical_interface_app : (E.ResolveEnv, A.InterfaceApp, String) -> (R.ResolvedInterfaceApp, List<ID.TypeVariableId>, E.ResolveEnv)
resolve_lexical_interface_app (env, app, unknown_reason) = {
    let A.InterfaceApp(target, args, sp) = app
    let (iid, kinds, env1) = resolve_interface_ref((env, target, sp))
    let (rargs, used, env2) = resolve_type_list((env1, args, unknown_reason, Nil, Nil))
    let env3 = match I.equal((length(E.env_diags(env1)), length(E.env_diags(env2)))) {
        false => env2
        true => check_interface_arguments((env2, kinds, args, sp))
    }
    (R.ResolvedInterfaceApp(iid, reverse(rargs), sp), used, env3)
}

type_expr_span : A.TypeExpr -> ByteSpan
type_expr_span ty = match ty {
    A.TypePrimitive(_, sp) => sp
    A.TypeNamed(_, _, sp) => sp
    A.TypeTuple(_, sp) => sp
    A.TypeFunction(_, _, _, sp) => sp
    A.TypeQualified(_, _, sp) => sp
    A.TypeUsage(_, _, sp) => sp
    A.TypeSupport(_, _, sp) => sp
    A.TypeAuthority(_, _, sp) => sp
    A.TypeTrace(_, sp) => sp
    A.TypeTraceConcat(_, sp) => sp
    A.TypeDimensionOne(sp) => sp
    A.TypeDimensionProduct(_, sp) => sp
}

check_interface_arguments : (E.ResolveEnv, Option<List<ID.ResolvedKind>>, List<A.TypeExpr>, ByteSpan) -> E.ResolveEnv
check_interface_arguments (env, kinds, args, sp) = match kinds {
    None => env
    Some(expected) => match I.equal((length(expected), length(args))) {
        true => check_interface_argument_kinds((env, expected, args))
        false => E.add_diag((env, R.ResolveDiagnostic("interface.argument-count", sp, Nil, "Wrong number of interface arguments")))
    }
}

check_interface_argument_kinds : (E.ResolveEnv, List<ID.ResolvedKind>, List<A.TypeExpr>) -> E.ResolveEnv
check_interface_argument_kinds (env, expected, args) = match expected {
    Nil => env
    Cons(kind, ks) => match args {
        Nil => env
        Cons(arg, rest) => {
            let env1 = match type_has_kind((env, arg, kind)) {
                true => env
                false => E.add_diag((env, R.ResolveDiagnostic(index_argument_reason((env, arg)), type_expr_span(arg), Nil, "Interface argument does not have the declared parameter kind")))
            }
            check_interface_argument_kinds((env1, ks, rest))
        }
    }
}

pub resolve_interface_ref : (E.ResolveEnv, A.NameRef, ByteSpan) -> (ID.InterfaceId, Option<List<ID.ResolvedKind>>, E.ResolveEnv)
resolve_interface_ref (env, ref, sp) = {
    let fallback = ID.InterfaceId(E.env_module_id(env), 0)
    match ref {
        A.Unqualified(sn) => resolve_unqualified_interface((env, fallback, sn))
        A.Qualified(al_sn, mem_sn, _) => resolve_qualified_interface((env, fallback, al_sn, mem_sn))
    }
}

resolve_unqualified_interface : (E.ResolveEnv, ID.InterfaceId, A.SpannedName) -> (ID.InterfaceId, Option<List<ID.ResolvedKind>>, E.ResolveEnv)
resolve_unqualified_interface (env, fallback, lookup_name) = {
    let A.SpannedName(w, _, _) = lookup_name
    match E.lookup_named_type((env, lookup_name)) {
        None => (fallback, None, E.add_named_diag((env, "resolve.unknown-type", lookup_name, Nil, w)))
        Some(entry) => {
            let E.TypeEntry(_, target, _, _, _) = entry
            match target {
                E.TInterface(iid, kinds) => (iid, Some(kinds), env)
                _ => (fallback, None, E.add_named_diag((env, "resolve.interface-kind", lookup_name, Nil, w)))
            }
        }
    }
}

resolve_qualified_interface : (E.ResolveEnv, ID.InterfaceId, A.SpannedName, A.SpannedName) -> (ID.InterfaceId, Option<List<ID.ResolvedKind>>, E.ResolveEnv)
resolve_qualified_interface (env, fallback, lookup_name, member_name) = {
    let A.SpannedName(al, _, _) = lookup_name
    let A.SpannedName(mem, _, _) = member_name
    match E.lookup_named_alias((env, lookup_name)) {
        None => (fallback, None, E.add_named_diag((env, "resolve.unknown-type", lookup_name, Nil, al)))
        Some(al_entry) => {
            let E.AliasEntry(_, summary, _) = al_entry
            match E.summary_find_interface((summary, mem)) {
                Some(if_exp) => {
                    let ID.InterfaceExport(_, iid, params, _, _) = if_exp
                    (iid, Some(ID.parameter_kinds(params)), env)
                }
                None => resolve_qualified_non_interface((env, fallback, summary, member_name))
            }
        }
    }
}

resolve_qualified_non_interface : (E.ResolveEnv, ID.InterfaceId, ID.ModuleSummary, A.SpannedName) -> (ID.InterfaceId, Option<List<ID.ResolvedKind>>, E.ResolveEnv)
resolve_qualified_non_interface (env, fallback, summary, member_name) = {
    let A.SpannedName(mem, _, _) = member_name
    match E.summary_find_nominal((summary, mem)) {
        Some(_) => (fallback, None, E.add_named_diag((env, "resolve.interface-kind", member_name, Nil, mem)))
        None => match E.summary_find_effect((summary, mem)) {
            Some(_) => (fallback, None, E.add_named_diag((env, "resolve.interface-kind", member_name, Nil, mem)))
            None => (fallback, None, E.add_named_diag((env, "resolve.unavailable-export", member_name, Nil, mem)))
        }
    }
}

resolve_value_types : (E.ResolveEnv, List<A.TypeExpr>, String, List<R.ResolvedType>, List<ID.TypeVariableId>) -> (List<R.ResolvedType>, List<ID.TypeVariableId>, E.ResolveEnv)
resolve_value_types (env, tys, unknown_reason, acc, used) = match tys {
    Nil => (acc, used, env)
    Cons(t, rest) => {
        let (rt, u1, env1) = resolve_type((env, t, unknown_reason))
        resolve_value_types((env1, rest, unknown_reason, Cons(rt, acc), append((u1, used))))
    }
}

pub resolve_type_list : (E.ResolveEnv, List<A.TypeExpr>, String, List<R.ResolvedType>, List<ID.TypeVariableId>) -> (List<R.ResolvedType>, List<ID.TypeVariableId>, E.ResolveEnv)
resolve_type_list (env, tys, unknown_reason, acc, used) = match tys {
    Nil => (acc, used, env)
    Cons(t, rest) => {
        let (rt, u1, env1) = resolve_type_raw((env, t, unknown_reason))
        resolve_type_list((env1, rest, unknown_reason, Cons(rt, acc), append((u1, used))))
    }
}

is_type_kind : ID.ResolvedKind -> Bool
is_type_kind k = match k {
    ID.RKindType => true
    _ => false
}

is_effect_row_kind : ID.ResolvedKind -> Bool
is_effect_row_kind k = match k {
    ID.RKindEffectRow => true
    _ => false
}

contains_param : (List<A.TypeParam>, A.SpannedName) -> Bool
contains_param (list, target) = match list {
    Nil => false
    Cons(A.TypeParam(name, _, _), rest) => match E.same_name((name, target)) {
        true => true
        false => contains_param((rest, target))
    }
}

contains_tvid : (List<ID.TypeVariableId>, ID.TypeVariableId) -> Bool
contains_tvid (list, target) = match list {
    Nil => false
    Cons(id, rest) => match ID.type_var_id_equal((id, target)) {
        true => true
        false => contains_tvid((rest, target))
    }
}
