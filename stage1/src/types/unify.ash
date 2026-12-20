//! Isolated semantic type rules: kinding, structural equality, unification, exposure, and schemes (AD-0006).
import @builtin.integer as I
import @std.core.ord (Lt, EqOrd, compare_int, negate_int)
import @std.core.option (Option, None, Some)
import @std.data.list (List, Nil, Cons, append, reverse, length)
import @stage1.source (ByteSpan)
import @stage1.surface.ast as A
import @stage1.resolve.ids as ID
import @stage1.resolve.resolved as R
import @stage1.types.ty as T
import @stage1.types.qual as Q

/// Substitution map for local type and effect-row metavariables.
pub type NominalSupport = NominalSupport(ID.NominalId, List<ID.TypeVarRecord>, List<T.Ty>, Q.ValueUsage, ID.NominalCategory)

type SupportTemplate = SupportTemplate(ID.NominalId, List<ID.TypeVarRecord>, List<Q.SupportAtom>, Q.ValueUsage, ID.NominalCategory)

type IndexEquation = IndexEquation(T.Ty, T.Ty, ByteSpan)

type IndexDebt = IndexDebt(T.Ty, ByteSpan)
type IndexLink = IndexLink(ID.TypeVariableId, T.Ty, ByteSpan)
type IndexRestrictions = IndexRestrictions(List<ID.TypeVariableId>, List<IndexDebt>, List<IndexLink>)

type CoreIndexContext = CoreIndexContext(List<(ID.BinderId, T.Scheme)>, List<ID.TypeVarRecord>, Int)
type SubstInfo = SubstInfo(List<(Int, ByteSpan)>, Bool, Option<ByteSpan>, List<IndexEquation>, IndexRestrictions, CoreIndexContext)
pub type Subst = Subst(List<(Int, T.Ty)>, List<(Int, T.EffectRowTy)>, List<SupportTemplate>, SubstInfo)

pub empty_subst : Unit -> Subst
empty_subst () = Subst(Nil, Nil, Nil, SubstInfo(Nil, false, None, Nil, IndexRestrictions(Nil, Nil, Nil), CoreIndexContext(Nil, Nil, 0)))

lookup_ty_meta : (Int, List<(Int, T.Ty)>) -> Option<T.Ty>
lookup_ty_meta (id, xs) = match xs {
    Nil => None
    Cons(pair, rest) => {
        let (k, v) = pair
        match I.equal((k, id)) {
            true => Some(v)
            false => lookup_ty_meta((id, rest))
        }
    }
}

lookup_row_meta : (Int, List<(Int, T.EffectRowTy)>) -> Option<T.EffectRowTy>
lookup_row_meta (id, xs) = match xs {
    Nil => None
    Cons(pair, rest) => {
        let (k, v) = pair
        match I.equal((k, id)) {
            true => Some(v)
            false => lookup_row_meta((id, rest))
        }
    }
}

bind_ty_meta : (Subst, Int, T.Ty) -> Subst
bind_ty_meta (sub, id, ty) = {
    let Subst(ts, rs, templates, info) = sub
    Subst(Cons((id, ty), ts), rs, templates, info)
}

bind_row_meta : (Subst, Int, T.EffectRowTy) -> Subst
bind_row_meta (sub, id, row) = {
    let Subst(ts, rs, templates, info) = sub
    Subst(ts, Cons((id, row), rs), templates, info)
}

/// Constructs a normalized type-constructor application, beta-reducing partial nominal heads.
pub make_ty_app : (T.Ty, List<T.Ty>) -> T.Ty
make_ty_app (head, args) = match args {
    Nil => head
    Cons(_, _) => match head {
        T.TyNominal(nid, prefix) => T.TyNominal(nid, append((prefix, args)))
        T.TyApp(inner, prefix) => T.TyApp(inner, append((prefix, args)))
        _ => T.TyApp(head, args)
    }
}

// --- Canonical trace words ---

canonical_trace : List<T.TraceAtom> -> T.Ty
canonical_trace atoms = match atoms {
    Cons(T.TraceVariable(tv), Nil) => T.TyVar(tv)
    Cons(T.TraceMeta(id), Nil) => T.TyMeta(id)
    _ => T.TyTrace(atoms)
}

resolved_trace_atoms : List<R.TraceAtom> -> List<T.TraceAtom>
resolved_trace_atoms items = match items {
    Nil => Nil
    Cons(R.TraceEvent(id), rest) => Cons(T.TraceEvent(id), resolved_trace_atoms(rest))
    Cons(R.TraceVariable(tv), rest) => Cons(T.TraceVariable(tv), resolved_trace_atoms(rest))
}

trace_atoms : T.Ty -> Option<List<T.TraceAtom>>
trace_atoms ty = match ty {
    T.TyTrace(atoms) => Some(atoms)
    T.TyVar(tv) => Some(Cons(T.TraceVariable(tv), Nil))
    T.TyMeta(id) => Some(Cons(T.TraceMeta(id), Nil))
    _ => None
}

trace_atom_equal : (T.TraceAtom, T.TraceAtom) -> Bool
trace_atom_equal (a, b) = match (a, b) {
    (T.TraceEvent(x), T.TraceEvent(y)) => ID.nominal_id_equal((x, y))
    (T.TraceVariable(x), T.TraceVariable(y)) => ID.type_var_id_equal((x, y))
    (T.TraceMeta(x), T.TraceMeta(y)) => I.equal((x, y))
    _ => false
}

trace_words_equal : (List<T.TraceAtom>, List<T.TraceAtom>) -> Bool
trace_words_equal (a, b) = match (a, b) {
    (Nil, Nil) => true
    (Cons(x, xs), Cons(y, ys)) => match trace_atom_equal((x, y)) {
        true => trace_words_equal((xs, ys))
        false => false
    }
    _ => false
}

trace_occurs : (Int, List<T.TraceAtom>) -> Bool
trace_occurs (id, atoms) = match atoms {
    Nil => false
    Cons(T.TraceMeta(other), rest) => match I.equal((id, other)) {
        true => true
        false => trace_occurs((id, rest))
    }
    Cons(_, rest) => trace_occurs((id, rest))
}

pub trace_has_meta : List<T.TraceAtom> -> Bool
trace_has_meta atoms = match atoms {
    Nil => false
    Cons(T.TraceMeta(_), _) => true
    Cons(_, rest) => trace_has_meta(rest)
}

trace_apply : (List<T.TraceAtom>, T.TraceAtom -> Option<List<T.TraceAtom>>, List<T.TraceAtom>) -> T.Ty
trace_apply (atoms, replace, acc) = match atoms {
    Nil => canonical_trace(reverse(acc))
    Cons(atom, rest) => match replace(atom) {
        Some(repl) => trace_apply((rest, replace, append((reverse(repl), acc))))
        None => T.TyError
    }
}

trace_apply_meta : Subst -> T.TraceAtom -> Option<List<T.TraceAtom>>
trace_apply_meta sub atom = match atom {
    T.TraceMeta(id) => trace_atoms(apply_subst_ty((sub, T.TyMeta(id))))
    _ => Some(Cons(atom, Nil))
}

trace_subst_variable : List<(ID.TypeVariableId, T.Ty)> -> T.TraceAtom -> Option<List<T.TraceAtom>>
trace_subst_variable tsub atom = match atom {
    T.TraceVariable(tv) => match lookup_tv_sub((tv, tsub)) {
        None => Some(Cons(atom, Nil))
        Some(repl) => trace_atoms(repl)
    }
    _ => Some(Cons(atom, Nil))
}

// --- Canonical dimension exponent maps ---

dimension_atoms : T.Ty -> Option<List<(T.DimensionAtom, Int)>>
dimension_atoms ty = match ty {
    T.TyDimension(terms) => Some(terms)
    T.TyVar(tv) => Some(Cons((T.DimensionVariable(tv), 1), Nil))
    T.TyMeta(id) => Some(Cons((T.DimensionMeta(id), 1), Nil))
    _ => None
}

dimension_atom_equal : (T.DimensionAtom, T.DimensionAtom) -> Bool
dimension_atom_equal (a, b) = match (a, b) {
    (T.DimensionUnit(x), T.DimensionUnit(y)) => ID.nominal_id_equal((x, y))
    (T.DimensionVariable(x), T.DimensionVariable(y)) => ID.type_var_id_equal((x, y))
    (T.DimensionMeta(x), T.DimensionMeta(y)) => I.equal((x, y))
    _ => false
}

ordinal_before : (ID.ModuleId, Int, ID.ModuleId, Int) -> Bool
ordinal_before (ID.ModuleId(ma), a, ID.ModuleId(mb), b) = match compare_int((ma, mb)) {
    Lt => true
    EqOrd => match compare_int((a, b)) {
        Lt => true
        _ => false
    }
    _ => false
}

dimension_atom_before : (T.DimensionAtom, T.DimensionAtom) -> Bool
dimension_atom_before (a, b) = match (a, b) {
    (T.DimensionUnit(ID.NominalId(mx, x, _)), T.DimensionUnit(ID.NominalId(my, y, _))) => ordinal_before((mx, x, my, y))
    (T.DimensionVariable(ID.TypeVariableId(mx, x)), T.DimensionVariable(ID.TypeVariableId(my, y))) => ordinal_before((mx, x, my, y))
    (T.DimensionMeta(x), T.DimensionMeta(y)) => match compare_int((x, y)) {
        Lt => true
        _ => false
    }
    (T.DimensionUnit(_), _) => true
    (T.DimensionVariable(_), T.DimensionMeta(_)) => true
    _ => false
}

pub dimension_canonical : List<(T.DimensionAtom, Int)> -> Bool
dimension_canonical terms = match terms {
    Nil => true
    Cons((_, n), Nil) => match I.equal((n, 0)) {
        true => false
        false => true
    }
    Cons((a, n), Cons((b, m), rest)) => match I.equal((n, 0)) {
        true => false
        false => and_bool((dimension_atom_before((a, b)), dimension_canonical(Cons((b, m), rest))))
    }
}

dimension_insert : (T.DimensionAtom, Int, List<(T.DimensionAtom, Int)>) -> List<(T.DimensionAtom, Int)>
dimension_insert (atom, exponent, terms) = match I.equal((exponent, 0)) {
    true => terms
    false => dimension_insert_nonzero((atom, exponent, terms))
}

dimension_insert_nonzero : (T.DimensionAtom, Int, List<(T.DimensionAtom, Int)>) -> List<(T.DimensionAtom, Int)>
dimension_insert_nonzero (atom, exponent, terms) = match terms {
    Nil => Cons((atom, exponent), Nil)
    Cons((other, count), rest) => match dimension_atom_equal((atom, other)) {
        false => match dimension_atom_before((atom, other)) {
            true => Cons((atom, exponent), terms)
            false => Cons((other, count), dimension_insert_nonzero((atom, exponent, rest)))
        }
        true => {
            let total = I.add((count, exponent))
            match I.equal((total, 0)) {
                true => rest
                false => Cons((atom, total), rest)
            }
        }
    }
}

dimension_merge : (List<(T.DimensionAtom, Int)>, Int, List<(T.DimensionAtom, Int)>) -> List<(T.DimensionAtom, Int)>
dimension_merge (terms, sign, acc) = match terms {
    Nil => acc
    Cons((a, n), rest) => dimension_merge((rest, sign, dimension_insert((a, I.mul((sign, n)), acc))))
}

canonical_dimension : List<(T.DimensionAtom, Int)> -> T.Ty
canonical_dimension terms = match terms {
    Cons((T.DimensionVariable(tv), n), Nil) => match I.equal((n, 1)) {
        true => T.TyVar(tv)
        false => T.TyDimension(terms)
    }
    Cons((T.DimensionMeta(id), n), Nil) => match I.equal((n, 1)) {
        true => T.TyMeta(id)
        false => T.TyDimension(terms)
    }
    _ => T.TyDimension(terms)
}

dimension_equal : (List<(T.DimensionAtom, Int)>, List<(T.DimensionAtom, Int)>) -> Bool
dimension_equal (a, b) = match dimension_merge((b, negate_int(1), a)) {
    Nil => true
    _ => false
}

resolved_dimension_atoms : List<(R.DimensionAtom, Int)> -> List<(T.DimensionAtom, Int)>
resolved_dimension_atoms terms = match terms {
    Nil => Nil
    Cons((R.DimensionUnit(id), n), rest) => Cons((T.DimensionUnit(id), n), resolved_dimension_atoms(rest))
    Cons((R.DimensionVariable(tv), n), rest) => Cons((T.DimensionVariable(tv), n), resolved_dimension_atoms(rest))
}

pub dimension_has_meta : List<(T.DimensionAtom, Int)> -> Bool
dimension_has_meta terms = match terms {
    Nil => false
    Cons((T.DimensionMeta(_), _), _) => true
    Cons(_, rest) => dimension_has_meta(rest)
}

dimension_occurs : (Int, List<(T.DimensionAtom, Int)>) -> Bool
dimension_occurs (id, terms) = match terms {
    Nil => false
    Cons((T.DimensionMeta(other), _), rest) => match I.equal((id, other)) {
        true => true
        false => dimension_occurs((id, rest))
    }
    Cons(_, rest) => dimension_occurs((id, rest))
}

dimension_apply : (List<(T.DimensionAtom, Int)>, T.DimensionAtom -> Option<List<(T.DimensionAtom, Int)>>, List<(T.DimensionAtom, Int)>) -> T.Ty
dimension_apply (terms, replace, acc) = match terms {
    Nil => canonical_dimension(acc)
    Cons((atom, exponent), rest) => match replace(atom) {
        Some(repl) => dimension_apply((rest, replace, dimension_merge((repl, exponent, acc))))
        None => T.TyError
    }
}

dimension_apply_meta : Subst -> T.DimensionAtom -> Option<List<(T.DimensionAtom, Int)>>
dimension_apply_meta sub atom = match atom {
    T.DimensionMeta(id) => dimension_atoms(apply_subst_ty((sub, T.TyMeta(id))))
    _ => Some(Cons((atom, 1), Nil))
}

dimension_subst_variable : List<(ID.TypeVariableId, T.Ty)> -> T.DimensionAtom -> Option<List<(T.DimensionAtom, Int)>>
dimension_subst_variable tsub atom = match atom {
    T.DimensionVariable(tv) => match lookup_tv_sub((tv, tsub)) {
        None => Some(Cons((atom, 1), Nil))
        Some(repl) => dimension_atoms(repl)
    }
    _ => Some(Cons((atom, 1), Nil))
}

// --- Substitution application ---

pub apply_subst_ty : (Subst, T.Ty) -> T.Ty
apply_subst_ty (sub, ty) = match ty {
    T.TyPrim(p) => T.TyPrim(p)
    T.TyNominal(nid, args) => T.TyNominal(nid, apply_subst_ty_list((sub, args)))
    T.TyApp(f, args) => make_ty_app((apply_subst_ty((sub, f)), apply_subst_ty_list((sub, args))))
    T.TyVar(tv) => T.TyVar(tv)
    T.TyMeta(id) => {
        let Subst(ts, _, _, _) = sub
        match lookup_ty_meta((id, ts)) {
            None => T.TyMeta(id)
            Some(bound) => apply_subst_ty((sub, bound))
        }
    }
    T.TyTuple(elems) => T.TyTuple(apply_subst_ty_list((sub, elems)))
    T.TyFun(dom, cod, eff, auth) => T.TyFun(apply_subst_ty((sub, dom)), apply_subst_ty((sub, cod)), apply_subst_row((sub, eff)), apply_subst_authority((sub, auth)))
    T.TyQualified(inner, usage, sup) => T.mk_qualified((apply_subst_ty((sub, inner)), usage, apply_subst_support((sub, sup))))
    T.TyEvidence(mid, args, tvs, body) => T.TyEvidence(mid, apply_subst_ty_list((sub, args)), tvs, apply_subst_ty((sub, body)))
    T.TyTrace(t) => trace_apply((t, trace_apply_meta sub, Nil))
    T.TyDimension(t) => dimension_apply((t, dimension_apply_meta sub, Nil))
    T.TyError => T.TyError
}

apply_subst_scope_atom : (Subst, Q.ScopeAtom) -> Q.ScopeAtom
apply_subst_scope_atom (sub, atom) = match atom {
    Q.ScopeMeta(m) => {
        let Subst(ts, _, _, _) = sub
        match lookup_ty_meta((m, ts)) {
            None => Q.ScopeMeta(m)
            Some(bound) => scope_atom_from_bound((m, apply_subst_ty((sub, bound))))
        }
    }
    _ => atom
}

scope_atom_from_bound : (Int, T.Ty) -> Q.ScopeAtom
scope_atom_from_bound (m, bound) = match bound {
    T.TyNominal(nid, args) => match args {
        Nil => Q.ScopeNominal(nid)
        _ => Q.ScopeMeta(m)
    }
    T.TyVar(tv) => Q.ScopeVar(tv)
    T.TyMeta(m2) => Q.ScopeMeta(m2)
    _ => Q.ScopeMeta(m)
}

apply_subst_support : (Subst, List<Q.SupportAtom>) -> List<Q.SupportAtom>
apply_subst_support (sub, xs) = match xs {
    Nil => Nil
    Cons(a, rest) => Q.support_union((apply_subst_support_atom((sub, a)), apply_subst_support((sub, rest))))
}

apply_subst_support_atom : (Subst, Q.SupportAtom) -> List<Q.SupportAtom>
apply_subst_support_atom (sub, a) = match a {
    Q.SupScope(s) => Cons(Q.SupScope(apply_subst_scope_atom((sub, s))), Nil)
    Q.SupTypeMeta(m) => {
        let Subst(ts, _, templates, _) = sub
        match lookup_ty_meta((m, ts)) {
            None => Cons(a, Nil)
            Some(ty) => support_from_type((templates, apply_subst_ty((sub, ty))))
        }
    }
    _ => Cons(a, Nil)
}

zip_support_actuals : (List<ID.TypeVarRecord>, List<T.Ty>) -> List<(ID.TypeVariableId, T.Ty)>
zip_support_actuals (params, actuals) = match params {
    Nil => Nil
    Cons(ID.TypeVarRecord(tv, _, _, _), rest) => match actuals {
        Nil => Nil
        Cons(ty, remaining) => Cons((tv, ty), zip_support_actuals((rest, remaining)))
    }
}

lookup_support_template : (ID.NominalId, List<SupportTemplate>) -> Option<SupportTemplate>
lookup_support_template (id, templates) = match templates {
    Nil => None
    Cons(template, rest) => {
        let SupportTemplate(other, _, _, _, _) = template
        match ID.nominal_id_equal((id, other)) {
            true => Some(template)
            false => lookup_support_template((id, rest))
        }
    }
}

support_from_type : (List<SupportTemplate>, T.Ty) -> List<Q.SupportAtom>
support_from_type (templates, ty) = match ty {
    T.TyVar(tv) => Cons(Q.SupTypeParam(tv), Nil)
    T.TyMeta(meta) => Cons(Q.SupTypeMeta(meta), Nil)
    T.TyQualified(inner, _, support) => Q.support_union((support, support_from_type((templates, inner))))
    T.TyTuple(fields) => support_from_types((templates, fields))
    T.TyNominal(id, args) => match lookup_support_template((id, templates)) {
        None => Nil
        Some(SupportTemplate(_, params, support, _, _)) => instantiate_support((templates, zip_support_actuals((params, args)), support))
    }
    _ => Nil
}

support_from_types : (List<SupportTemplate>, List<T.Ty>) -> List<Q.SupportAtom>
support_from_types (templates, types) = match types {
    Nil => Nil
    Cons(ty, rest) => Q.support_union((support_from_type((templates, ty)), support_from_types((templates, rest))))
}

instantiate_support : (List<SupportTemplate>, List<(ID.TypeVariableId, T.Ty)>, List<Q.SupportAtom>) -> List<Q.SupportAtom>
instantiate_support (templates, actuals, support) = match support {
    Nil => Nil
    Cons(atom, rest) => Q.support_union((instantiate_support_atom((templates, actuals, atom)), instantiate_support((templates, actuals, rest))))
}

instantiate_support_atom : (List<SupportTemplate>, List<(ID.TypeVariableId, T.Ty)>, Q.SupportAtom) -> List<Q.SupportAtom>
instantiate_support_atom (templates, actuals, atom) = match atom {
    Q.SupTypeParam(tv) => match lookup_tv_sub((tv, actuals)) {
        None => Cons(atom, Nil)
        Some(actual) => support_from_type((templates, actual))
    }
    Q.SupScope(scope) => Cons(Q.SupScope(subst_tv_scope_atom((actuals, scope))), Nil)
    _ => Cons(atom, Nil)
}

seed_support_templates : List<NominalSupport> -> List<SupportTemplate>
seed_support_templates declarations = match declarations {
    Nil => Nil
    Cons(NominalSupport(id, params, _, usage, category), rest) => Cons(SupportTemplate(id, params, Nil, usage, category), seed_support_templates(rest))
}

support_template_step : (List<NominalSupport>, List<SupportTemplate>) -> List<SupportTemplate>
support_template_step (declarations, old) = match declarations {
    Nil => Nil
    Cons(NominalSupport(id, params, fields, usage, category), rest) => Cons(SupportTemplate(id, params, support_from_types((old, fields)), usage, category), support_template_step((rest, old)))
}

same_support_templates : (List<SupportTemplate>, List<SupportTemplate>) -> Bool
same_support_templates (a, b) = match a {
    Nil => true
    Cons(ta, ar) => match b {
        Nil => false
        Cons(tb, br) => {
            let SupportTemplate(_, _, sa, _, _) = ta
            let SupportTemplate(_, _, sb, _, _) = tb
            match Q.support_set_equal((sa, sb)) {
                true => same_support_templates((ar, br))
                false => false
            }
        }
    }
}

close_support_templates : (List<NominalSupport>, List<SupportTemplate>) -> List<SupportTemplate>
close_support_templates (declarations, old) = {
    let next = support_template_step((declarations, old))
    match same_support_templates((old, next)) {
        true => next
        false => close_support_templates((declarations, next))
    }
}

pub with_nominal_support : (Subst, List<NominalSupport>) -> Subst
with_nominal_support (sub, declarations) = {
    let Subst(ts, rs, _, info) = sub
    Subst(ts, rs, close_support_templates((declarations, seed_support_templates(declarations))), info)
}

/// A lexical newtype's representation is resolved before its own name enters scope.
pub include_nominal_support : (Subst, NominalSupport) -> Subst
include_nominal_support (sub, nominal) = {
    let NominalSupport(id, params, fields, usage, category) = nominal
    let Subst(ts, rs, templates, info) = sub
    let template = SupportTemplate(id, params, support_from_types((templates, fields)), usage, category)
    Subst(ts, rs, Cons(template, templates), info)
}

pub nominal_registered : (Subst, ID.NominalId) -> Bool
nominal_registered (sub, id) = {
    let Subst(_, _, templates, _) = sub
    match lookup_support_template((id, templates)) {
        None => false
        Some(_) => true
    }
}

pub nominal_category : (Subst, ID.NominalId) -> Option<ID.NominalCategory>
nominal_category (sub, id) = {
    let Subst(_, _, templates, _) = sub
    match lookup_support_template((id, templates)) {
        None => None
        Some(SupportTemplate(_, _, _, _, category)) => Some(category)
    }
}

pub nominal_parameters : (Subst, ID.NominalId) -> List<ID.TypeVarRecord>
nominal_parameters (sub, id) = {
    let Subst(_, _, templates, _) = sub
    match lookup_support_template((id, templates)) {
        None => Nil
        Some(template) => {
            let SupportTemplate(_, params, _, _, _) = template
            params
        }
    }
}

pub retained_support : (Subst, T.Ty) -> List<Q.SupportAtom>
retained_support (sub, ty) = {
    let Subst(_, _, templates, _) = sub
    support_from_type((templates, apply_subst_ty((sub, ty))))
}

usage_from_type : (List<SupportTemplate>, T.Ty) -> Q.ValueUsage
usage_from_type (templates, ty) = match ty {
    T.TyNominal(id, _) => match lookup_support_template((id, templates)) {
        None => Q.UUnrestricted
        Some(SupportTemplate(_, _, _, usage, _)) => usage
    }
    T.TyQualified(inner, usage, _) => Q.usage_intersect((usage, usage_from_type((templates, inner))))
    T.TyTuple(fields) => usage_from_types((templates, fields))
    _ => Q.UUnrestricted
}

usage_from_types : (List<SupportTemplate>, List<T.Ty>) -> Q.ValueUsage
usage_from_types (templates, fields) = match fields {
    Nil => Q.UUnrestricted
    Cons(ty, rest) => Q.usage_intersect((usage_from_type((templates, ty)), usage_from_types((templates, rest))))
}

// Restricted values cannot instantiate unrestricted value-type formals.
// A partially applied nominal constructor has no value permission yet.
argument_usage : (Subst, T.Ty) -> Q.ValueUsage
argument_usage (sub, ty) = match ty {
    T.TyNominal(id, args) => match all_parameters_applied((nominal_parameters((sub, id)), args)) {
        true => effective_usage((sub, ty))
        false => Q.UUnrestricted
    }
    _ => effective_usage((sub, ty))
}

all_parameters_applied : (List<ID.TypeVarRecord>, List<T.Ty>) -> Bool
all_parameters_applied (params, actuals) = match params {
    Nil => true
    Cons(_, rest) => match actuals {
        Nil => false
        Cons(_, tail) => all_parameters_applied((rest, tail))
    }
}

pub valid_interface_actuals : (Subst, List<T.Ty>) -> Bool
valid_interface_actuals (sub, tys) = match tys {
    Nil => true
    Cons(ty, rest) => match Q.usage_allows_copy(argument_usage((sub, ty))) {
        true => valid_interface_actuals((sub, rest))
        false => false
    }
}

// --- Index-free positions and transitive instantiation obligations ---

index_context : Subst -> CoreIndexContext
index_context sub = {
    let Subst(_, _, _, info) = sub
    let SubstInfo(_, _, _, _, _, context) = info
    context
}

with_index_context : (Subst, CoreIndexContext) -> Subst
with_index_context (sub, context) = {
    let Subst(ts, rs, templates, info) = sub
    let SubstInfo(usage, active, origin, equations, restrictions, _) = info
    Subst(ts, rs, templates, SubstInfo(usage, active, origin, equations, restrictions, context))
}

pub local_index_schemes : Subst -> List<(ID.BinderId, T.Scheme)>
local_index_schemes sub = {
    let CoreIndexContext(schemes, _, _) = index_context(sub)
    schemes
}

pub published_local_index_schemes : Subst -> List<(ID.BinderId, T.Scheme)>
published_local_index_schemes sub = zonk_local_schemes((sub, local_index_schemes(sub)))

zonk_local_schemes : (Subst, List<(ID.BinderId, T.Scheme)>) -> List<(ID.BinderId, T.Scheme)>
zonk_local_schemes (sub, schemes) = match schemes {
    Nil => Nil
    Cons((binder, T.Scheme(params, constraints, body)), rest) => {
        Cons((binder, T.Scheme(params, constraints, apply_subst_ty((sub, body)))), zonk_local_schemes((sub, rest)))
    }
}

pub record_local_index_scheme : (Subst, ID.BinderId, T.Scheme) -> Subst
record_local_index_scheme (sub, binder, scheme) = {
    let CoreIndexContext(schemes, vars, work) = index_context(sub)
    with_index_context((sub, CoreIndexContext(Cons((binder, scheme), schemes), vars, work)))
}

pub with_local_index_schemes : (Subst, List<(ID.BinderId, T.Scheme)>) -> Subst
with_local_index_schemes (sub, schemes) = {
    let CoreIndexContext(_, vars, work) = index_context(sub)
    with_index_context((sub, CoreIndexContext(schemes, vars, work)))
}

pub extend_rigid_kinds : (Subst, List<ID.TypeVarRecord>) -> Subst
extend_rigid_kinds (sub, params) = {
    let CoreIndexContext(schemes, vars, work) = index_context(sub)
    with_index_context((sub, CoreIndexContext(schemes, append((params, vars)), work)))
}

pub rigid_kind : (Subst, ID.TypeVariableId) -> Option<ID.ResolvedKind>
rigid_kind (sub, tv) = {
    let CoreIndexContext(_, vars, _) = index_context(sub)
    lookup_rigid_kind((vars, tv))
}

lookup_rigid_kind : (List<ID.TypeVarRecord>, ID.TypeVariableId) -> Option<ID.ResolvedKind>
lookup_rigid_kind (vars, tv) = match vars {
    Nil => None
    Cons(ID.TypeVarRecord(other, _, kind, _), rest) => match ID.type_var_id_equal((tv, other)) {
        true => Some(kind)
        false => lookup_rigid_kind((rest, tv))
    }
}

restrictions_of : Subst -> IndexRestrictions
restrictions_of sub = {
    let Subst(_, _, _, info) = sub
    let SubstInfo(_, _, _, _, restrictions, _) = info
    restrictions
}

with_restrictions : (Subst, IndexRestrictions) -> Subst
with_restrictions (sub, restrictions) = {
    let Subst(ts, rs, templates, info) = sub
    let SubstInfo(usage, active, origin, equations, _, context) = info
    Subst(ts, rs, templates, SubstInfo(usage, active, origin, equations, restrictions, context))
}

contains_variable : (ID.TypeVariableId, List<ID.TypeVariableId>) -> Bool
contains_variable (tv, vars) = match vars {
    Nil => false
    Cons(other, rest) => match ID.type_var_id_equal((tv, other)) {
        true => true
        false => contains_variable((tv, rest))
    }
}

union_variables : (List<ID.TypeVariableId>, List<ID.TypeVariableId>) -> List<ID.TypeVariableId>
union_variables (a, b) = match a {
    Nil => b
    Cons(tv, rest) => match contains_variable((tv, b)) {
        true => union_variables((rest, b))
        false => union_variables((rest, Cons(tv, b)))
    }
}

pub add_index_restrictions : (Subst, List<ID.TypeVariableId>) -> Subst
add_index_restrictions (sub, added) = {
    let IndexRestrictions(vars, debts, links) = restrictions_of(sub)
    with_restrictions((sub, IndexRestrictions(union_variables((added, vars)), debts, links)))
}

pub require_index_free : (Subst, List<T.Ty>, ByteSpan) -> Subst
require_index_free (sub, tys, sp) = match tys {
    Nil => sub
    Cons(ty, rest) => {
        let IndexRestrictions(vars, debts, links) = restrictions_of(sub)
        let next = with_restrictions((sub, IndexRestrictions(vars, Cons(IndexDebt(ty, sp), debts), links)))
        require_index_free((next, rest, sp))
    }
}

pub require_constraint_indices : (Subst, List<T.ConstraintTy>) -> Subst
require_constraint_indices (sub, cs) = match cs {
    Nil => sub
    Cons(T.ConstraintTy(_, args, sp), rest) => require_constraint_indices((require_index_free((sub, args, sp)), rest))
}

record_index_link : (Subst, ID.TypeVariableId, T.Ty, ByteSpan) -> Subst
record_index_link (sub, tv, actual, sp) = {
    let IndexRestrictions(vars, debts, links) = restrictions_of(sub)
    with_restrictions((sub, IndexRestrictions(vars, debts, Cons(IndexLink(tv, actual, sp), links))))
}

pub require_formal_indices : (Subst, List<ID.TypeVarRecord>, Int, ByteSpan) -> Subst
require_formal_indices (sub, params, next, sp) = match params {
    Nil => sub
    Cons(ID.TypeVarRecord(tv, _, kind, _), rest) => {
        let updated = match kind {
            ID.RKindEffectRow => sub
            _ => record_index_link((sub, tv, T.TyMeta(next), sp))
        }
        require_formal_indices((updated, rest, I.add((next, 1)), sp))
    }
}

pub require_method_indices : (Subst, List<ID.TypeVarRecord>) -> Subst
require_method_indices (sub, params) = match params {
    Nil => sub
    Cons(ID.TypeVarRecord(tv, _, _, _), rest) => require_method_indices((add_index_restrictions((sub, Cons(tv, Nil))), rest))
}

record_nominal_index_links : (Subst, List<ID.TypeVarRecord>, List<T.Ty>, ByteSpan) -> Subst
record_nominal_index_links (sub, params, actuals, sp) = match (params, actuals) {
    (Cons(ID.TypeVarRecord(tv, _, _, _), rest), Cons(ty, more)) => record_nominal_index_links((record_index_link((sub, tv, ty, sp)), rest, more, sp))
    _ => sub
}

index_type_children : T.Ty -> List<T.Ty>
index_type_children ty = match ty {
    T.TyNominal(_, args) => args
    T.TyApp(head, args) => Cons(head, args)
    T.TyTuple(items) => items
    T.TyQualified(inner, _, _) => Cons(inner, Nil)
    T.TyEvidence(_, args, _, body) => Cons(body, args)
    T.TyFun(dom, cod, T.EffectRowTy(instances, _), _) => Cons(dom, Cons(cod, effect_index_types(instances)))
    _ => Nil
}

effect_index_types : List<T.EffectInstanceTy> -> List<T.Ty>
effect_index_types instances = match instances {
    Nil => Nil
    Cons(T.EffectInstanceTy(_, args), rest) => append((args, effect_index_types(rest)))
}

pub record_type_indices : (Subst, T.Ty, ByteSpan) -> Subst
record_type_indices (sub, ty, sp) = {
    let checked = match ty {
        T.TyNominal(id, args) => record_nominal_index_links((sub, nominal_parameters((sub, id)), args, sp))
        T.TyEvidence(_, args, _, _) => require_index_free((sub, args, sp))
        T.TyFun(_, _, T.EffectRowTy(instances, _), _) => require_index_free((sub, effect_index_types(instances), sp))
        _ => sub
    }
    record_type_indices_list((checked, index_type_children(ty), sp))
}

record_type_indices_list : (Subst, List<T.Ty>, ByteSpan) -> Subst
record_type_indices_list (sub, tys, sp) = match tys {
    Nil => sub
    Cons(ty, rest) => record_type_indices_list((record_type_indices((sub, ty, sp)), rest, sp))
}

kind_index_free : ID.ResolvedKind -> Bool
kind_index_free kind = match kind {
    ID.RKindIndex => false
    ID.RKindDimension => false
    ID.RKindEvent => false
    ID.RKindArrow(a, b) => and_bool((kind_index_free(a), kind_index_free(b)))
    _ => true
}

index_free_params : List<ID.TypeVarRecord> -> Bool
index_free_params params = match params {
    Nil => true
    Cons(ID.TypeVarRecord(_, _, kind, _), rest) => and_bool((kind_index_free(kind), index_free_params(rest)))
}

pub index_free_type : (Subst, T.Ty) -> Bool
index_free_type (sub, ty) = match ty {
    T.TyTrace(_) => false
    T.TyDimension(_) => false
    T.TyVar(tv) => match rigid_kind((sub, tv)) {
        Some(kind) => kind_index_free(kind)
        None => true
    }
    T.TyNominal(id, args) => and_bool((index_free_params(nominal_parameters((sub, id))), index_free_types((sub, args))))
    _ => index_free_types((sub, index_type_children(ty)))
}

pub index_free_types : (Subst, List<T.Ty>) -> Bool
index_free_types (sub, tys) = match tys {
    Nil => true
    Cons(ty, rest) => and_bool((index_free_type((sub, ty)), index_free_types((sub, rest))))
}

pub index_parameter_occurs : (ID.TypeVariableId, T.Ty) -> Bool
index_parameter_occurs (tv, ty) = match ty {
    T.TyVar(other) => ID.type_var_id_equal((tv, other))
    T.TyTrace(atoms) => trace_parameter_occurs((tv, atoms))
    T.TyDimension(terms) => dimension_parameter_occurs((tv, terms))
    _ => index_parameter_children((tv, index_type_children(ty)))
}

index_parameter_children : (ID.TypeVariableId, List<T.Ty>) -> Bool
index_parameter_children (tv, children) = match children {
    Nil => false
    Cons(ty, rest) => or_bool((index_parameter_occurs((tv, ty)), index_parameter_children((tv, rest))))
}

trace_parameter_occurs : (ID.TypeVariableId, List<T.TraceAtom>) -> Bool
trace_parameter_occurs (tv, atoms) = match atoms {
    Nil => false
    Cons(T.TraceVariable(other), rest) => or_bool((ID.type_var_id_equal((tv, other)), trace_parameter_occurs((tv, rest))))
    Cons(_, rest) => trace_parameter_occurs((tv, rest))
}

dimension_parameter_occurs : (ID.TypeVariableId, List<(T.DimensionAtom, Int)>) -> Bool
dimension_parameter_occurs (tv, terms) = match terms {
    Nil => false
    Cons((T.DimensionVariable(other), _), rest) => or_bool((ID.type_var_id_equal((tv, other)), dimension_parameter_occurs((tv, rest))))
    Cons(_, rest) => dimension_parameter_occurs((tv, rest))
}

index_variables : T.Ty -> List<ID.TypeVariableId>
index_variables ty = match ty {
    T.TyVar(tv) => Cons(tv, Nil)
    _ => index_variables_list(index_type_children(ty))
}

index_variables_list : List<T.Ty> -> List<ID.TypeVariableId>
index_variables_list tys = match tys {
    Nil => Nil
    Cons(ty, rest) => append((index_variables(ty), index_variables_list(rest)))
}

active_index_links : (List<ID.TypeVariableId>, List<IndexLink>, List<IndexDebt>) -> List<IndexDebt>
active_index_links (vars, links, debts) = match links {
    Nil => debts
    Cons(IndexLink(tv, ty, sp), rest) => match contains_variable((tv, vars)) {
        true => active_index_links((vars, rest, Cons(IndexDebt(ty, sp), debts)))
        false => active_index_links((vars, rest, debts))
    }
}

restrict_debt_variables : (Subst, List<IndexDebt>, List<ID.TypeVariableId>) -> List<ID.TypeVariableId>
restrict_debt_variables (sub, debts, vars) = match debts {
    Nil => vars
    Cons(IndexDebt(ty, _), rest) => restrict_debt_variables((sub, rest, union_variables((index_variables(apply_subst_ty((sub, ty))), vars))))
}

close_restriction_variables : (Subst, List<ID.TypeVariableId>, List<IndexDebt>, List<IndexLink>) -> List<ID.TypeVariableId>
close_restriction_variables (sub, vars, debts, links) = {
    let next = restrict_debt_variables((sub, active_index_links((vars, links, debts)), vars))
    match I.equal((length(next), length(vars))) {
        true => vars
        false => close_restriction_variables((sub, next, debts, links))
    }
}

index_debt_diagnostics : (Subst, List<IndexDebt>) -> List<T.TypeDiagnostic>
index_debt_diagnostics (sub, debts) = match debts {
    Nil => Nil
    Cons(IndexDebt(ty, sp), rest) => match index_free_type((sub, apply_subst_ty((sub, ty)))) {
        true => index_debt_diagnostics((sub, rest))
        false => Cons(T.diag_simple(("type.indexed-key", sp, "Index-free scheme position received an indexed type")), index_debt_diagnostics((sub, rest)))
    }
}

pub close_index_restrictions : Subst -> (List<ID.TypeVariableId>, List<T.TypeDiagnostic>)
close_index_restrictions sub = {
    let IndexRestrictions(vars, debts, links) = restrictions_of(sub)
    let closed = close_restriction_variables((sub, vars, debts, links))
    (closed, index_debt_diagnostics((sub, active_index_links((closed, links, debts)))))
}

pub index_instance_valid : Subst -> Bool
index_instance_valid sub = {
    let IndexRestrictions(vars, _, _) = restrictions_of(sub)
    let (closed, diags) = close_index_restrictions(sub)
    match diags {
        Nil => index_restrictions_complete((sub, vars, closed))
        _ => false
    }
}

index_restrictions_complete : (Subst, List<ID.TypeVariableId>, List<ID.TypeVariableId>) -> Bool
index_restrictions_complete (sub, recorded, actual) = match actual {
    Nil => true
    Cons(tv, rest) => match contains_variable((tv, recorded)) {
        true => index_restrictions_complete((sub, recorded, rest))
        false => match rigid_kind((sub, tv)) {
            Some(ID.RKindScope) => index_restrictions_complete((sub, recorded, rest))
            Some(ID.RKindEffectRow) => index_restrictions_complete((sub, recorded, rest))
            _ => false
        }
    }
}

pub core_index_key_valid : (Subst, List<T.Ty>) -> Bool
core_index_key_valid (sub, args) = index_instance_valid(require_index_free((sub, args, ByteSpan(0, 0))))

pub core_index_argument_valid : (Subst, ID.TypeVariableId, T.Ty) -> Bool
core_index_argument_valid (sub, tv, ty) = {
    let IndexRestrictions(vars, _, _) = restrictions_of(sub)
    match contains_variable((tv, vars)) {
        true => core_index_key_valid((sub, Cons(ty, Nil)))
        false => true
    }
}

pub enable_qualification : (Subst, Bool) -> Subst
enable_qualification (sub, enabled) = {
    let Subst(ts, rs, templates, info) = sub
    let SubstInfo(unrestricted, active, origin, equations, restrictions, context) = info
    let next = match enabled {
        true => true
        false => active
    }
    Subst(ts, rs, templates, SubstInfo(unrestricted, next, origin, equations, restrictions, context))
}

pub qualification_active : Subst -> Bool
qualification_active sub = {
    let Subst(_, _, _, info) = sub
    let SubstInfo(_, active, _, _, _, _) = info
    active
}

pub effective_usage : (Subst, T.Ty) -> Q.ValueUsage
effective_usage (sub, ty) = {
    let Subst(_, _, templates, _) = sub
    usage_from_type((templates, apply_subst_ty((sub, ty))))
}

unrestricted_formal_metas : (List<ID.TypeVarRecord>, Int, ByteSpan, List<(Int, ByteSpan)>) -> List<(Int, ByteSpan)>
unrestricted_formal_metas (params, next, span, acc) = match params {
    Nil => acc
    Cons(ID.TypeVarRecord(_, _, kind, _), rest) => {
        let recorded = match kind {
            ID.RKindType => Cons((next, span), acc)
            _ => acc
        }
        unrestricted_formal_metas((rest, I.add((next, 1)), span, recorded))
    }
}

pub require_unrestricted_formals : (Subst, List<ID.TypeVarRecord>, Int, ByteSpan) -> Subst
require_unrestricted_formals (sub, params, next, span) = {
    let Subst(ts, rs, templates, info) = sub
    let SubstInfo(unrestricted, active, origin, equations, restrictions, context) = info
    Subst(ts, rs, templates, SubstInfo(unrestricted_formal_metas((params, next, span, unrestricted)), active, origin, equations, restrictions, context))
}

restricted_actuals : (Subst, List<(Int, ByteSpan)>) -> List<ByteSpan>
restricted_actuals (sub, debts) = match debts {
    Nil => Nil
    Cons((meta, span), rest) => match Q.usage_allows_copy(effective_usage((sub, T.TyMeta(meta)))) {
        true => restricted_actuals((sub, rest))
        false => Cons(span, restricted_actuals((sub, rest)))
    }
}

pub restricted_instantiation_spans : Subst -> List<ByteSpan>
restricted_instantiation_spans sub = {
    let Subst(_, _, _, info) = sub
    let SubstInfo(unrestricted, _, _, _, _, _) = info
    restricted_actuals((sub, unrestricted))
}

apply_subst_steps : (Subst, List<Q.AuthorityStep>) -> List<Q.AuthorityStep>
apply_subst_steps (sub, xs) = match xs {
    Nil => Nil
    Cons(step, rest) => {
        let Q.AuthorityStep(s, p1, p2) = step
        Cons(Q.AuthorityStep(apply_subst_scope_atom((sub, s)), p1, p2), apply_subst_steps((sub, rest)))
    }
}

apply_subst_apart : (Subst, List<(Q.ScopeAtom, Q.ScopeAtom)>) -> List<(Q.ScopeAtom, Q.ScopeAtom)>
apply_subst_apart (sub, xs) = match xs {
    Nil => Nil
    Cons(p, rest) => {
        let (a, b) = p
        Cons((apply_subst_scope_atom((sub, a)), apply_subst_scope_atom((sub, b))), apply_subst_apart((sub, rest)))
    }
}

apply_subst_authority : (Subst, Q.AuthorityContract) -> Q.AuthorityContract
apply_subst_authority (sub, auth) = {
    let Q.AuthorityContract(steps, apart) = auth
    Q.AuthorityContract(apply_subst_steps((sub, steps)), apply_subst_apart((sub, apart)))
}

pub apply_subst_ty_list : (Subst, List<T.Ty>) -> List<T.Ty>
apply_subst_ty_list (sub, xs) = match xs {
    Nil => Nil
    Cons(x, rest) => Cons(apply_subst_ty((sub, x)), apply_subst_ty_list((sub, rest)))
}

apply_subst_eff_inst : (Subst, T.EffectInstanceTy) -> T.EffectInstanceTy
apply_subst_eff_inst (sub, inst) = {
    let T.EffectInstanceTy(eid, args) = inst
    T.EffectInstanceTy(eid, apply_subst_ty_list((sub, args)))
}

apply_subst_eff_list : (Subst, List<T.EffectInstanceTy>) -> List<T.EffectInstanceTy>
apply_subst_eff_list (sub, xs) = match xs {
    Nil => Nil
    Cons(x, rest) => Cons(apply_subst_eff_inst((sub, x)), apply_subst_eff_list((sub, rest)))
}

pub apply_subst_row : (Subst, T.EffectRowTy) -> T.EffectRowTy
apply_subst_row (sub, row) = {
    let T.EffectRowTy(insts, tail) = row
    let insts2 = apply_subst_eff_list((sub, insts))
    match tail {
        None => T.EffectRowTy(insts2, None)
        Some(t) => apply_subst_tail((sub, insts2, t))
    }
}

apply_subst_tail : (Subst, List<T.EffectInstanceTy>, T.EffectTailTy) -> T.EffectRowTy
apply_subst_tail (sub, insts2, t) = match t {
    T.TailRigid(tv) => T.EffectRowTy(insts2, Some(T.TailRigid(tv)))
    T.TailMeta(id) => {
        let Subst(_, rs, _, _) = sub
        match lookup_row_meta((id, rs)) {
            None => T.EffectRowTy(insts2, Some(T.TailMeta(id)))
            Some(bound_row) => {
                let T.EffectRowTy(binsts, btail) = apply_subst_row((sub, bound_row))
                T.EffectRowTy(append((insts2, binsts)), btail)
            }
        }
    }
}

pub apply_subst_constraint : (Subst, T.ConstraintTy) -> T.ConstraintTy
apply_subst_constraint (sub, c) = {
    let T.ConstraintTy(iid, args, sp) = c
    T.ConstraintTy(iid, apply_subst_ty_list((sub, args)), sp)
}

// --- Occurs check ---

pub occurs_in_ty : (Int, T.Ty) -> Bool
occurs_in_ty (id, ty) = match ty {
    T.TyPrim(_) => false
    T.TyNominal(_, args) => occurs_in_ty_list((id, args))
    T.TyApp(f, args) => match occurs_in_ty((id, f)) {
        true => true
        false => occurs_in_ty_list((id, args))
    }
    T.TyVar(_) => false
    T.TyMeta(other) => I.equal((id, other))
    T.TyTuple(elems) => occurs_in_ty_list((id, elems))
    T.TyFun(dom, cod, eff, _) => match occurs_in_ty((id, dom)) {
        true => true
        false => match occurs_in_ty((id, cod)) {
            true => true
            false => occurs_in_row((id, eff))
        }
    }
    T.TyQualified(inner, _, support) => match occurs_in_ty((id, inner)) {
        true => true
        false => occurs_in_support((id, support))
    }
    T.TyEvidence(_, args, _, body) => match occurs_in_ty_list((id, args)) {
        true => true
        false => occurs_in_ty((id, body))
    }
    T.TyTrace(atoms) => trace_occurs((id, atoms))
    T.TyDimension(terms) => dimension_occurs((id, terms))
    T.TyError => false
}

occurs_in_support : (Int, List<Q.SupportAtom>) -> Bool
occurs_in_support (id, support) = match support {
    Nil => false
    Cons(a, rest) => match support_meta_matches((id, a)) {
        true => true
        false => occurs_in_support((id, rest))
    }
}

support_meta_matches : (Int, Q.SupportAtom) -> Bool
support_meta_matches (id, a) = match a {
    Q.SupTypeMeta(meta) => I.equal((id, meta))
    Q.SupScope(Q.ScopeMeta(meta)) => I.equal((id, meta))
    _ => false
}

occurs_in_ty_list : (Int, List<T.Ty>) -> Bool
occurs_in_ty_list (id, xs) = match xs {
    Nil => false
    Cons(x, rest) => match occurs_in_ty((id, x)) {
        true => true
        false => occurs_in_ty_list((id, rest))
    }
}

occurs_in_row : (Int, T.EffectRowTy) -> Bool
occurs_in_row (id, row) = {
    let T.EffectRowTy(insts, _) = row
    occurs_in_eff_list((id, insts))
}

occurs_in_eff_list : (Int, List<T.EffectInstanceTy>) -> Bool
occurs_in_eff_list (id, xs) = match xs {
    Nil => false
    Cons(inst, rest) => {
        let T.EffectInstanceTy(_, args) = inst
        match occurs_in_ty_list((id, args)) {
            true => true
            false => occurs_in_eff_list((id, rest))
        }
    }
}

// --- Structural semantic type equality (AD-0006) ---

support_bound_equal : (T.SupportBoundTy, T.SupportBoundTy) -> Bool
support_bound_equal (a, b) = match a {
    T.SupportScopeTy(na) => match b {
        T.SupportScopeTy(nb) => ID.nominal_id_equal((na, nb))
        T.SupportProjTy(_) => false
    }
    T.SupportProjTy(va) => match b {
        T.SupportProjTy(vb) => ID.type_var_id_equal((va, vb))
        T.SupportScopeTy(_) => false
    }
}

support_list_equal : (List<T.SupportBoundTy>, List<T.SupportBoundTy>) -> Bool
support_list_equal (xs, ys) = match xs {
    Nil => match ys {
        Nil => true
        Cons(_, _) => false
    }
    Cons(x, xr) => match ys {
        Nil => false
        Cons(y, yr) => match support_bound_equal((x, y)) {
            true => support_list_equal((xr, yr))
            false => false
        }
    }
}

tail_ty_equal : (T.EffectTailTy, T.EffectTailTy) -> Bool
tail_ty_equal (a, b) = match a {
    T.TailRigid(va) => match b {
        T.TailRigid(vb) => ID.type_var_id_equal((va, vb))
        T.TailMeta(_) => false
    }
    T.TailMeta(ma) => match b {
        T.TailMeta(mb) => I.equal((ma, mb))
        T.TailRigid(_) => false
    }
}

tail_equal : (Option<T.EffectTailTy>, Option<T.EffectTailTy>) -> Bool
tail_equal (a, b) = match a {
    None => match b {
        None => true
        Some(_) => false
    }
    Some(ta) => match b {
        None => false
        Some(tb) => tail_ty_equal((ta, tb))
    }
}

pub eff_inst_equal : (T.EffectInstanceTy, T.EffectInstanceTy) -> Bool
eff_inst_equal (a, b) = {
    let T.EffectInstanceTy(ea, aa) = a
    let T.EffectInstanceTy(eb, ab) = b
    match ID.effect_id_equal((ea, eb)) {
        true => ty_list_equal((aa, ab))
        false => false
    }
}

pub eff_inst_in : (T.EffectInstanceTy, List<T.EffectInstanceTy>) -> Bool
eff_inst_in (inst, xs) = match xs {
    Nil => false
    Cons(x, rest) => match eff_inst_equal((inst, x)) {
        true => true
        false => eff_inst_in((inst, rest))
    }
}

eff_subset : (List<T.EffectInstanceTy>, List<T.EffectInstanceTy>) -> Bool
eff_subset (xs, ys) = match xs {
    Nil => true
    Cons(x, rest) => match eff_inst_in((x, ys)) {
        true => eff_subset((rest, ys))
        false => false
    }
}

pub row_equal : (T.EffectRowTy, T.EffectRowTy) -> Bool
row_equal (a, b) = {
    let T.EffectRowTy(ia, ta) = a
    let T.EffectRowTy(ib, tb) = b
    match tail_equal((ta, tb)) {
        false => false
        true => match eff_subset((ia, ib)) {
            true => eff_subset((ib, ia))
            false => false
        }
    }
}

pub ty_list_equal : (List<T.Ty>, List<T.Ty>) -> Bool
ty_list_equal (xs, ys) = match xs {
    Nil => match ys {
        Nil => true
        Cons(_, _) => false
    }
    Cons(x, xr) => match ys {
        Nil => false
        Cons(y, yr) => match ty_equal((x, y)) {
            true => ty_list_equal((xr, yr))
            false => false
        }
    }
}

and_bool : (Bool, Bool) -> Bool
and_bool (true, true) = true
and_bool _ = false

or_bool : (Bool, Bool) -> Bool
or_bool (false, false) = false
or_bool _ = true

pub ty_equal : (T.Ty, T.Ty) -> Bool
ty_equal (a, b) = match a {
    T.TyPrim(pa) => ty_eq_prim((pa, b))
    T.TyNominal(na, aa) => ty_eq_nominal((na, aa, b))
    T.TyApp(fa, aa) => ty_eq_app((fa, aa, b))
    T.TyVar(va) => ty_eq_var((va, b))
    T.TyMeta(ma) => ty_eq_meta((ma, b))
    T.TyTuple(ea) => ty_eq_tuple((ea, b))
    T.TyFun(da, ca, ra, aa) => ty_eq_fun((da, ca, ra, aa, b))
    T.TyQualified(ia, ua, sa) => ty_eq_qualified((ia, ua, sa, b))
    T.TyEvidence(mid, args, tvs, body) => ty_eq_evidence((mid, args, tvs, body, b))
    T.TyTrace(ta) => ty_eq_trace((ta, b))
    T.TyDimension(da) => match dimension_atoms(b) {
        Some(db) => dimension_equal((da, db))
        None => false
    }
    T.TyError => ty_eq_error(b)
}

ty_eq_prim : (A.PrimitiveType, T.Ty) -> Bool
ty_eq_prim (pa, b) = match b {
    T.TyPrim(pb) => T.prim_equal((pa, pb))
    _ => false
}

ty_eq_nominal : (ID.NominalId, List<T.Ty>, T.Ty) -> Bool
ty_eq_nominal (na, aa, b) = match b {
    T.TyNominal(nb, ab) => and_bool((ID.nominal_id_equal((na, nb)), ty_list_equal((aa, ab))))
    _ => false
}

ty_eq_app : (T.Ty, List<T.Ty>, T.Ty) -> Bool
ty_eq_app (fa, aa, b) = match b {
    T.TyApp(fb, ab) => and_bool((ty_equal((fa, fb)), ty_list_equal((aa, ab))))
    _ => false
}

ty_eq_var : (ID.TypeVariableId, T.Ty) -> Bool
ty_eq_var (va, b) = match b {
    T.TyVar(vb) => ID.type_var_id_equal((va, vb))
    _ => false
}

ty_eq_meta : (Int, T.Ty) -> Bool
ty_eq_meta (ma, b) = match b {
    T.TyMeta(mb) => I.equal((ma, mb))
    _ => false
}

ty_eq_tuple : (List<T.Ty>, T.Ty) -> Bool
ty_eq_tuple (ea, b) = match b {
    T.TyTuple(eb) => ty_list_equal((ea, eb))
    _ => false
}

ty_eq_fun : (T.Ty, T.Ty, T.EffectRowTy, Q.AuthorityContract, T.Ty) -> Bool
ty_eq_fun (da, ca, ra, aa, b) = match b {
    T.TyFun(db, cb, rb, ab) => and_bool((and_bool((and_bool((ty_equal((da, db)), ty_equal((ca, cb)))), row_equal((ra, rb)))), Q.authority_equal((aa, ab))))
    _ => false
}

ty_eq_qualified : (T.Ty, Q.ValueUsage, List<Q.SupportAtom>, T.Ty) -> Bool
ty_eq_qualified (ia, ua, sa, b) = match b {
    T.TyQualified(ib, ub, sb) => and_bool((and_bool((Q.usage_equal((ua, ub)), Q.support_set_equal((sa, sb)))), ty_equal((ia, ib))))
    _ => false
}

type_binders_equal : (List<ID.TypeVarRecord>, List<ID.TypeVarRecord>) -> Bool
type_binders_equal (Nil, Nil) = true
type_binders_equal (Cons(a, ar), Cons(b, br)) = {
    let ID.TypeVarRecord(av, _, ak, _) = a
    let ID.TypeVarRecord(bv, _, bk, _) = b
    match ID.type_var_id_equal((av, bv)) {
        false => false
        true => match ID.kind_equal((ak, bk)) {
            false => false
            true => type_binders_equal((ar, br))
        }
    }
}
type_binders_equal _ = false

same_evidence_binders : (ID.MethodId, List<ID.TypeVarRecord>, ID.MethodId, List<ID.TypeVarRecord>) -> Bool
same_evidence_binders (mid, tvs, other, otvs) = match ID.method_id_equal((mid, other)) {
    false => false
    true => type_binders_equal((tvs, otvs))
}

ty_eq_evidence : (ID.MethodId, List<T.Ty>, List<ID.TypeVarRecord>, T.Ty, T.Ty) -> Bool
ty_eq_evidence (mid, args, tvs, body, other) = match other {
    T.TyEvidence(om, oargs, otvs, obody) => match same_evidence_binders((mid, tvs, om, otvs)) {
        false => false
        true => ty_list_equal((Cons(body, args), Cons(obody, oargs)))
    }
    _ => false
}

ty_eq_trace : (List<T.TraceAtom>, T.Ty) -> Bool
ty_eq_trace (ta, b) = match b {
    T.TyTrace(tb) => trace_words_equal((ta, tb))
    _ => false
}

ty_eq_error : T.Ty -> Bool
ty_eq_error b = match b {
    T.TyError => true
    _ => false
}

// --- Unification and effect-row normalization ---

pub type UnifyResult =
    UnifyOk(Subst)
    | UnifyMismatch(T.Ty, T.Ty)
    | UnifyOccurs(Int, T.Ty)
    | UnifyRowMismatch(T.EffectRowTy, T.EffectRowTy)
    | UnifyIndexResource

unify_meta : (Subst, Int, T.Ty) -> UnifyResult
unify_meta (sub, id, other) = match other {
    T.TyMeta(oid) => match I.equal((id, oid)) {
        true => UnifyOk(sub)
        false => UnifyOk(bind_ty_meta((sub, id, other)))
    }
    _ => match occurs_in_ty((id, other)) {
        true => UnifyOccurs(id, other)
        false => match open_index_term(other) {
            true => defer_index((sub, T.TyMeta(id), other))
            false => UnifyOk(bind_ty_meta((sub, id, other)))
        }
    }
}

open_index_term : T.Ty -> Bool
open_index_term ty = match ty {
    T.TyTrace(atoms) => trace_has_meta(atoms)
    T.TyDimension(terms) => dimension_has_meta(terms)
    _ => false
}

pub unify_list : (Subst, List<T.Ty>, List<T.Ty>, T.Ty, T.Ty) -> UnifyResult
unify_list (sub, xs, ys, orig_a, orig_b) = match xs {
    Nil => match ys {
        Nil => UnifyOk(sub)
        Cons(_, _) => UnifyMismatch(orig_a, orig_b)
    }
    Cons(x, xr) => match ys {
        Nil => UnifyMismatch(orig_a, orig_b)
        Cons(y, yr) => match unify((sub, x, y)) {
            UnifyOk(sub2) => unify_list((sub2, xr, yr, orig_a, orig_b))
            err => err
        }
    }
}

find_matching_eff : (ID.EffectId, List<T.EffectInstanceTy>, List<T.EffectInstanceTy>) -> Option<(T.EffectInstanceTy, List<T.EffectInstanceTy>)>
find_matching_eff (eid, xs, acc) = match xs {
    Nil => None
    Cons(inst, rest) => {
        let T.EffectInstanceTy(other_id, _) = inst
        match ID.effect_id_equal((eid, other_id)) {
            true => Some((inst, append((reverse(acc), rest))))
            false => find_matching_eff((eid, rest, Cons(inst, acc)))
        }
    }
}

match_eff_lists : (Subst, List<T.EffectInstanceTy>, List<T.EffectInstanceTy>, List<T.EffectInstanceTy>, T.EffectRowTy, T.EffectRowTy) -> (UnifyResult, List<T.EffectInstanceTy>, List<T.EffectInstanceTy>)
match_eff_lists (sub, xs, ys, rem_x, orig_a, orig_b) = match xs {
    Nil => (UnifyOk(sub), reverse(rem_x), ys)
    Cons(inst, rest) => {
        let T.EffectInstanceTy(eid, args_a) = inst
        match find_matching_eff((eid, ys, Nil)) {
            None => match_eff_lists((sub, rest, ys, Cons(inst, rem_x), orig_a, orig_b))
            Some(found) => {
                let (inst_b, ys_rest) = found
                let T.EffectInstanceTy(_, args_b) = inst_b
                match unify_list((sub, args_a, args_b, T.TyError, T.TyError)) {
                    UnifyOk(sub2) => match_eff_lists((sub2, rest, ys_rest, rem_x, orig_a, orig_b))
                    _ => (UnifyRowMismatch(orig_a, orig_b), Nil, Nil)
                }
            }
        }
    }
}

pub unify_rows : (Subst, T.EffectRowTy, T.EffectRowTy) -> UnifyResult
unify_rows (sub, row_a, row_b) = {
    let ra = apply_subst_row((sub, row_a))
    let rb = apply_subst_row((sub, row_b))
    let T.EffectRowTy(ia, ta) = ra
    let T.EffectRowTy(ib, tb) = rb
    let (res, rem_a, rem_b) = match_eff_lists((sub, ia, ib, Nil, ra, rb))
    match res {
        UnifyOk(sub2) => unify_row_residuals((sub2, rem_a, ta, rem_b, tb, ra, rb))
        err => err
    }
}

/// A call's closed requirements may occupy a subset of its ambient row.
pub admit_call_row : (Subst, T.EffectRowTy, T.EffectRowTy) -> UnifyResult
admit_call_row (sub, ambient, required) = {
    let ra = apply_subst_row((sub, ambient))
    let rr = apply_subst_row((sub, required))
    let T.EffectRowTy(available, _) = ra
    let T.EffectRowTy(needed, tail) = rr
    match tail {
        None => match match_eff_lists((sub, needed, available, Nil, rr, ra)) {
            (UnifyOk(next), Nil, _) => UnifyOk(next)
            _ => unify_rows((sub, ra, rr))
        }
        Some(_) => unify_rows((sub, ra, rr))
    }
}

unify_row_residuals : (Subst, List<T.EffectInstanceTy>, Option<T.EffectTailTy>, List<T.EffectInstanceTy>, Option<T.EffectTailTy>, T.EffectRowTy, T.EffectRowTy) -> UnifyResult
unify_row_residuals (sub, rem_a, ta, rem_b, tb, orig_a, orig_b) = match rem_a {
    Nil => match rem_b {
        Nil => unify_tails((sub, ta, tb, orig_a, orig_b))
        Cons(_, _) => bind_tail_residual((sub, ta, rem_b, tb, orig_a, orig_b))
    }
    Cons(_, _) => match rem_b {
        Nil => bind_tail_residual((sub, tb, rem_a, ta, orig_a, orig_b))
        Cons(_, _) => UnifyRowMismatch(orig_a, orig_b)
    }
}

bind_tail_residual : (Subst, Option<T.EffectTailTy>, List<T.EffectInstanceTy>, Option<T.EffectTailTy>, T.EffectRowTy, T.EffectRowTy) -> UnifyResult
bind_tail_residual (sub, target_tail, rem_insts, rem_tail, orig_a, orig_b) = match target_tail {
    None => UnifyRowMismatch(orig_a, orig_b)
    Some(t) => match t {
        T.TailMeta(id) => UnifyOk(bind_row_meta((sub, id, T.EffectRowTy(rem_insts, rem_tail))))
        T.TailRigid(_) => UnifyRowMismatch(orig_a, orig_b)
    }
}

unify_tails : (Subst, Option<T.EffectTailTy>, Option<T.EffectTailTy>, T.EffectRowTy, T.EffectRowTy) -> UnifyResult
unify_tails (sub, ta, tb, orig_a, orig_b) = match ta {
    None => unify_tail_none((sub, tb, orig_a, orig_b))
    Some(a) => unify_tail_some((sub, a, tb, orig_a, orig_b))
}

unify_tail_none : (Subst, Option<T.EffectTailTy>, T.EffectRowTy, T.EffectRowTy) -> UnifyResult
unify_tail_none (sub, tb, orig_a, orig_b) = match tb {
    None => UnifyOk(sub)
    Some(b) => match b {
        T.TailMeta(id) => UnifyOk(bind_row_meta((sub, id, T.pure_row ())))
        T.TailRigid(_) => UnifyRowMismatch(orig_a, orig_b)
    }
}

unify_tail_some : (Subst, T.EffectTailTy, Option<T.EffectTailTy>, T.EffectRowTy, T.EffectRowTy) -> UnifyResult
unify_tail_some (sub, a, tb, orig_a, orig_b) = match a {
    T.TailMeta(id) => unify_tail_meta((sub, id, tb))
    T.TailRigid(va) => unify_tail_rigid((sub, va, tb, orig_a, orig_b))
}

unify_tail_meta : (Subst, Int, Option<T.EffectTailTy>) -> UnifyResult
unify_tail_meta (sub, id, tb) = match tb {
    None => UnifyOk(bind_row_meta((sub, id, T.pure_row ())))
    Some(b) => match b {
        T.TailMeta(oid) => match I.equal((id, oid)) {
            true => UnifyOk(sub)
            false => UnifyOk(bind_row_meta((sub, id, T.EffectRowTy(Nil, Some(T.TailMeta(oid))))))
        }
        T.TailRigid(vb) => UnifyOk(bind_row_meta((sub, id, T.EffectRowTy(Nil, Some(T.TailRigid(vb))))))
    }
}

unify_tail_rigid : (Subst, ID.TypeVariableId, Option<T.EffectTailTy>, T.EffectRowTy, T.EffectRowTy) -> UnifyResult
unify_tail_rigid (sub, va, tb, orig_a, orig_b) = match tb {
    None => UnifyRowMismatch(orig_a, orig_b)
    Some(b) => match b {
        T.TailRigid(vb) => match ID.type_var_id_equal((va, vb)) {
            true => UnifyOk(sub)
            false => UnifyRowMismatch(orig_a, orig_b)
        }
        T.TailMeta(id) => UnifyOk(bind_row_meta((sub, id, T.EffectRowTy(Nil, Some(T.TailRigid(va))))))
    }
}

pub unify : (Subst, T.Ty, T.Ty) -> UnifyResult
unify (sub, a, b) = match charge_index_types((sub, Cons(a, Cons(b, Nil)))) {
    None => UnifyIndexResource
    Some(charged) => unify_charged((charged, a, b))
}

unify_charged : (Subst, T.Ty, T.Ty) -> UnifyResult
unify_charged (sub, a, b) = {
    let ta = apply_subst_ty((sub, a))
    let tb = apply_subst_ty((sub, b))
    match ta {
        T.TyError => UnifyOk(sub)
        T.TyMeta(id) => unify_meta((sub, id, tb))
        _ => match tb {
            T.TyError => UnifyOk(sub)
            T.TyMeta(id) => unify_meta((sub, id, ta))
            T.TyQualified(_, _, _) => unify_qualified_boundary((sub, ta, tb))
            _ => unify_concrete((sub, ta, tb))
        }
    }
}

// Deferred equations carry their source origin and are discharged before publication.
// Ordinary unification (including Core validation) has no source origin and remains strict.
set_equation_context : (Subst, Option<ByteSpan>, List<IndexEquation>) -> Subst
set_equation_context (sub, origin, equations) = {
    let Subst(ts, rs, templates, info) = sub
    let SubstInfo(usage, active, _, _, restrictions, context) = info
    Subst(ts, rs, templates, SubstInfo(usage, active, origin, equations, restrictions, context))
}

equations_of : Subst -> List<IndexEquation>
equations_of sub = {
    let Subst(_, _, _, info) = sub
    let SubstInfo(_, _, _, equations, _, _) = info
    equations
}

defer_index : (Subst, T.Ty, T.Ty) -> UnifyResult
defer_index (sub, left, right) = {
    let Subst(_, _, _, info) = sub
    let SubstInfo(_, _, origin, equations, _, _) = info
    match origin {
        None => UnifyMismatch(left, right)
        Some(sp) => UnifyOk(set_equation_context((sub, origin, Cons(IndexEquation(left, right, sp), equations))))
    }
}

// Reserve cumulative structural work before expanding index metavariable words.
index_work_limit : Unit -> Int
index_work_limit () = 262144

index_work_remaining : (Subst, T.Ty, Int) -> Int
index_work_remaining (sub, ty, fuel) = match compare_int((fuel, 0)) {
    Lt => 0
    EqOrd => 0
    _ => match ty {
        T.TyTrace(atoms) => trace_work_remaining((sub, atoms, fuel))
        T.TyDimension(terms) => {
            let after = dimension_work_remaining((sub, terms, fuel))
            let count = I.add((fuel, negate_int(after)))
            I.add((fuel, negate_int(I.mul((count, count)))))
        }
        T.TyMeta(meta) => index_meta_work_remaining((sub, meta, fuel))
        _ => index_children_work_remaining((sub, index_type_children(ty), fuel))
    }
}

index_meta_work_remaining : (Subst, Int, Int) -> Int
index_meta_work_remaining (sub, meta, fuel) = {
    let Subst(bindings, _, _, _) = sub
    match lookup_ty_meta((meta, bindings)) {
        Some(ty) => index_work_remaining((sub, ty, fuel))
        None => fuel
    }
}

index_children_work_remaining : (Subst, List<T.Ty>, Int) -> Int
index_children_work_remaining (sub, tys, fuel) = match tys {
    Nil => fuel
    Cons(ty, rest) => index_children_work_remaining((sub, rest, index_work_remaining((sub, ty, fuel))))
}

trace_work_remaining : (Subst, List<T.TraceAtom>, Int) -> Int
trace_work_remaining (sub, atoms, fuel) = match compare_int((fuel, 0)) {
    Lt => 0
    EqOrd => 0
    _ => match atoms {
        Nil => fuel
        Cons(atom, rest) => {
            let next = I.add((fuel, negate_int(1)))
            let remaining = match atom {
                T.TraceMeta(meta) => index_meta_work_remaining((sub, meta, next))
                _ => next
            }
            trace_work_remaining((sub, rest, remaining))
        }
    }
}

dimension_work_remaining : (Subst, List<(T.DimensionAtom, Int)>, Int) -> Int
dimension_work_remaining (sub, terms, fuel) = match compare_int((fuel, 0)) {
    Lt => 0
    EqOrd => 0
    _ => match terms {
        Nil => fuel
        Cons((atom, _), rest) => {
            let next = I.add((fuel, negate_int(1)))
            let remaining = match atom {
                T.DimensionMeta(meta) => dimension_meta_work_remaining((sub, meta, next))
                _ => next
            }
            dimension_work_remaining((sub, rest, remaining))
        }
    }
}

// A referenced dimension contributes its expanded term count. Charge the
// enclosing normalization quadratically once, including all expanded terms.
dimension_meta_work_remaining : (Subst, Int, Int) -> Int
dimension_meta_work_remaining (sub, meta, fuel) = {
    let Subst(bindings, _, _, _) = sub
    match lookup_ty_meta((meta, bindings)) {
        Some(T.TyDimension(terms)) => dimension_work_remaining((sub, terms, fuel))
        Some(T.TyMeta(other)) => dimension_meta_work_remaining((sub, other, fuel))
        _ => fuel
    }
}

pub charge_index_types : (Subst, List<T.Ty>) -> Option<Subst>
charge_index_types (sub, tys) = {
    let CoreIndexContext(schemes, vars, used) = index_context(sub)
    let remaining = I.add((index_work_limit(()), negate_int(used)))
    let after = index_children_work_remaining((sub, tys, remaining))
    match compare_int((after, 0)) {
        Lt => None
        EqOrd => None
        _ => Some(with_index_context((sub, CoreIndexContext(schemes, vars, I.add((index_work_limit(()), negate_int(after)))))))
    }
}

pub unify_at : (Subst, T.Ty, T.Ty, ByteSpan) -> UnifyResult
unify_at (sub, left, right, sp) = match unify((set_equation_context((sub, Some(sp), equations_of(sub))), left, right)) {
    UnifyOk(next) => UnifyOk(set_equation_context((next, None, equations_of(next))))
    err => err
}

pub index_resource_diag : ByteSpan -> T.TypeDiagnostic
index_resource_diag sp = T.diag_simple(("internal.resource.type-work", sp, "Algebraic index structural work limit exceeded"))

pub discharge_indices : Subst -> (Subst, List<T.TypeDiagnostic>)
discharge_indices sub = {
    let (settled, failed) = settle_index_pass((sub, equations_of(sub), Nil))
    let pending = equations_of(settled)
    (set_equation_context((settled, None, Nil)), unresolved_indices((settled, pending, failed)))
}

settle_index_pass : (Subst, List<IndexEquation>, List<T.TypeDiagnostic>) -> (Subst, List<T.TypeDiagnostic>)
settle_index_pass (sub, equations, diags) = {
    let clean = set_equation_context((sub, None, Nil))
    let (next, failed) = retry_equations((clean, equations, diags))
    let pending = equations_of(next)
    match I.equal((length(pending), length(equations))) {
        true => (next, failed)
        false => settle_index_pass((next, pending, failed))
    }
}

retry_equations : (Subst, List<IndexEquation>, List<T.TypeDiagnostic>) -> (Subst, List<T.TypeDiagnostic>)
retry_equations (sub, equations, diags) = match equations {
    Nil => (sub, diags)
    Cons(IndexEquation(left, right, sp), rest) => match unify_at((sub, left, right, sp)) {
        UnifyOk(next) => retry_equations((next, rest, diags))
        UnifyIndexResource => (set_equation_context((sub, None, Nil)), Cons(index_resource_diag(sp), diags))
        _ => {
            let diag = T.diag_mismatch(("type.mismatch", sp, apply_subst_ty((sub, left)), apply_subst_ty((sub, right)), "Algebraic indices do not agree"))
            retry_equations((sub, rest, Cons(diag, diags)))
        }
    }
}

unresolved_indices : (Subst, List<IndexEquation>, List<T.TypeDiagnostic>) -> List<T.TypeDiagnostic>
unresolved_indices (sub, equations, diags) = match equations {
    Nil => diags
    Cons(IndexEquation(left, right, sp), rest) => {
        let diag = T.diag_mismatch(("type.index-unresolved", sp, apply_subst_ty((sub, left)), apply_subst_ty((sub, right)), "Cannot solve algebraic index equation"))
        unresolved_indices((sub, rest, Cons(diag, diags)))
    }
}

// A local lambda quantifies only newly inferred fixed-kind index variables
// absent from every ambient binding. Other unresolved equations remain live.
type GeneralizableIndex = GeneralizableIndex(Int, ID.ResolvedKind)

index_candidate : (Int, ID.ResolvedKind, List<GeneralizableIndex>) -> List<GeneralizableIndex>
index_candidate (meta, kind, candidates) = match candidates {
    Nil => Cons(GeneralizableIndex(meta, kind), Nil)
    Cons(GeneralizableIndex(other, existing_kind), rest) => match I.equal((meta, other)) {
        true => candidates
        false => Cons(GeneralizableIndex(other, existing_kind), index_candidate((meta, kind, rest)))
    }
}

trace_candidates : (List<T.TraceAtom>, List<GeneralizableIndex>) -> List<GeneralizableIndex>
trace_candidates (atoms, acc) = match atoms {
    Nil => acc
    Cons(T.TraceMeta(meta), rest) => trace_candidates((rest, index_candidate((meta, ID.RKindIndex, acc))))
    Cons(_, rest) => trace_candidates((rest, acc))
}

dimension_candidates : (List<(T.DimensionAtom, Int)>, List<GeneralizableIndex>) -> List<GeneralizableIndex>
dimension_candidates (terms, acc) = match terms {
    Nil => acc
    Cons((T.DimensionMeta(meta), _), rest) => dimension_candidates((rest, index_candidate((meta, ID.RKindDimension, acc))))
    Cons(_, rest) => dimension_candidates((rest, acc))
}

nominal_index_candidates : (Subst, List<ID.TypeVarRecord>, List<T.Ty>, List<GeneralizableIndex>) -> List<GeneralizableIndex>
nominal_index_candidates (sub, params, args, acc) = match args {
    Nil => acc
    Cons(ty, more) => match params {
        Nil => collect_index_candidates((sub, ty, ID.RKindType, acc))
        Cons(param, rest) => {
            let ID.TypeVarRecord(_, _, kind, _) = param
            let next = collect_index_candidates((sub, ty, kind, acc))
            nominal_index_candidates((sub, rest, more, next))
        }
    }
}

collect_index_candidates : (Subst, T.Ty, ID.ResolvedKind, List<GeneralizableIndex>) -> List<GeneralizableIndex>
collect_index_candidates (sub, ty, kind, acc) = match ty {
    T.TyMeta(meta) => match kind {
        ID.RKindIndex => index_candidate((meta, kind, acc))
        ID.RKindDimension => index_candidate((meta, kind, acc))
        _ => acc
    }
    T.TyTrace(atoms) => trace_candidates((atoms, acc))
    T.TyDimension(terms) => dimension_candidates((terms, acc))
    T.TyNominal(id, args) => nominal_index_candidates((sub, nominal_parameters((sub, id)), args, acc))
    _ => collect_index_candidate_children((sub, index_type_children(ty), acc))
}

collect_index_candidate_children : (Subst, List<T.Ty>, List<GeneralizableIndex>) -> List<GeneralizableIndex>
collect_index_candidate_children (sub, children, acc) = match children {
    Nil => acc
    Cons(ty, rest) => collect_index_candidate_children((sub, rest, collect_index_candidates((sub, ty, ID.RKindType, acc))))
}

index_meta_captured : (Subst, Int, List<(ID.BinderId, T.Scheme)>) -> Bool
index_meta_captured (sub, meta, bindings) = match bindings {
    Nil => false
    Cons((_, scheme), rest) => {
        let T.Scheme(_, constraints, ty) = scheme
        match or_bool((occurs_in_ty((meta, apply_subst_ty((sub, ty)))), constraints_contain_meta((sub, meta, constraints)))) {
            true => true
            false => index_meta_captured((sub, meta, rest))
        }
    }
}

constraints_contain_meta : (Subst, Int, List<T.ConstraintTy>) -> Bool
constraints_contain_meta (sub, meta, constraints) = match constraints {
    Nil => false
    Cons(T.ConstraintTy(_, args, _), rest) => match occurs_in_ty_list((meta, apply_subst_ty_list((sub, args)))) {
        true => true
        false => constraints_contain_meta((sub, meta, rest))
    }
}

eligible_index_candidates : (Subst, List<GeneralizableIndex>, List<(ID.BinderId, T.Scheme)>, Int) -> List<GeneralizableIndex>
eligible_index_candidates (sub, candidates, bindings, first) = match candidates {
    Nil => Nil
    Cons(candidate, rest) => {
        let GeneralizableIndex(meta, _) = candidate
        let more = eligible_index_candidates((sub, rest, bindings, first))
        match compare_int((meta, first)) {
            Lt => more
            _ => match index_meta_captured((sub, meta, bindings)) {
                true => more
                false => Cons(candidate, more)
            }
        }
    }
}

index_equation_mentions : (Subst, IndexEquation, List<GeneralizableIndex>) -> Bool
index_equation_mentions (sub, equation, candidates) = match candidates {
    Nil => false
    Cons(GeneralizableIndex(meta, _), rest) => {
        let IndexEquation(a, b, _) = equation
        let left = apply_subst_ty((sub, a))
        let right = apply_subst_ty((sub, b))
        match or_bool((occurs_in_ty((meta, left)), occurs_in_ty((meta, right)))) {
            true => true
            false => index_equation_mentions((sub, equation, rest))
        }
    }
}

partition_generalized_eqs : (Subst, List<IndexEquation>, List<GeneralizableIndex>, List<IndexEquation>, List<IndexEquation>) -> (List<IndexEquation>, List<IndexEquation>)
partition_generalized_eqs (sub, equations, candidates, affected, retained) = match equations {
    Nil => (affected, retained)
    Cons(eq, rest) => match index_equation_mentions((sub, eq, candidates)) {
        true => partition_generalized_eqs((sub, rest, candidates, Cons(eq, affected), retained))
        false => partition_generalized_eqs((sub, rest, candidates, affected, Cons(eq, retained)))
    }
}

freeze_index_candidates : (Subst, List<GeneralizableIndex>, ID.ModuleId, ByteSpan, List<ID.TypeVarRecord>) -> (Subst, List<ID.TypeVarRecord>)
freeze_index_candidates (sub, candidates, mid, sp, params) = match candidates {
    Nil => (sub, params)
    Cons(GeneralizableIndex(meta, kind), rest) => {
        let tv = ID.TypeVariableId(mid, negate_int(I.add((I.mul((3, I.add((meta, 1)))), 2))))
        let param = ID.TypeVarRecord(tv, "_index", kind, sp)
        freeze_index_candidates((bind_ty_meta((sub, meta, T.TyVar(tv))), rest, mid, sp, Cons(param, params)))
    }
}

pub generalize_index_lambda : (Subst, T.Ty, List<(ID.BinderId, T.Scheme)>, Int, ID.ModuleId, ByteSpan) -> (Subst, T.Scheme, List<T.TypeDiagnostic>)
generalize_index_lambda (sub, ty, bindings, first, mid, sp) = {
    let candidates = collect_index_candidates((sub, apply_subst_ty((sub, ty)), ID.RKindType, Nil))
    match eligible_index_candidates((sub, candidates, bindings, first)) {
        Nil => (sub, T.mono_scheme(ty), Nil)
        _ => finish_index_generalization((sub, ty, bindings, first, mid, sp))
    }
}

finish_index_generalization : (Subst, T.Ty, List<(ID.BinderId, T.Scheme)>, Int, ID.ModuleId, ByteSpan) -> (Subst, T.Scheme, List<T.TypeDiagnostic>)
finish_index_generalization (sub, ty, bindings, first, mid, sp) = {
    let (settled, failed) = settle_index_pass((sub, equations_of(sub), Nil))
    let current = apply_subst_ty((settled, ty))
    let candidates = eligible_index_candidates((settled, collect_index_candidates((settled, current, ID.RKindType, Nil)), bindings, first))
    let (affected, retained) = partition_generalized_eqs((settled, equations_of(settled), candidates, Nil, Nil))
    let diags = unresolved_indices((settled, affected, failed))
    let (frozen, params) = freeze_index_candidates((set_equation_context((settled, None, retained)), candidates, mid, sp, Nil))
    (frozen, T.Scheme(params, Nil, apply_subst_ty((frozen, current))), diags)
}

unify_concrete : (Subst, T.Ty, T.Ty) -> UnifyResult
unify_concrete (sub, ta, tb) = match ta {
    T.TyPrim(pa) => unify_prim((sub, pa, ta, tb))
    T.TyNominal(na, aa) => unify_nominal((sub, na, aa, ta, tb))
    T.TyApp(fa, aa) => unify_app((sub, fa, aa, ta, tb))
    T.TyVar(va) => unify_var((sub, va, ta, tb))
    T.TyTuple(ea) => unify_tuple((sub, ea, ta, tb))
    T.TyFun(da, ca, ra, aa) => unify_fun_rhs((sub, da, ca, ra, aa, ta, tb))
    T.TyQualified(_, _, _) => unify_qualified_boundary((sub, ta, tb))
    T.TyEvidence(mid, args, tvs, body) => unify_evidence((sub, mid, args, tvs, body, ta, tb))
    T.TyTrace(xa) => unify_trace((sub, xa, ta, tb))
    T.TyDimension(da) => unify_dimension((sub, da, ta, tb))
    _ => UnifyMismatch(ta, tb)
}

peel_suffix : (List<T.Ty>, List<T.Ty>, List<T.Ty>) -> Option<(List<T.Ty>, List<T.Ty>)>
peel_suffix (rfull, pat, acc) = match pat {
    Nil => Some((reverse(rfull), acc))
    Cons(_, prest) => match rfull {
        Nil => None
        Cons(x, rrest) => peel_suffix((rrest, prest, Cons(x, acc)))
    }
}

split_suffix_by_shape : (List<T.Ty>, List<T.Ty>) -> Option<(List<T.Ty>, List<T.Ty>)>
split_suffix_by_shape (full, pat) = peel_suffix((reverse(full), pat, Nil))

unify_app_with_nominal : (Subst, T.Ty, List<T.Ty>, ID.NominalId, List<T.Ty>, T.Ty, T.Ty) -> UnifyResult
unify_app_with_nominal (sub, fa, aa, nb, ab, ta, tb) = match split_suffix_by_shape((ab, aa)) {
    None => UnifyMismatch(ta, tb)
    Some(pair) => {
        let (prefix, suffix) = pair
        match unify((sub, fa, T.TyNominal(nb, prefix))) {
            UnifyOk(sub1) => unify_list((sub1, aa, suffix, ta, tb))
            err => err
        }
    }
}

unify_app : (Subst, T.Ty, List<T.Ty>, T.Ty, T.Ty) -> UnifyResult
unify_app (sub, fa, aa, ta, tb) = match tb {
    T.TyApp(fb, ab) => match unify((sub, fa, fb)) {
        UnifyOk(sub1) => unify_list((sub1, aa, ab, ta, tb))
        err => err
    }
    T.TyNominal(nb, ab) => unify_app_with_nominal((sub, fa, aa, nb, ab, ta, tb))
    _ => UnifyMismatch(ta, tb)
}

unify_prim : (Subst, A.PrimitiveType, T.Ty, T.Ty) -> UnifyResult
unify_prim (sub, pa, ta, tb) = match tb {
    T.TyPrim(pb) => match T.prim_equal((pa, pb)) {
        true => UnifyOk(sub)
        false => UnifyMismatch(ta, tb)
    }
    _ => UnifyMismatch(ta, tb)
}

unify_nominal : (Subst, ID.NominalId, List<T.Ty>, T.Ty, T.Ty) -> UnifyResult
unify_nominal (sub, na, aa, ta, tb) = match tb {
    T.TyNominal(nb, ab) => match ID.nominal_id_equal((na, nb)) {
        true => unify_list((sub, aa, ab, ta, tb))
        false => UnifyMismatch(ta, tb)
    }
    T.TyApp(fb, ab) => unify_app_with_nominal((sub, fb, ab, na, aa, ta, tb))
    _ => UnifyMismatch(ta, tb)
}

unify_var : (Subst, ID.TypeVariableId, T.Ty, T.Ty) -> UnifyResult
unify_var (sub, va, ta, tb) = match tb {
    T.TyVar(vb) => match ID.type_var_id_equal((va, vb)) {
        true => UnifyOk(sub)
        false => UnifyMismatch(ta, tb)
    }
    T.TyTrace(atoms) => unify_trace((sub, atoms, tb, ta))
    T.TyDimension(terms) => unify_dimension((sub, terms, tb, ta))
    _ => UnifyMismatch(ta, tb)
}

unify_tuple : (Subst, List<T.Ty>, T.Ty, T.Ty) -> UnifyResult
unify_tuple (sub, ea, ta, tb) = match tb {
    T.TyTuple(eb) => unify_list((sub, ea, eb, ta, tb))
    _ => UnifyMismatch(ta, tb)
}

check_auth_after_unify : (UnifyResult, Q.AuthorityContract, Q.AuthorityContract, T.Ty, T.Ty) -> UnifyResult
check_auth_after_unify (res, aa, ab, ta, tb) = match res {
    UnifyOk(sub1) => match Q.authority_equal((apply_subst_authority((sub1, aa)), apply_subst_authority((sub1, ab)))) {
        true => UnifyOk(sub1)
        false => UnifyMismatch(ta, tb)
    }
    err => err
}

unify_fun_rhs : (Subst, T.Ty, T.Ty, T.EffectRowTy, Q.AuthorityContract, T.Ty, T.Ty) -> UnifyResult
unify_fun_rhs (sub, da, ca, ra, aa, ta, tb) = match tb {
    T.TyFun(db, cb, rb, ab) => check_auth_after_unify((unify_fun((sub, da, ca, ra, db, cb, rb)), aa, ab, ta, tb))
    _ => UnifyMismatch(ta, tb)
}

check_support_after_unify : (UnifyResult, List<Q.SupportAtom>, List<Q.SupportAtom>, T.Ty, T.Ty) -> UnifyResult
check_support_after_unify (res, sa, sb, ta, tb) = match res {
    UnifyOk(sub1) => match Q.support_set_equal((apply_subst_support((sub1, sa)), apply_subst_support((sub1, sb)))) {
        true => UnifyOk(sub1)
        false => UnifyMismatch(ta, tb)
    }
    err => err
}

unify_qualified_boundary : (Subst, T.Ty, T.Ty) -> UnifyResult
unify_qualified_boundary (sub, ta, tb) = match Q.usage_equal((T.ty_usage(ta), T.ty_usage(tb))) {
    false => UnifyMismatch(ta, tb)
    true => check_support_after_unify((unify((sub, T.unqualify_ty(ta), T.unqualify_ty(tb))), T.ty_support(ta), T.ty_support(tb), ta, tb))
}

unify_evidence : (Subst, ID.MethodId, List<T.Ty>, List<ID.TypeVarRecord>, T.Ty, T.Ty, T.Ty) -> UnifyResult
unify_evidence (sub, mid, args, tvs, body, ta, tb) = match tb {
    T.TyEvidence(om, oargs, otvs, obody) => match same_evidence_binders((mid, tvs, om, otvs)) {
        false => UnifyMismatch(ta, tb)
        true => unify_evidence_body((unify_list((sub, args, oargs, ta, tb)), body, obody, ta, tb))
    }
    _ => UnifyMismatch(ta, tb)
}

unify_evidence_body : (UnifyResult, T.Ty, T.Ty, T.Ty, T.Ty) -> UnifyResult
unify_evidence_body (result, body, obody, ta, tb) = match result {
    UnifyOk(sub) => match ty_equal((apply_subst_ty((sub, body)), apply_subst_ty((sub, obody)))) {
        true => UnifyOk(sub)
        false => UnifyMismatch(ta, tb)
    }
    _ => result
}

unify_trace : (Subst, List<T.TraceAtom>, T.Ty, T.Ty) -> UnifyResult
unify_trace (sub, xa, ta, tb) = match trace_atoms(tb) {
    Some(xb) => {
        let (left, right) = cancel_trace_prefix((xa, xb))
        let (lrev, rrev) = cancel_trace_prefix((reverse(left), reverse(right)))
        solve_trace_remainder((sub, reverse(lrev), reverse(rrev), ta, tb))
    }
    _ => UnifyMismatch(ta, tb)
}

unify_dimension : (Subst, List<(T.DimensionAtom, Int)>, T.Ty, T.Ty) -> UnifyResult
unify_dimension (sub, da, ta, tb) = match dimension_atoms(tb) {
    None => UnifyMismatch(ta, tb)
    Some(db) => solve_dimension((sub, dimension_merge((db, negate_int(1), da)), Nil, ta, tb))
}

solve_dimension : (Subst, List<(T.DimensionAtom, Int)>, List<(T.DimensionAtom, Int)>, T.Ty, T.Ty) -> UnifyResult
solve_dimension (sub, terms, rigid, ta, tb) = match terms {
    Nil => match rigid {
        Nil => UnifyOk(sub)
        _ => UnifyMismatch(ta, tb)
    }
    Cons((T.DimensionMeta(id), coefficient), rest) => {
        let others = append((rigid, rest))
        match (dimension_has_meta(others), I.equal((coefficient, 1)), I.equal((coefficient, negate_int(1)))) {
            (false, true, _) => unify_meta((sub, id, canonical_dimension(dimension_merge((others, negate_int(1), Nil)))))
            (false, _, true) => unify_meta((sub, id, canonical_dimension(dimension_merge((others, 1, Nil)))))
            _ => defer_index((sub, ta, tb))
        }
    }
    Cons(term, rest) => solve_dimension((sub, rest, Cons(term, rigid), ta, tb))
}

cancel_trace_prefix : (List<T.TraceAtom>, List<T.TraceAtom>) -> (List<T.TraceAtom>, List<T.TraceAtom>)
cancel_trace_prefix (a, b) = match (a, b) {
    (Cons(x, xs), Cons(y, ys)) => match trace_atom_equal((x, y)) {
        true => cancel_trace_prefix((xs, ys))
        false => (a, b)
    }
    _ => (a, b)
}

solve_trace_remainder : (Subst, List<T.TraceAtom>, List<T.TraceAtom>, T.Ty, T.Ty) -> UnifyResult
solve_trace_remainder (sub, left, right, ta, tb) = match (left, right) {
    (Nil, Nil) => UnifyOk(sub)
    (Cons(T.TraceMeta(id), Nil), _) => bind_trace_meta((sub, id, right, ta, tb))
    (_, Cons(T.TraceMeta(id), Nil)) => bind_trace_meta((sub, id, left, ta, tb))
    _ => match or_bool((trace_has_meta(left), trace_has_meta(right))) {
        true => defer_index((sub, ta, tb))
        false => UnifyMismatch(ta, tb)
    }
}

bind_trace_meta : (Subst, Int, List<T.TraceAtom>, T.Ty, T.Ty) -> UnifyResult
bind_trace_meta (sub, id, word, ta, tb) = match trace_has_meta(word) {
    true => defer_index((sub, ta, tb))
    false => unify_meta((sub, id, canonical_trace(word)))
}

unify_fun : (Subst, T.Ty, T.Ty, T.EffectRowTy, T.Ty, T.Ty, T.EffectRowTy) -> UnifyResult
unify_fun (sub, da, ca, ra, db, cb, rb) = match unify((sub, da, db)) {
    UnifyOk(sub1) => match unify((sub1, ca, cb)) {
        UnifyOk(sub2) => unify_rows((sub2, ra, rb))
        err => err
    }
    err => err
}

// --- Function exposure rule (AD-0006) ---

pub expose_function : (Subst, T.Ty) -> Option<(T.Ty, T.Ty, T.EffectRowTy)>
expose_function (sub, ty) = match apply_subst_ty((sub, ty)) {
    T.TyFun(dom, cod, eff, _) => Some((dom, cod, eff))
    T.TyQualified(inner, _, _) => expose_function((sub, inner))
    _ => None
}

pub expose_function_with_authority : (Subst, T.Ty) -> Option<(T.Ty, T.Ty, T.EffectRowTy, Q.AuthorityContract)>
expose_function_with_authority (sub, ty) = match apply_subst_ty((sub, ty)) {
    T.TyFun(dom, cod, eff, auth) => Some((dom, cod, eff, auth))
    T.TyQualified(inner, _, _) => expose_function_with_authority((sub, inner))
    _ => None
}

/// Checks whether `actual` may be restricted at an outer qualified-value boundary to `expected`.
/// Permits narrowing usage (`UUnrestricted -> UAffine -> ULinear`) and widening retained support;
/// keeps underlying shape, nested qualifications, effect row, and authority contract invariant.
pub safe_value_restriction : (Subst, T.Ty, T.Ty) -> Option<Subst>
safe_value_restriction (sub, actual, expected) = {
    let a = apply_subst_ty((sub, actual))
    let e = apply_subst_ty((sub, expected))
    match Q.usage_le((T.ty_usage(a), T.ty_usage(e))) {
        false => None
        true => check_restricted_support((unify((sub, T.unqualify_ty(a), T.unqualify_ty(e))), T.ty_support(a), T.ty_support(e)))
    }
}

check_restricted_support : (UnifyResult, List<Q.SupportAtom>, List<Q.SupportAtom>) -> Option<Subst>
check_restricted_support (result, actual, expected) = match result {
    UnifyOk(sub) => match Q.support_subset((apply_subst_support((sub, actual)), apply_subst_support((sub, expected)))) {
        true => Some(sub)
        false => None
    }
    _ => None
}

// --- Scheme instantiation & rank-1 generalization ---

lookup_tv_sub : (ID.TypeVariableId, List<(ID.TypeVariableId, T.Ty)>) -> Option<T.Ty>
lookup_tv_sub (tv, xs) = match xs {
    Nil => None
    Cons(pair, rest) => {
        let (k, v) = pair
        match ID.type_var_id_equal((k, tv)) {
            true => Some(v)
            false => lookup_tv_sub((tv, rest))
        }
    }
}

lookup_row_tv_sub : (ID.TypeVariableId, List<(ID.TypeVariableId, T.EffectTailTy)>) -> Option<T.EffectTailTy>
lookup_row_tv_sub (tv, xs) = match xs {
    Nil => None
    Cons(pair, rest) => {
        let (k, v) = pair
        match ID.type_var_id_equal((k, tv)) {
            true => Some(v)
            false => lookup_row_tv_sub((tv, rest))
        }
    }
}

pub subst_tv_ty : (List<(ID.TypeVariableId, T.Ty)>, List<(ID.TypeVariableId, T.EffectTailTy)>, T.Ty) -> T.Ty
subst_tv_ty (tsub, rsub, ty) = subst_tv_ty_ctx((Nil, tsub, rsub, ty))

pub subst_tv_ty_with_support : (Subst, List<(ID.TypeVariableId, T.Ty)>, List<(ID.TypeVariableId, T.EffectTailTy)>, T.Ty) -> T.Ty
subst_tv_ty_with_support (sub, tsub, rsub, ty) = {
    let Subst(_, _, templates, _) = sub
    subst_tv_ty_ctx((templates, tsub, rsub, ty))
}

subst_tv_ty_ctx : (List<SupportTemplate>, List<(ID.TypeVariableId, T.Ty)>, List<(ID.TypeVariableId, T.EffectTailTy)>, T.Ty) -> T.Ty
subst_tv_ty_ctx (templates, tsub, rsub, ty) = match ty {
    T.TyPrim(p) => T.TyPrim(p)
    T.TyNominal(nid, args) => T.TyNominal(nid, subst_tv_ty_list_ctx((templates, tsub, rsub, args)))
    T.TyApp(f, args) => make_ty_app((subst_tv_ty_ctx((templates, tsub, rsub, f)), subst_tv_ty_list_ctx((templates, tsub, rsub, args))))
    T.TyVar(tv) => match lookup_tv_sub((tv, tsub)) {
        None => T.TyVar(tv)
        Some(rep) => rep
    }
    T.TyMeta(id) => T.TyMeta(id)
    T.TyTuple(elems) => T.TyTuple(subst_tv_ty_list_ctx((templates, tsub, rsub, elems)))
    T.TyFun(dom, cod, eff, auth) => T.TyFun(subst_tv_ty_ctx((templates, tsub, rsub, dom)), subst_tv_ty_ctx((templates, tsub, rsub, cod)), subst_tv_row((templates, tsub, rsub, eff)), subst_tv_authority((tsub, auth)))
    T.TyQualified(inner, usage, sup) => T.mk_qualified((subst_tv_ty_ctx((templates, tsub, rsub, inner)), usage, instantiate_support((templates, tsub, sup))))
    T.TyEvidence(mid, args, tvs, body) => subst_evidence((templates, tsub, rsub, mid, args, tvs, body))
    T.TyTrace(t) => trace_apply((t, trace_subst_variable tsub, Nil))
    T.TyDimension(t) => dimension_apply((t, dimension_subst_variable tsub, Nil))
    T.TyError => T.TyError
}

scope_atom_from_ty : (ID.TypeVariableId, T.Ty) -> Q.ScopeAtom
scope_atom_from_ty (tv, rep) = match rep {
    T.TyNominal(nid, args) => match args {
        Nil => Q.ScopeNominal(nid)
        _ => Q.ScopeVar(tv)
    }
    T.TyVar(tv2) => Q.ScopeVar(tv2)
    T.TyMeta(m) => Q.ScopeMeta(m)
    _ => Q.ScopeVar(tv)
}

subst_tv_scope_atom : (List<(ID.TypeVariableId, T.Ty)>, Q.ScopeAtom) -> Q.ScopeAtom
subst_tv_scope_atom (tsub, atom) = match atom {
    Q.ScopeVar(tv) => match lookup_tv_sub((tv, tsub)) {
        Some(rep) => scope_atom_from_ty((tv, rep))
        None => Q.ScopeVar(tv)
    }
    _ => atom
}

subst_tv_steps : (List<(ID.TypeVariableId, T.Ty)>, List<Q.AuthorityStep>) -> List<Q.AuthorityStep>
subst_tv_steps (tsub, xs) = match xs {
    Nil => Nil
    Cons(Q.AuthorityStep(s, p1, p2), rest) => Cons(Q.AuthorityStep(subst_tv_scope_atom((tsub, s)), p1, p2), subst_tv_steps((tsub, rest)))
}

subst_tv_apart : (List<(ID.TypeVariableId, T.Ty)>, List<(Q.ScopeAtom, Q.ScopeAtom)>) -> List<(Q.ScopeAtom, Q.ScopeAtom)>
subst_tv_apart (tsub, xs) = match xs {
    Nil => Nil
    Cons((a, b), rest) => Cons((subst_tv_scope_atom((tsub, a)), subst_tv_scope_atom((tsub, b))), subst_tv_apart((tsub, rest)))
}

subst_tv_authority : (List<(ID.TypeVariableId, T.Ty)>, Q.AuthorityContract) -> Q.AuthorityContract
subst_tv_authority (tsub, auth) = {
    let Q.AuthorityContract(steps, apart) = auth
    Q.AuthorityContract(subst_tv_steps((tsub, steps)), subst_tv_apart((tsub, apart)))
}

mask_evidence_binders : (List<ID.TypeVarRecord>, List<(ID.TypeVariableId, T.Ty)>, List<(ID.TypeVariableId, T.EffectTailTy)>) -> (List<(ID.TypeVariableId, T.Ty)>, List<(ID.TypeVariableId, T.EffectTailTy)>)
mask_evidence_binders (tvs, tsub, rsub) = match tvs {
    Nil => (tsub, rsub)
    Cons(ID.TypeVarRecord(tv, _, _, _), rest) => mask_evidence_binders((rest, Cons((tv, T.TyVar(tv)), tsub), Cons((tv, T.TailRigid(tv)), rsub)))
}

subst_evidence : (List<SupportTemplate>, List<(ID.TypeVariableId, T.Ty)>, List<(ID.TypeVariableId, T.EffectTailTy)>, ID.MethodId, List<T.Ty>, List<ID.TypeVarRecord>, T.Ty) -> T.Ty
subst_evidence (templates, tsub, rsub, mid, args, tvs, body) = {
    let (inner_tsub, inner_rsub) = mask_evidence_binders((tvs, tsub, rsub))
    T.TyEvidence(mid, subst_tv_ty_list_ctx((templates, tsub, rsub, args)), tvs, subst_tv_ty_ctx((templates, inner_tsub, inner_rsub, body)))
}

pub subst_tv_ty_list : (List<(ID.TypeVariableId, T.Ty)>, List<(ID.TypeVariableId, T.EffectTailTy)>, List<T.Ty>) -> List<T.Ty>
subst_tv_ty_list (tsub, rsub, xs) = subst_tv_ty_list_ctx((Nil, tsub, rsub, xs))

pub subst_tv_ty_list_with_support : (Subst, List<(ID.TypeVariableId, T.Ty)>, List<(ID.TypeVariableId, T.EffectTailTy)>, List<T.Ty>) -> List<T.Ty>
subst_tv_ty_list_with_support (sub, tsub, rsub, xs) = {
    let Subst(_, _, templates, _) = sub
    subst_tv_ty_list_ctx((templates, tsub, rsub, xs))
}

subst_tv_ty_list_ctx : (List<SupportTemplate>, List<(ID.TypeVariableId, T.Ty)>, List<(ID.TypeVariableId, T.EffectTailTy)>, List<T.Ty>) -> List<T.Ty>
subst_tv_ty_list_ctx (templates, tsub, rsub, xs) = match xs {
    Nil => Nil
    Cons(x, rest) => Cons(subst_tv_ty_ctx((templates, tsub, rsub, x)), subst_tv_ty_list_ctx((templates, tsub, rsub, rest)))
}

subst_tv_eff_list : (List<SupportTemplate>, List<(ID.TypeVariableId, T.Ty)>, List<(ID.TypeVariableId, T.EffectTailTy)>, List<T.EffectInstanceTy>) -> List<T.EffectInstanceTy>
subst_tv_eff_list (templates, tsub, rsub, xs) = match xs {
    Nil => Nil
    Cons(inst, rest) => {
        let T.EffectInstanceTy(eid, args) = inst
        Cons(T.EffectInstanceTy(eid, subst_tv_ty_list_ctx((templates, tsub, rsub, args))), subst_tv_eff_list((templates, tsub, rsub, rest)))
    }
}

subst_tv_row : (List<SupportTemplate>, List<(ID.TypeVariableId, T.Ty)>, List<(ID.TypeVariableId, T.EffectTailTy)>, T.EffectRowTy) -> T.EffectRowTy
subst_tv_row (templates, tsub, rsub, row) = {
    let T.EffectRowTy(insts, tail) = row
    let insts2 = subst_tv_eff_list((templates, tsub, rsub, insts))
    let tail2 = match tail {
        None => None
        Some(t) => Some(subst_tv_tail((rsub, t)))
    }
    T.EffectRowTy(insts2, tail2)
}

subst_tv_tail : (List<(ID.TypeVariableId, T.EffectTailTy)>, T.EffectTailTy) -> T.EffectTailTy
subst_tv_tail (rsub, t) = match t {
    T.TailMeta(id) => T.TailMeta(id)
    T.TailRigid(tv) => match lookup_row_tv_sub((tv, rsub)) {
        None => T.TailRigid(tv)
        Some(rep) => rep
    }
}

pub subst_tv_constraints : (List<(ID.TypeVariableId, T.Ty)>, List<(ID.TypeVariableId, T.EffectTailTy)>, List<T.ConstraintTy>) -> List<T.ConstraintTy>
subst_tv_constraints (tsub, rsub, cs) = match cs {
    Nil => Nil
    Cons(c, rest) => {
        let T.ConstraintTy(iid, args, sp) = c
        Cons(T.ConstraintTy(iid, subst_tv_ty_list((tsub, rsub, args)), sp), subst_tv_constraints((tsub, rsub, rest)))
    }
}

pub build_inst_maps : (List<ID.TypeVarRecord>, Int, List<(ID.TypeVariableId, T.Ty)>, List<(ID.TypeVariableId, T.EffectTailTy)>) -> (List<(ID.TypeVariableId, T.Ty)>, List<(ID.TypeVariableId, T.EffectTailTy)>, Int)
build_inst_maps (tvs, next_m, tsub, rsub) = match tvs {
    Nil => (tsub, rsub, next_m)
    Cons(tvrec, rest) => {
        let ID.TypeVarRecord(tv, _, kind, _) = tvrec
        match kind {
            ID.RKindEffectRow => build_inst_maps((rest, I.add((next_m, 1)), tsub, Cons((tv, T.TailMeta(next_m)), rsub)))
            _ => build_inst_maps((rest, I.add((next_m, 1)), Cons((tv, T.TyMeta(next_m)), tsub), rsub))
        }
    }
}

pub instantiate_scheme : (T.Scheme, Int) -> (T.Ty, List<T.ConstraintTy>, Int)
instantiate_scheme (sch, next_m) = {
    let T.Scheme(tvs, cs, body) = sch
    let (tsub, rsub, next_m2) = build_inst_maps((tvs, next_m, Nil, Nil))
    let body2 = subst_tv_ty((tsub, rsub, form_scheme_authority((tvs, cs, body))))
    let cs2 = subst_tv_constraints((tsub, rsub, cs))
    (body2, cs2, next_m2)
}

// Derive the apartness premise from symbolic names before any instantiation.
// A pair is retained by substitution even when its endpoints subsequently alias.

scope_formals : List<ID.TypeVarRecord> -> List<Q.SupportAtom>
scope_formals params = match params {
    Nil => Nil
    Cons(param, rest) => {
        let ID.TypeVarRecord(tv, _, kind, _) = param
        match kind {
            ID.RKindScope => Cons(Q.SupScope(Q.ScopeVar(tv)), scope_formals(rest))
            _ => scope_formals(rest)
        }
    }
}

scope_names : (List<Q.SupportAtom>, T.Ty) -> List<Q.SupportAtom>
scope_names (known, ty) = match ty {
    T.TyVar(tv) => {
        let atom = Q.SupScope(Q.ScopeVar(tv))
        match Q.support_contains((atom, known)) {
            true => Cons(atom, Nil)
            false => Nil
        }
    }
    T.TyNominal(id, args) => {
        let ID.NominalId(_, _, local) = id
        let names = scope_names_list((known, args))
        match local {
            true => Q.support_union((Cons(Q.SupScope(Q.ScopeNominal(id)), Nil), names))
            false => names
        }
    }
    T.TyApp(head, args) => scope_names_list((known, Cons(head, args)))
    T.TyTuple(items) => scope_names_list((known, items))
    T.TyQualified(inner, _, support) => Q.support_union((scope_names((known, inner)), support))
    T.TyFun(dom, cod, row, auth) => Q.support_union((scope_names_list((known, Cons(dom, Cons(cod, Nil)))), Q.support_union((scope_row_names((known, row)), scope_authority_names(auth)))))
    T.TyEvidence(_, args, locals, body) => scope_names_list((Q.support_union((scope_formals(locals), known)), Cons(body, args)))
    _ => Nil
}

scope_names_list : (List<Q.SupportAtom>, List<T.Ty>) -> List<Q.SupportAtom>
scope_names_list (known, tys) = match tys {
    Nil => Nil
    Cons(ty, rest) => Q.support_union((scope_names((known, ty)), scope_names_list((known, rest))))
}

scope_row_names : (List<Q.SupportAtom>, T.EffectRowTy) -> List<Q.SupportAtom>
scope_row_names (known, T.EffectRowTy(instances, _)) = scope_instance_names((known, instances))

scope_instance_names : (List<Q.SupportAtom>, List<T.EffectInstanceTy>) -> List<Q.SupportAtom>
scope_instance_names (known, instances) = match instances {
    Nil => Nil
    Cons(inst, rest) => {
        let T.EffectInstanceTy(_, args) = inst
        Q.support_union((scope_names_list((known, args)), scope_instance_names((known, rest))))
    }
}

scope_authority_names : Q.AuthorityContract -> List<Q.SupportAtom>
scope_authority_names (Q.AuthorityContract(steps, pairs)) = Q.support_union((step_scope_names(steps), pair_scope_names(pairs)))

step_scope_names : List<Q.AuthorityStep> -> List<Q.SupportAtom>
step_scope_names steps = match steps {
    Nil => Nil
    Cons(Q.AuthorityStep(scope, _, _), rest) => Cons(Q.SupScope(scope), step_scope_names(rest))
}

pair_scope_names : List<(Q.ScopeAtom, Q.ScopeAtom)> -> List<Q.SupportAtom>
pair_scope_names pairs = match pairs {
    Nil => Nil
    Cons((a, b), rest) => Cons(Q.SupScope(a), Cons(Q.SupScope(b), pair_scope_names(rest)))
}

add_apart_pair : ((Q.ScopeAtom, Q.ScopeAtom), List<(Q.ScopeAtom, Q.ScopeAtom)>) -> List<(Q.ScopeAtom, Q.ScopeAtom)>
add_apart_pair (pair, acc) = match Q.scope_atom_equal(pair) {
    true => acc
    false => match Q.apart_in_list((pair, acc)) {
        true => acc
        false => Cons(pair, acc)
    }
}

add_apart_pairs : (Q.ScopeAtom, List<Q.SupportAtom>, List<(Q.ScopeAtom, Q.ScopeAtom)>) -> List<(Q.ScopeAtom, Q.ScopeAtom)>
add_apart_pairs (scope, names, acc) = match names {
    Nil => acc
    Cons(atom, rest) => match atom {
        Q.SupScope(other) => add_apart_pairs((scope, rest, add_apart_pair(((scope, other), acc))))
        _ => add_apart_pairs((scope, rest, acc))
    }
}

form_apart_pairs : (List<Q.AuthorityStep>, List<Q.SupportAtom>, List<(Q.ScopeAtom, Q.ScopeAtom)>) -> List<(Q.ScopeAtom, Q.ScopeAtom)>
form_apart_pairs (steps, names, acc) = match steps {
    Nil => acc
    Cons(Q.AuthorityStep(scope, before, after), rest) => {
        let next = match Q.phase_equal((before, after)) {
            true => acc
            false => add_apart_pairs((scope, names, acc))
        }
        form_apart_pairs((rest, names, next))
    }
}

form_authority : (List<Q.SupportAtom>, T.Ty, Q.AuthorityContract) -> Q.AuthorityContract
form_authority (known, ty, auth) = {
    let Q.AuthorityContract(steps, pairs) = auth
    match steps {
        Nil => auth
        Cons(_, _) => {
            let names = scope_names((known, ty))
            Q.AuthorityContract(steps, form_apart_pairs((steps, names, pairs)))
        }
    }
}

// Keep enclosing closure support visible when forming a callable premise.
form_authority_nested : (List<Q.SupportAtom>, List<Q.SupportAtom>, T.Ty) -> T.Ty
form_authority_nested (known, enclosing, ty) = match ty {
    T.TyQualified(inner, usage, support) => T.TyQualified(form_authority_nested((known, Q.support_union((enclosing, support)), inner)), usage, support)
    T.TyFun(dom, cod, row, auth) => {
        let d = form_authority_nested((known, Nil, dom))
        let c = form_authority_nested((known, Nil, cod))
        let complete = T.mk_qualified((T.TyFun(d, c, row, auth), Q.UUnrestricted, enclosing))
        T.TyFun(d, c, row, form_authority((known, complete, auth)))
    }
    T.TyNominal(id, args) => T.TyNominal(id, form_authority_list((known, args)))
    T.TyTuple(items) => T.TyTuple(form_authority_list((known, items)))
    T.TyApp(head, args) => T.TyApp(form_authority_nested((known, Nil, head)), form_authority_list((known, args)))
    T.TyEvidence(mid, args, locals, body) => T.TyEvidence(mid, form_authority_list((known, args)), locals, form_authority_nested((Q.support_union((known, scope_formals(locals))), Nil, body)))
    _ => ty
}

form_authority_list : (List<Q.SupportAtom>, List<T.Ty>) -> List<T.Ty>
form_authority_list (known, tys) = match tys {
    Nil => Nil
    Cons(ty, rest) => Cons(form_authority_nested((known, Nil, ty)), form_authority_list((known, rest)))
}

pub form_authority_type : (List<ID.TypeVarRecord>, T.Ty) -> T.Ty
form_authority_type (params, ty) = form_authority_nested((scope_formals(params), Nil, ty))

constraint_scope_names : (List<Q.SupportAtom>, List<T.ConstraintTy>) -> List<Q.SupportAtom>
constraint_scope_names (known, constraints) = match constraints {
    Nil => Nil
    Cons(req, rest) => {
        let T.ConstraintTy(_, args, _) = req
        Q.support_union((scope_names_list((known, args)), constraint_scope_names((known, rest))))
    }
}

pub form_scheme_authority : (List<ID.TypeVarRecord>, List<T.ConstraintTy>, T.Ty) -> T.Ty
form_scheme_authority (params, constraints, ty) = {
    let known = scope_formals(params)
    form_authority_nested((known, constraint_scope_names((known, constraints)), ty))
}

// --- Conversion from ResolvedType to semantic Ty ---

pub resolved_to_ty : R.ResolvedType -> T.Ty
resolved_to_ty rty = form_authority_type((Nil, resolved_to_ty_raw(rty)))

resolved_to_ty_raw : R.ResolvedType -> T.Ty
resolved_to_ty_raw rty = match rty {
    R.RTypeHead(href, _) => resolved_head_to_ty((href, Nil))
    R.RTypeApp(f, arg, _) => {
        let (head_opt, args) = collect_app_args((f, Cons(resolved_to_ty_raw(arg), Nil)))
        match head_opt {
            None => T.TyError
            Some(href) => resolved_head_to_ty((href, args))
        }
    }
    R.RTypeTuple(elems, _) => T.TyTuple(resolved_list_to_ty(elems))
    R.RTypeFunction(dom, cod, eff_opt, _) => {
        let eff = match eff_opt {
            None => T.pure_row ()
            Some(r) => resolved_row_to_ty(r)
        }
        T.TyFun(resolved_to_ty_raw(dom), resolved_to_ty_raw(cod), eff, Q.empty_authority ())
    }
    R.RTypeQualified(_, body, _) => resolved_to_ty_raw(body)
    R.RTypeUsage(usage, body, _) => T.mk_qualified((resolved_to_ty_raw(body), Q.usage_from_ast(usage), Nil))
    R.RTypeSupport(bounds, body, _) => T.mk_qualified((resolved_to_ty_raw(body), Q.UUnrestricted, resolved_bounds_to_atoms(bounds)))
    R.RTypeAuthority(steps, body, _) => attach_authority((resolved_steps_to_contract(steps), resolved_to_ty_raw(body)))
    R.RTypeTrace(t, _) => canonical_trace(resolved_trace_atoms(t))
    R.RTypeDimension(t, _) => canonical_dimension(dimension_merge((resolved_dimension_atoms(t), 1, Nil)))
}

resolved_head_to_ty : (R.ResolvedTypeRef, List<T.Ty>) -> T.Ty
resolved_head_to_ty (href, args) = match href {
    R.RefPrimitive(p, _) => T.TyPrim(p)
    R.RefNominal(nid, _) => T.TyNominal(nid, args)
    R.RefTypeVar(tv, _) => make_ty_app((T.TyVar(tv), args))
}

collect_app_args : (R.ResolvedType, List<T.Ty>) -> (Option<R.ResolvedTypeRef>, List<T.Ty>)
collect_app_args (rty, acc) = match rty {
    R.RTypeHead(href, _) => (Some(href), acc)
    R.RTypeApp(f, arg, _) => collect_app_args((f, Cons(resolved_to_ty_raw(arg), acc)))
    _ => (None, acc)
}

pub resolved_list_to_ty : List<R.ResolvedType> -> List<T.Ty>
resolved_list_to_ty xs = match xs {
    Nil => Nil
    Cons(x, rest) => Cons(resolved_to_ty(x), resolved_list_to_ty(rest))
}

resolved_eff_inst_to_ty : List<R.ResolvedEffectInstance> -> List<T.EffectInstanceTy>
resolved_eff_inst_to_ty xs = match xs {
    Nil => Nil
    Cons(inst, rest) => {
        let R.ResolvedEffectInstance(eid, args, _) = inst
        Cons(T.EffectInstanceTy(eid, resolved_list_to_ty(args)), resolved_eff_inst_to_ty(rest))
    }
}

pub resolved_row_to_ty : R.ResolvedEffectRow -> T.EffectRowTy
resolved_row_to_ty (R.ResolvedEffectRow(insts, tail_opt, _)) = {
    let tail = match tail_opt {
        None => None
        Some(tv) => Some(T.TailRigid(tv))
    }
    T.EffectRowTy(resolved_eff_inst_to_ty(insts), tail)
}

resolved_phase_to_ty : R.ResolvedScopePhase -> Q.ScopePhase
resolved_phase_to_ty p = match p {
    R.RPhaseUnissued => Q.PhaseUnissued
    R.RPhaseLive => Q.PhaseLive
    R.RPhaseClosed => Q.PhaseClosed
}

resolved_scope_ref_to_atom : R.ResolvedScopeRef -> Q.ScopeAtom
resolved_scope_ref_to_atom s = match s {
    R.RScopeNominal(nid) => Q.ScopeNominal(nid)
    R.RScopeVar(tv) => Q.ScopeVar(tv)
}

resolved_steps_to_list : List<R.ResolvedAuthorityStep> -> List<Q.AuthorityStep>
resolved_steps_to_list xs = match xs {
    Nil => Nil
    Cons(R.ResolvedAuthorityStep(s, p1, p2, _), rest) => Cons(Q.AuthorityStep(resolved_scope_ref_to_atom(s), resolved_phase_to_ty(p1), resolved_phase_to_ty(p2)), resolved_steps_to_list(rest))
}

resolved_steps_to_contract : List<R.ResolvedAuthorityStep> -> Q.AuthorityContract
resolved_steps_to_contract steps = Q.AuthorityContract(resolved_steps_to_list(steps), Nil)

attach_authority : (Q.AuthorityContract, T.Ty) -> T.Ty
attach_authority (auth, ty) = match ty {
    T.TyFun(dom, cod, eff, _) => T.TyFun(dom, cod, eff, auth)
    T.TyQualified(inner, u, s) => T.TyQualified(attach_authority((auth, inner)), u, s)
    other => other
}

resolved_bound_to_atom : R.ResolvedSupportBound -> Q.SupportAtom
resolved_bound_to_atom b = match b {
    R.RSupportScope(nid, _) => Q.SupScope(Q.ScopeNominal(nid))
    R.RSupportScopeVar(tv, _) => Q.SupScope(Q.ScopeVar(tv))
    R.RSupportProjection(tv, _) => Q.SupTypeParam(tv)
}

resolved_bounds_to_atoms : List<R.ResolvedSupportBound> -> List<Q.SupportAtom>
resolved_bounds_to_atoms xs = match xs {
    Nil => Nil
    Cons(x, rest) => Cons(resolved_bound_to_atom(x), resolved_bounds_to_atoms(rest))
}

pub resolved_iface_to_constraint : R.ResolvedInterfaceApp -> T.ConstraintTy
resolved_iface_to_constraint (R.ResolvedInterfaceApp(iid, args, sp)) = T.ConstraintTy(iid, resolved_list_to_ty(args), sp)

pub resolved_ifaces_to_constraints : List<R.ResolvedInterfaceApp> -> List<T.ConstraintTy>
resolved_ifaces_to_constraints xs = match xs {
    Nil => Nil
    Cons(x, rest) => Cons(resolved_iface_to_constraint(x), resolved_ifaces_to_constraints(rest))
}

/// A written bound must contain the retained support intrinsic to its underlying value.
pub valid_support_bound : (Subst, T.Ty, List<Q.SupportAtom>) -> Bool
valid_support_bound (sub, inner, bound) = Q.support_subset((retained_support((sub, inner)), apply_subst_support((sub, bound))))

pub valid_resolved_support : (Subst, R.ResolvedType) -> Bool
valid_resolved_support (sub, ty) = match ty {
    R.RTypeSupport(bounds, body, _) => match valid_support_bound((sub, resolved_to_ty(body), resolved_bounds_to_atoms(bounds))) {
        false => false
        true => valid_resolved_support((sub, body))
    }
    R.RTypeUsage(_, body, _) => valid_resolved_support((sub, body))
    R.RTypeAuthority(_, body, _) => valid_resolved_support((sub, body))
    R.RTypeApp(head, arg, _) => valid_resolved_support_list((sub, Cons(head, Cons(arg, Nil))))
    R.RTypeTuple(items, _) => valid_resolved_support_list((sub, items))
    R.RTypeFunction(dom, cod, row, _) => match valid_resolved_support_list((sub, Cons(dom, Cons(cod, Nil)))) {
        false => false
        true => match row {
            None => true
            Some(value) => valid_resolved_support_row((sub, value))
        }
    }
    R.RTypeQualified(constraints, body, _) => match valid_resolved_support((sub, body)) {
        false => false
        true => valid_resolved_support_constraints((sub, constraints))
    }
    _ => true
}

pub valid_resolved_support_list : (Subst, List<R.ResolvedType>) -> Bool
valid_resolved_support_list (sub, types) = match types {
    Nil => true
    Cons(ty, rest) => match valid_resolved_support((sub, ty)) {
        true => valid_resolved_support_list((sub, rest))
        false => false
    }
}

valid_resolved_support_row : (Subst, R.ResolvedEffectRow) -> Bool
valid_resolved_support_row (sub, row) = {
    let R.ResolvedEffectRow(instances, _, _) = row
    valid_resolved_support_effects((sub, instances))
}

valid_resolved_support_effects : (Subst, List<R.ResolvedEffectInstance>) -> Bool
valid_resolved_support_effects (sub, instances) = match instances {
    Nil => true
    Cons(inst, rest) => {
        let R.ResolvedEffectInstance(_, args, _) = inst
        match valid_resolved_support_list((sub, args)) {
            true => valid_resolved_support_effects((sub, rest))
            false => false
        }
    }
}

pub valid_resolved_support_constraints : (Subst, List<R.ResolvedInterfaceApp>) -> Bool
valid_resolved_support_constraints (sub, constraints) = match constraints {
    Nil => true
    Cons(req, rest) => {
        let R.ResolvedInterfaceApp(_, args, _) = req
        match valid_resolved_support_list((sub, args)) {
            true => valid_resolved_support_constraints((sub, rest))
            false => false
        }
    }
}

/// Extracts top-level qualified interface constraints and underlying body type from a `ResolvedType`.
pub split_resolved_qualified : R.ResolvedType -> (List<T.ConstraintTy>, T.Ty)
split_resolved_qualified rty = match rty {
    R.RTypeQualified(cs, body, _) => (resolved_ifaces_to_constraints(cs), resolved_to_ty(body))
    _ => (Nil, resolved_to_ty(rty))
}
