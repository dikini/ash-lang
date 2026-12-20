//! Resolver scope tables, import installation, route ranking, and namespace lookups.
import @builtin.integer as I
import @builtin.string as S
import @std.core.option (Option, None, Some)
import @std.core.ord (Ordering, Lt, Gt, compare_int)
import @std.data.list (List, Nil, Cons, length, reverse)
import @stage1.source (ByteSpan)
import @stage1.surface.ast as A
import @stage1.expand.syntax_env as SE
import @stage1.module.header (CanonicalModulePath, PathOutcome, PathOk, PathErr, AshPreludeModule, canonical_path_equal, canonicalize_module_path)
import @stage1.resolve.ids as ID
import @stage1.resolve.resolved as R

/// Target bound in the shared uppercase type/interface/effect/type-var namespace.
pub type TypeTarget =
    TNominal(ID.NominalId, ID.ResolvedKind)
    | TInterface(ID.InterfaceId, List<ID.ResolvedKind>)
    | TEffect(ID.EffectId, List<ID.ResolvedKind>)
    | TTypeVar(ID.TypeVariableId, ID.ResolvedKind)
    | TLaw(ID.LawId)

/// Target bound in the expression term namespace (globals, locals, methods, constructors).
pub type TermTarget =
    VLocal(ID.BinderId)
    | VGlobal(ID.BinderId)
    | VConstructor(ID.ConstructorId)
    | VMethod(ID.MethodId)

pub type AliasEntry = AliasEntry(String, ID.ModuleSummary, ByteSpan)
pub type TypeEntry = TypeEntry(String, TypeTarget, ByteSpan, Bool, A.SyntaxContext)
pub type TermEntry = TermEntry(String, TermTarget, R.ImportProvenance, ByteSpan, Bool, A.SyntaxContext)
pub type SyntaxEntry = SyntaxEntry(String, ByteSpan)

/// Predeclared and imported names authenticated by the defining module.
pub opaque type DefinitionView = DefinitionView(ID.ModuleId, List<AliasEntry>, List<TypeEntry>, List<TermEntry>)

pub definition_view : ResolveEnv -> DefinitionView
definition_view (ResolveEnv(m, al, ty, tm, _, _, _, _, _, _, _, _, _)) = DefinitionView(m, al, ty, tm)

pub with_definition_views : (ResolveEnv, List<DefinitionView>) -> ResolveEnv
with_definition_views (ResolveEnv(m, al, ty, tm, sy, ei, pi, tvs, nt, nb, diags, _, index_work), views) = ResolveEnv(m, al, ty, tm, sy, ei, pi, tvs, nt, nb, diags, views, index_work)

find_definition_view : (List<DefinitionView>, Int) -> Option<DefinitionView>
find_definition_view (views, owner) = match views {
    Nil => None
    Cons(view, rest) => {
        let DefinitionView(ID.ModuleId(mid), _, _, _) = view
        match I.equal((mid, owner)) {
            true => Some(view)
            false => find_definition_view((rest, owner))
        }
    }
}

same_context : (A.SyntaxContext, A.SyntaxContext) -> Bool
same_context pair = A.same_syntax_context(pair)

pub same_name : (A.SpannedName, A.SpannedName) -> Bool
same_name (left, right) = {
    let A.SpannedName(name, _, context) = left
    let A.SpannedName(other_name, _, other_context) = right
    match S.equal((name, other_name)) {
        true => same_context((context, other_context))
        false => false
    }
}

/// Resolver environment holding file-wide namespaces, local scopes, routes, counters, and diagnostics.
pub type ResolveEnv = ResolveEnv(ID.ModuleId, List<AliasEntry>, List<TypeEntry>, List<TermEntry>, List<SyntaxEntry>, List<ID.ImplFact>, List<ID.ImplFact>, List<ID.TypeVarRecord>, Int, Int, List<R.ResolveDiagnostic>, List<DefinitionView>, Int)

/// Creates an empty resolver environment for `mod_id`.
pub empty_env : ID.ModuleId -> ResolveEnv
empty_env mod_id = ResolveEnv(mod_id, Nil, Nil, Nil, Nil, Nil, Nil, Nil, 1, 1, Nil, Nil, 0)

pub add_diag : (ResolveEnv, R.ResolveDiagnostic) -> ResolveEnv
add_diag (ResolveEnv(m, al, ty, tm, sy, ei, pi, tvs, nt, nb, diags, views, index_work), d) = ResolveEnv(m, al, ty, tm, sy, ei, pi, tvs, nt, nb, Cons(d, diags), views, index_work)

/// Debit before canonicalizing a resolved index; reject on budget exhaustion.
pub charge_index_work : (ResolveEnv, Int, ByteSpan) -> (ResolveEnv, Bool)
charge_index_work (env, amount, sp) = {
    let ResolveEnv(m, al, ty, tm, sy, ei, pi, tvs, nt, nb, diags, views, used) = env
    let next = I.add((used, amount))
    match compare_int((next, 262144)) {
        Gt => (add_diag((env, R.ResolveDiagnostic("internal.resource.type-work", sp, Nil, "Algebraic index structural work limit exceeded"))), false)
        _ => (ResolveEnv(m, al, ty, tm, sy, ei, pi, tvs, nt, nb, diags, views, next), true)
    }
}

pub env_diags : ResolveEnv -> List<R.ResolveDiagnostic>
env_diags (ResolveEnv(_, _, _, _, _, _, _, _, _, _, diags, _, _)) = reverse(diags)

pub env_effective_impls : ResolveEnv -> List<ID.ImplFact>
env_effective_impls (ResolveEnv(_, _, _, _, _, ei, _, _, _, _, _, _, _)) = ei

pub env_public_impls : ResolveEnv -> List<ID.ImplFact>
env_public_impls (ResolveEnv(_, _, _, _, _, _, pi, _, _, _, _, _, _)) = pi

pub env_type_vars : ResolveEnv -> List<ID.TypeVarRecord>
env_type_vars (ResolveEnv(_, _, _, _, _, _, _, tvs, _, _, _, _, _)) = reverse(tvs)

pub env_module_id : ResolveEnv -> ID.ModuleId
env_module_id (ResolveEnv(m, _, _, _, _, _, _, _, _, _, _, _, _)) = m

/// Allocates the next `TypeVariableId` in module-wide declaration/encounter order.
pub alloc_type_var : (ResolveEnv, String, ID.ResolvedKind, ByteSpan) -> (ID.TypeVarRecord, ResolveEnv)
alloc_type_var (ResolveEnv(m, al, ty, tm, sy, ei, pi, tvs, nt, nb, diags, views, index_work), name, kind, sp) = {
    let tv_rec = ID.TypeVarRecord(ID.TypeVariableId(m, nt), name, kind, sp)
    (tv_rec, ResolveEnv(m, al, ty, tm, sy, ei, pi, Cons(tv_rec, tvs), I.add((nt, 1)), nb, diags, views, index_work))
}

/// Allocates the next fresh `BinderId` in this module.
pub alloc_binder : ResolveEnv -> (ID.BinderId, ResolveEnv)
alloc_binder (ResolveEnv(m, al, ty, tm, sy, ei, pi, tvs, nt, nb, diags, views, index_work)) = (ID.BinderId(m, nb), ResolveEnv(m, al, ty, tm, sy, ei, pi, tvs, nt, I.add((nb, 1)), diags, views, index_work))

/// Pushes a lexical type binding in its own context.
pub push_named_type : (ResolveEnv, A.SpannedName, TypeTarget) -> ResolveEnv
push_named_type (env, sn, target) = {
    let A.SpannedName(name, sp, context) = sn
    push_type_entry((env, TypeEntry(name, target, sp, false, context)))
}

/// Pushes a lexical term binding (shadows outer bindings without file-wide conflict checks).
pub push_named_term : (ResolveEnv, A.SpannedName, TermTarget) -> ResolveEnv
push_named_term (env, sn, target) = {
    let A.SpannedName(name, sp, context) = sn
    let checked = check_written_term_name((env, sn))
    push_term_entry((checked, TermEntry(name, target, R.LocalOrigin, sp, false, context)))
}

/// Restores type and term scope snapshots while keeping allocated IDs and diagnostics.
pub restore_scopes : (ResolveEnv, List<TypeEntry>, List<TermEntry>) -> ResolveEnv
restore_scopes (ResolveEnv(m, al, _, _, sy, ei, pi, tvs, nt, nb, diags, views, index_work), ty, tm) = ResolveEnv(m, al, ty, tm, sy, ei, pi, tvs, nt, nb, diags, views, index_work)

pub snapshot_types : ResolveEnv -> List<TypeEntry>
snapshot_types (ResolveEnv(_, _, ty, _, _, _, _, _, _, _, _, _, _)) = ty

pub snapshot_terms : ResolveEnv -> List<TermEntry>
snapshot_terms (ResolveEnv(_, _, _, tm, _, _, _, _, _, _, _, _, _)) = tm

/// Publishes a module name and retains its exact identity for introduced uses.
pub define_named_module_type : (ResolveEnv, A.SpannedName, TypeTarget) -> ResolveEnv
define_named_module_type (env, sn, target) = {
    let A.SpannedName(name, sp, context) = sn
    let ordinary = define_module_type((env, name, target, sp, false))
    match context {
        A.SourceContext => ordinary
        A.CallerContext(_) => ordinary
        _ => push_named_type((ordinary, sn, target))
    }
}

pub define_named_module_term : (ResolveEnv, A.SpannedName, TermTarget) -> ResolveEnv
define_named_module_term (env, sn, target) = {
    let A.SpannedName(name, sp, context) = sn
    let checked = check_written_term_name((env, sn))
    let ordinary = define_module_term((checked, name, target, R.LocalOrigin, sp, false))
    match context {
        A.SourceContext => ordinary
        A.CallerContext(_) => ordinary
        _ => push_named_term((ordinary, sn, target))
    }
}

/// Installs a module-level type/interface/effect binding, enforcing duplicate and import-conflict rules.
pub define_module_type : (ResolveEnv, String, TypeTarget, ByteSpan, Bool) -> ResolveEnv
define_module_type (env, name, target, sp, is_imported) = match lookup_alias((env, name)) {
    Some(AliasEntry(_, _, prev_sp)) => add_diag((env, R.ResolveDiagnostic("resolve.import-conflict", sp, Cons(prev_sp, Nil), name)))
    None => match lookup_type((env, name)) {
        Some(TypeEntry(_, _, prev_sp, prev_imp, _)) => {
            let reason = match either_bool((is_imported, prev_imp)) {
                true => "resolve.import-conflict"
                false => "resolve.duplicate-type"
            }
            add_diag((env, R.ResolveDiagnostic(reason, sp, Cons(prev_sp, Nil), name)))
        }
        None => push_type_entry((env, TypeEntry(name, target, sp, is_imported, A.SourceContext)))
    }
}

/// Installs a module-level term/method/constructor binding, enforcing duplicate, syntax-reservation, and import-conflict rules.
pub define_module_term : (ResolveEnv, String, TermTarget, R.ImportProvenance, ByteSpan, Bool) -> ResolveEnv
define_module_term (env, name, target, prov, sp, is_imported) = {
    let checked = match is_imported {
        true => check_written_term_name((env, A.SpannedName(name, sp, A.SourceContext)))
        false => env
    }
    match lookup_alias((checked, name)) {
        Some(AliasEntry(_, _, prev_sp)) => add_diag((checked, R.ResolveDiagnostic("resolve.import-conflict", sp, Cons(prev_sp, Nil), name)))
        None => define_module_term_after_alias((checked, name, target, prov, sp, is_imported))
    }
}

define_module_term_after_alias : (ResolveEnv, String, TermTarget, R.ImportProvenance, ByteSpan, Bool) -> ResolveEnv
define_module_term_after_alias (env, name, target, prov, sp, is_imported) = match lookup_term((env, name)) {
    Some(TermEntry(_, _, _, prev_sp, prev_imp, _)) => {
        let reason = match either_bool((is_imported, prev_imp)) {
            true => "resolve.import-conflict"
            false => "resolve.duplicate-global"
        }
        add_diag((env, R.ResolveDiagnostic(reason, sp, Cons(prev_sp, Nil), name)))
    }
    None => push_term_entry((env, TermEntry(name, target, prov, sp, is_imported, A.SourceContext)))
}

push_type_entry : (ResolveEnv, TypeEntry) -> ResolveEnv
push_type_entry (ResolveEnv(m, al, ty, tm, sy, ei, pi, tvs, nt, nb, diags, views, index_work), e) = ResolveEnv(m, al, Cons(e, ty), tm, sy, ei, pi, tvs, nt, nb, diags, views, index_work)

push_term_entry : (ResolveEnv, TermEntry) -> ResolveEnv
push_term_entry (ResolveEnv(m, al, ty, tm, sy, ei, pi, tvs, nt, nb, diags, views, index_work), e) = ResolveEnv(m, al, ty, Cons(e, tm), sy, ei, pi, tvs, nt, nb, diags, views, index_work)

push_alias_entry : (ResolveEnv, AliasEntry) -> ResolveEnv
push_alias_entry (ResolveEnv(m, al, ty, tm, sy, ei, pi, tvs, nt, nb, diags, views, index_work), e) = ResolveEnv(m, Cons(e, al), ty, tm, sy, ei, pi, tvs, nt, nb, diags, views, index_work)

push_syntax_entry : (ResolveEnv, SyntaxEntry) -> ResolveEnv
push_syntax_entry (ResolveEnv(m, al, ty, tm, sy, ei, pi, tvs, nt, nb, diags, views, index_work), e) = ResolveEnv(m, al, ty, tm, Cons(e, sy), ei, pi, tvs, nt, nb, diags, views, index_work)

/// Installs the reservation set from admitted matcher selections.
pub with_matcher_reservations : (ResolveEnv, SE.MatcherEnv) -> ResolveEnv
with_matcher_reservations (env, matcher) = {
    let SE.MatcherEnv(entries, _) = matcher
    install_matcher_reservations((env, entries))
}

install_matcher_reservations : (ResolveEnv, List<SE.SelectedSyntax>) -> ResolveEnv
install_matcher_reservations (env, entries) = match entries {
    Nil => env
    Cons(selected, rest) => {
        let SE.SelectedSyntax(export, name, span, _) = selected
        let SE.SyntaxExport(_, _, style, _, _, _, _) = export
        let next = match SE.is_infix_style(style) {
            true => env
            false => push_syntax_entry((env, SyntaxEntry(name, span)))
        }
        install_matcher_reservations((next, rest))
    }
}

/// A constructed caller-context name shares caller scope but is not source-written.
pub written_term_conflict : (ResolveEnv, A.SpannedName) -> Option<R.ResolveDiagnostic>
written_term_conflict (env, sn) = {
    let A.SpannedName(name, span, context) = sn
    match context {
        A.SourceContext => match lookup_syntax((env, name)) {
            Some(SyntaxEntry(_, previous)) => Some(R.ResolveDiagnostic("resolve.import-conflict", span, Cons(previous, Nil), name))
            None => None
        }
        _ => None
    }
}

check_written_term_name : (ResolveEnv, A.SpannedName) -> ResolveEnv
check_written_term_name (env, sn) = match written_term_conflict((env, sn)) {
    Some(diag) => add_diag((env, diag))
    None => env
}

// --- Lookups ---

pub lookup_alias : (ResolveEnv, String) -> Option<AliasEntry>
lookup_alias (ResolveEnv(_, al, _, _, _, _, _, _, _, _, _, _, _), name) = find_alias((al, name))

pub add_named_diag : (ResolveEnv, String, A.SpannedName, List<ByteSpan>, String) -> ResolveEnv
add_named_diag (env, reason, name, related, msg) = add_diag((env, R.diag_for_name((reason, name, related, msg))))

pub lookup_named_alias : (ResolveEnv, A.SpannedName) -> Option<AliasEntry>
lookup_named_alias (env, sn) = {
    let ResolveEnv(_, aliases, _, _, _, _, _, _, _, _, _, views, _) = env
    let A.SpannedName(name, _, context) = sn
    match context {
        A.SourceContext => find_alias((aliases, name))
        A.CallerContext(_) => find_alias((aliases, name))
        A.DefinitionContext(owner, _, _) => match find_definition_view((views, owner)) {
            Some(DefinitionView(_, definition_aliases, _, _)) => find_alias((definition_aliases, name))
            None => None
        }
        A.FreshContext(_, _) => None
    }
}

find_alias : (List<AliasEntry>, String) -> Option<AliasEntry>
find_alias (al, name) = match al {
    Nil => None
    Cons(e, rest) => {
        let AliasEntry(n, _, _) = e
        match S.equal((n, name)) {
            true => Some(e)
            false => find_alias((rest, name))
        }
    }
}

pub lookup_type : (ResolveEnv, String) -> Option<TypeEntry>
lookup_type (ResolveEnv(_, _, ty, _, _, _, _, _, _, _, _, _, _), name) = find_type((ty, name, A.SourceContext))

pub lookup_named_type : (ResolveEnv, A.SpannedName) -> Option<TypeEntry>
lookup_named_type (env, sn) = {
    let ResolveEnv(_, _, ty, _, _, _, _, _, _, _, _, views, _) = env
    let A.SpannedName(name, _, context) = sn
    match find_type((ty, name, context)) {
        Some(entry) => Some(entry)
        None => match context {
            A.DefinitionContext(owner, _, _) => match find_definition_view((views, owner)) {
                Some(DefinitionView(_, _, declaration_types, _)) => find_type((declaration_types, name, A.SourceContext))
                None => None
            }
            _ => None
        }
    }
}

find_type : (List<TypeEntry>, String, A.SyntaxContext) -> Option<TypeEntry>
find_type (ty, name, context) = match ty {
    Nil => None
    Cons(e, rest) => {
        let TypeEntry(n, _, _, _, bound_context) = e
        match S.equal((n, name)) {
            true => match same_context((context, bound_context)) {
                true => Some(e)
                false => find_type((rest, name, context))
            }
            false => find_type((rest, name, context))
        }
    }
}

pub lookup_term : (ResolveEnv, String) -> Option<TermEntry>
lookup_term (ResolveEnv(_, _, _, tm, _, _, _, _, _, _, _, _, _), name) = find_term((tm, name, A.SourceContext))

pub lookup_named_term : (ResolveEnv, A.SpannedName) -> Option<TermEntry>
lookup_named_term (env, sn) = {
    let ResolveEnv(_, _, _, tm, _, _, _, _, _, _, _, views, _) = env
    let A.SpannedName(name, _, context) = sn
    match find_term((tm, name, context)) {
        Some(entry) => Some(entry)
        None => match context {
            A.DefinitionContext(owner, _, _) => match find_definition_view((views, owner)) {
                Some(DefinitionView(_, _, _, declaration_terms)) => find_term((declaration_terms, name, A.SourceContext))
                None => None
            }
            _ => None
        }
    }
}

find_term : (List<TermEntry>, String, A.SyntaxContext) -> Option<TermEntry>
find_term (tm, name, context) = match tm {
    Nil => None
    Cons(e, rest) => {
        let TermEntry(n, _, _, _, _, bound_context) = e
        match S.equal((n, name)) {
            true => match same_context((context, bound_context)) {
                true => Some(e)
                false => find_term((rest, name, context))
            }
            false => find_term((rest, name, context))
        }
    }
}

pub lookup_syntax : (ResolveEnv, String) -> Option<SyntaxEntry>
lookup_syntax (ResolveEnv(_, _, _, _, sy, _, _, _, _, _, _, _, _), name) = find_syntax((sy, name))

find_syntax : (List<SyntaxEntry>, String) -> Option<SyntaxEntry>
find_syntax (sy, name) = match sy {
    Nil => None
    Cons(e, rest) => {
        let SyntaxEntry(n, _) = e
        match S.equal((n, name)) {
            true => Some(e)
            false => find_syntax((rest, name))
        }
    }
}

// --- Summary queries ---

pub find_summary : (List<ID.ModuleSummary>, CanonicalModulePath) -> Option<ID.ModuleSummary>
find_summary (summaries, path) = match summaries {
    Nil => match canonical_path_equal((path, ID.syntax_builtin_path ())) {
        true => Some(ID.builtin_syntax_summary ())
        false => None
    }
    Cons(s, rest) => {
        let ID.ModuleSummary(_, spath, _, _, _, _, _, _, _, _) = s
        match canonical_path_equal((spath, path)) {
            true => Some(s)
            false => find_summary((rest, path))
        }
    }
}

pub summary_find_nominal : (ID.ModuleSummary, String) -> Option<ID.NominalExport>
summary_find_nominal (ID.ModuleSummary(_, _, noms, _, _, _, _, _, _, _), name) = find_nom_exp((noms, name))

find_nom_exp : (List<ID.NominalExport>, String) -> Option<ID.NominalExport>
find_nom_exp (noms, name) = match noms {
    Nil => None
    Cons(e, rest) => {
        let ID.NominalExport(n, _, _, _, _, _, _) = e
        match S.equal((n, name)) {
            true => Some(e)
            false => find_nom_exp((rest, name))
        }
    }
}

pub summary_find_ctor : (ID.ModuleSummary, String) -> Option<ID.ConstructorExport>
summary_find_ctor (ID.ModuleSummary(_, _, _, ctors, _, _, _, _, _, _), name) = find_ctor_exp((ctors, name))

find_ctor_exp : (List<ID.ConstructorExport>, String) -> Option<ID.ConstructorExport>
find_ctor_exp (ctors, name) = match ctors {
    Nil => None
    Cons(e, rest) => {
        let ID.ConstructorExport(n, _, _, _, _) = e
        match S.equal((n, name)) {
            true => Some(e)
            false => find_ctor_exp((rest, name))
        }
    }
}

pub summary_find_law : (ID.ModuleSummary, String) -> Option<ID.LawExport>
summary_find_law (ID.ModuleSummary(_, _, _, _, _, _, _, _, laws, _), name) = find_law_exp((laws, name))

find_law_exp : (List<ID.LawExport>, String) -> Option<ID.LawExport>
find_law_exp (laws, name) = match laws {
    Nil => None
    Cons(e, rest) => {
        let ID.LawExport(w, _, _) = e
        match S.equal((w, name)) {
            true => Some(e)
            false => find_law_exp((rest, name))
        }
    }
}

pub summary_find_interface : (ID.ModuleSummary, String) -> Option<ID.InterfaceExport>
summary_find_interface (ID.ModuleSummary(_, _, _, _, ifs, _, _, _, _, _), name) = find_if_exp((ifs, name))

find_if_exp : (List<ID.InterfaceExport>, String) -> Option<ID.InterfaceExport>
find_if_exp (ifs, name) = match ifs {
    Nil => None
    Cons(e, rest) => {
        let ID.InterfaceExport(n, _, _, _, _) = e
        match S.equal((n, name)) {
            true => Some(e)
            false => find_if_exp((rest, name))
        }
    }
}

pub summary_find_method : (ID.ModuleSummary, String) -> Option<ID.MethodExport>
summary_find_method (ID.ModuleSummary(_, _, _, _, _, meths, _, _, _, _), name) = find_meth_exp((meths, name))

find_meth_exp : (List<ID.MethodExport>, String) -> Option<ID.MethodExport>
find_meth_exp (meths, name) = match meths {
    Nil => None
    Cons(e, rest) => {
        let ID.MethodExport(n, _, _, _) = e
        match S.equal((n, name)) {
            true => Some(e)
            false => find_meth_exp((rest, name))
        }
    }
}

pub summary_find_effect : (ID.ModuleSummary, String) -> Option<ID.EffectExport>
summary_find_effect (ID.ModuleSummary(_, _, _, _, _, _, effs, _, _, _), name) = find_eff_exp((effs, name))

find_eff_exp : (List<ID.EffectExport>, String) -> Option<ID.EffectExport>
find_eff_exp (effs, name) = match effs {
    Nil => None
    Cons(e, rest) => {
        let ID.EffectExport(n, _, _, _, _) = e
        match S.equal((n, name)) {
            true => Some(e)
            false => find_eff_exp((rest, name))
        }
    }
}

pub summary_find_global : (ID.ModuleSummary, String) -> Option<ID.GlobalExport>
summary_find_global (ID.ModuleSummary(_, _, _, _, _, _, _, globs, _, _), name) = find_glob_exp((globs, name))

find_glob_exp : (List<ID.GlobalExport>, String) -> Option<ID.GlobalExport>
find_glob_exp (globs, name) = match globs {
    Nil => None
    Cons(e, rest) => {
        let ID.GlobalExport(n, _, _) = e
        match S.equal((n, name)) {
            true => Some(e)
            false => find_glob_exp((rest, name))
        }
    }
}

// --- Import installation and impl route ranking ---

/// Installs implicit prelude impls (unless `no prelude`) and all written `import` / `pub import` declarations.
pub install_header_imports : (ResolveEnv, A.ModuleHeader, List<String>, List<ID.ModuleSummary>) -> ResolveEnv
install_header_imports (env, header, current_dir, summaries) = {
    let A.ModuleHeader(no_prelude, imports) = header
    let env1 = match no_prelude {
        Some(_) => env
        None => install_implicit_prelude((env, summaries))
    }
    install_imports_loop((env1, imports, current_dir, summaries, 1))
}

install_implicit_prelude : (ResolveEnv, List<ID.ModuleSummary>) -> ResolveEnv
install_implicit_prelude (env, summaries) = match find_summary((summaries, AshPreludeModule)) {
    None => env
    Some(prelude) => {
        let ID.ModuleSummary(pmid, _, _, _, _, _, _, _, _, pimpls) = prelude
        add_selected_impls((env, false, pmid, ByteSpan(0, 0), pimpls, 0, 0, 0))
    }
}

install_imports_loop : (ResolveEnv, List<A.ImportDecl>, List<String>, List<ID.ModuleSummary>, Int) -> ResolveEnv
install_imports_loop (env, imports, current_dir, summaries, imp_rank) = match imports {
    Nil => env
    Cons(imp, rest) => {
        let env1 = install_one_import((env, imp, current_dir, summaries, imp_rank))
        install_imports_loop((env1, rest, current_dir, summaries, I.add((imp_rank, 1))))
    }
}

install_one_import : (ResolveEnv, A.ImportDecl, List<String>, List<ID.ModuleSummary>, Int) -> ResolveEnv
install_one_import (env, imp, current_dir, summaries, imp_rank) = {
    let A.ImportDecl(is_pub, mp, form, imp_sp) = imp
    match canonicalize_module_path((mp, current_dir)) {
        PathErr(reason) => add_diag((env, R.ResolveDiagnostic(reason, imp_sp, Nil, "")))
        PathOk(cp) => match find_summary((summaries, cp)) {
            None => add_diag((env, R.ResolveDiagnostic("resolve.unavailable-export", imp_sp, Nil, "module")))
            Some(summary) => install_import_form((env, is_pub, summary, form, imp_sp, imp_rank))
        }
    }
}

install_import_form : (ResolveEnv, Bool, ID.ModuleSummary, A.ImportForm, ByteSpan, Int) -> ResolveEnv
install_import_form (env, is_pub, summary, form, imp_sp, imp_rank) = match form {
    A.CompleteImport(alias) => install_complete_import((env, summary, alias))
    A.TargetedImport(items) => install_targeted_items((env, is_pub, summary, items, imp_sp, imp_rank, 1))
}

install_complete_import : (ResolveEnv, ID.ModuleSummary, A.SpannedName) -> ResolveEnv
install_complete_import (env, summary, alias) = {
    let A.SpannedName(name, sp, _) = alias
    match lookup_alias((env, name)) {
        Some(AliasEntry(_, _, prev_sp)) => add_diag((env, R.ResolveDiagnostic("resolve.duplicate-module-alias", sp, Cons(prev_sp, Nil), name)))
        None => install_alias_checked((env, summary, name, sp))
    }
}

install_alias_checked : (ResolveEnv, ID.ModuleSummary, String, ByteSpan) -> ResolveEnv
install_alias_checked (env, summary, name, sp) = match lookup_type((env, name)) {
    Some(TypeEntry(_, _, prev_sp, _, _)) => add_diag((env, R.ResolveDiagnostic("resolve.import-conflict", sp, Cons(prev_sp, Nil), name)))
    None => match lookup_term((env, name)) {
        Some(TermEntry(_, _, _, prev_sp, _, _)) => add_diag((env, R.ResolveDiagnostic("resolve.import-conflict", sp, Cons(prev_sp, Nil), name)))
        None => push_alias_entry((env, AliasEntry(name, summary, sp)))
    }
}

install_targeted_items : (ResolveEnv, Bool, ID.ModuleSummary, List<A.ImportItem>, ByteSpan, Int, Int) -> ResolveEnv
install_targeted_items (env, is_pub, summary, items, imp_sp, imp_rank, sel_rank) = match items {
    Nil => env
    Cons(item, rest) => {
        let env1 = install_one_item((env, is_pub, summary, item, imp_sp, imp_rank, sel_rank))
        install_targeted_items((env1, is_pub, summary, rest, imp_sp, imp_rank, I.add((sel_rank, 1))))
    }
}

install_one_item : (ResolveEnv, Bool, ID.ModuleSummary, A.ImportItem, ByteSpan, Int, Int) -> ResolveEnv
install_one_item (env, is_pub, summary, item, imp_sp, imp_rank, sel_rank) = match item {
    A.ImportName(target, alias_opt, sp) => install_name_item((env, summary, target, alias_opt, sp))
    A.ImportImpl(iface_name, sp) => install_impl_item((env, is_pub, summary, iface_name, imp_sp, imp_rank, sel_rank, sp))
    A.ImportSyntax(_, _, _) => env
}

install_name_item : (ResolveEnv, ID.ModuleSummary, A.SpannedName, Option<A.SpannedName>, ByteSpan) -> ResolveEnv
install_name_item (env, summary, target, alias_opt, sp) = {
    let A.SpannedName(src_name, _, _) = target
    let local_name = match alias_opt {
        Some(al) => {
            let A.SpannedName(w, _, _) = al
            w
        }
        None => src_name
    }
    let prov = R.TargetedImportOrigin(local_name, sp)
    let (env1, found_type) = try_import_type((env, summary, src_name, local_name, sp))
    let (env2, found_ctor, opaque_err) = try_import_ctor((env1, summary, src_name, local_name, prov, sp))
    let (env3, found_term) = try_import_term((env2, summary, src_name, local_name, prov, sp))
    match opaque_err {
        true => match found_type {
            true => env3
            false => add_diag((env3, R.ResolveDiagnostic("resolve.opaque-constructor", sp, Nil, src_name)))
        }
        false => match either_bool((found_type, either_bool((found_ctor, found_term)))) {
            true => env3
            false => add_diag((env3, R.ResolveDiagnostic("resolve.unavailable-export", sp, Nil, src_name)))
        }
    }
}

try_import_type : (ResolveEnv, ID.ModuleSummary, String, String, ByteSpan) -> (ResolveEnv, Bool)
try_import_type (env, summary, src_name, local_name, sp) = match summary_find_nominal((summary, src_name)) {
    Some(ID.NominalExport(_, nid, _, params, _, is_event, _)) => {
        let kind = match is_event {
            ID.EventNominal => ID.RKindEvent
            ID.UnitNominal => ID.RKindDimension
            ID.OrdinaryNominal => ID.nominal_kind(ID.parameter_kinds(params))
        }
        (define_module_type((env, local_name, TNominal(nid, kind), sp, true)), true)
    }
    None => try_import_interface_or_effect((env, summary, src_name, local_name, sp))
}

try_import_interface_or_effect : (ResolveEnv, ID.ModuleSummary, String, String, ByteSpan) -> (ResolveEnv, Bool)
try_import_interface_or_effect (env, summary, src_name, local_name, sp) = match summary_find_interface((summary, src_name)) {
    Some(ID.InterfaceExport(_, iid, params, _, _)) => (define_module_type((env, local_name, TInterface(iid, ID.parameter_kinds(params)), sp, true)), true)
    None => match summary_find_effect((summary, src_name)) {
        Some(ID.EffectExport(_, eid, params, _, _)) => (define_module_type((env, local_name, TEffect(eid, ID.parameter_kinds(params)), sp, true)), true)
        None => try_import_law((env, summary, src_name, local_name, sp))
    }
}

try_import_law : (ResolveEnv, ID.ModuleSummary, String, String, ByteSpan) -> (ResolveEnv, Bool)
try_import_law (env, summary, src_name, local_name, sp) = match summary_find_law((summary, src_name)) {
    Some(ID.LawExport(_, lid, _)) => (define_module_type((env, local_name, TLaw(lid), sp, true)), true)
    None => (env, false)
}

try_import_ctor : (ResolveEnv, ID.ModuleSummary, String, String, R.ImportProvenance, ByteSpan) -> (ResolveEnv, Bool, Bool)
try_import_ctor (env, summary, src_name, local_name, prov, sp) = match summary_find_ctor((summary, src_name)) {
    None => (env, false, false)
    Some(ID.ConstructorExport(_, cid, _, accessible, _)) => match accessible {
        true => (define_module_term((env, local_name, VConstructor(cid), prov, sp, true)), true, false)
        false => (env, false, true)
    }
}

try_import_term : (ResolveEnv, ID.ModuleSummary, String, String, R.ImportProvenance, ByteSpan) -> (ResolveEnv, Bool)
try_import_term (env, summary, src_name, local_name, prov, sp) = match summary_find_global((summary, src_name)) {
    Some(ID.GlobalExport(_, bid, _)) => (define_module_term((env, local_name, VGlobal(bid), prov, sp, true)), true)
    None => match summary_find_method((summary, src_name)) {
        Some(ID.MethodExport(_, mid, _, _)) => (define_module_term((env, local_name, VMethod(mid), prov, sp, true)), true)
        None => (env, false)
    }
}

install_impl_item : (ResolveEnv, Bool, ID.ModuleSummary, A.SpannedName, ByteSpan, Int, Int, ByteSpan) -> ResolveEnv
install_impl_item (env, is_pub, summary, iface_name, imp_sp, imp_rank, sel_rank, sp) = {
    let A.SpannedName(w, _, _) = iface_name
    match summary_find_interface((summary, w)) {
        Some(ID.InterfaceExport(_, iid, _, _, _)) => {
            let ID.ModuleSummary(dep_mid, _, _, _, _, _, _, _, _, dimpls) = summary
            let selected = filter_impls_for_interface((dimpls, iid))
            add_selected_impls((env, is_pub, dep_mid, imp_sp, selected, imp_rank, imp_rank, sel_rank))
        }
        None => check_non_interface_impl_target((env, summary, w, sp))
    }
}

check_non_interface_impl_target : (ResolveEnv, ID.ModuleSummary, String, ByteSpan) -> ResolveEnv
check_non_interface_impl_target (env, summary, w, sp) = match summary_find_nominal((summary, w)) {
    Some(_) => add_diag((env, R.ResolveDiagnostic("resolve.interface-kind", sp, Nil, w)))
    None => match summary_find_effect((summary, w)) {
        Some(_) => add_diag((env, R.ResolveDiagnostic("resolve.interface-kind", sp, Nil, w)))
        None => add_diag((env, R.ResolveDiagnostic("resolve.unavailable-export", sp, Nil, w)))
    }
}

filter_impls_for_interface : (List<ID.ImplFact>, ID.InterfaceId) -> List<ID.ImplFact>
filter_impls_for_interface (facts, iid) = reverse(filter_impls_acc((facts, iid, Nil)))

filter_impls_acc : (List<ID.ImplFact>, ID.InterfaceId, List<ID.ImplFact>) -> List<ID.ImplFact>
filter_impls_acc (facts, iid, acc) = match facts {
    Nil => acc
    Cons(f, rest) => {
        let ID.ImplFact(_, fiid, _, _, _, _) = f
        match ID.interface_id_equal((fiid, iid)) {
            true => filter_impls_acc((rest, iid, Cons(f, acc)))
            false => filter_impls_acc((rest, iid, acc))
        }
    }
}

add_selected_impls : (ResolveEnv, Bool, ID.ModuleId, ByteSpan, List<ID.ImplFact>, Int, Int, Int) -> ResolveEnv
add_selected_impls (env, is_pub, dep_mid, imp_sp, facts, dep_rank, imp_rank, sel_rank) = match facts {
    Nil => env
    Cons(f, rest) => {
        let ID.ImplFact(impl_id, iid, suffix, _, _, _) = f
        let hop = ID.ImportRouteHop(env_module_id(env), dep_mid, imp_sp)
        let candidate = ID.ImplFact(impl_id, iid, Cons(hop, suffix), dep_rank, imp_rank, sel_rank)
        let env1 = merge_impl_fact((env, is_pub, candidate))
        add_selected_impls((env1, is_pub, dep_mid, imp_sp, rest, dep_rank, imp_rank, sel_rank))
    }
}

/// Inserts a local or imported implementation fact, retaining the shortest-route deterministic winner per `ImplId`.
pub merge_impl_fact : (ResolveEnv, Bool, ID.ImplFact) -> ResolveEnv
merge_impl_fact (ResolveEnv(m, al, ty, tm, sy, ei, pi, tvs, nt, nb, diags, views, index_work), is_pub, fact) = {
    let next_ei = insert_best_fact((ei, fact))
    let next_pi = match is_pub {
        true => insert_best_fact((pi, fact))
        false => pi
    }
    ResolveEnv(m, al, ty, tm, sy, next_ei, next_pi, tvs, nt, nb, diags, views, index_work)
}

insert_best_fact : (List<ID.ImplFact>, ID.ImplFact) -> List<ID.ImplFact>
insert_best_fact (facts, cand) = match facts {
    Nil => Cons(cand, Nil)
    Cons(existing, rest) => {
        let ID.ImplFact(eid, _, _, _, _, _) = existing
        let ID.ImplFact(cid, _, _, _, _, _) = cand
        match ID.impl_id_equal((eid, cid)) {
            true => match fact_beats((cand, existing)) {
                true => Cons(cand, rest)
                false => facts
            }
            false => Cons(existing, insert_best_fact((rest, cand)))
        }
    }
}

fact_beats : (ID.ImplFact, ID.ImplFact) -> Bool
fact_beats (a, b) = {
    let ID.ImplFact(_, _, ra, da, ia, sa) = a
    let ID.ImplFact(_, _, rb, db, ib, sb) = b
    match compare_int((length(ra), length(rb))) {
        Lt => true
        Gt => false
        _ => fact_beats_ranks((da, ia, sa, db, ib, sb))
    }
}

fact_beats_ranks : (Int, Int, Int, Int, Int, Int) -> Bool
fact_beats_ranks (da, ia, sa, db, ib, sb) = match compare_int((da, db)) {
    Lt => true
    Gt => false
    _ => match compare_int((ia, ib)) {
        Lt => true
        Gt => false
        _ => match compare_int((sa, sb)) {
            Lt => true
            _ => false
        }
    }
}

either_bool : (Bool, Bool) -> Bool
either_bool (true, _) = true
either_bool (_, true) = true
either_bool _ = false

// --- Public import name re-export collection ---

type ReexportAcc = ReexportAcc(List<ID.NominalExport>, List<ID.ConstructorExport>, List<ID.InterfaceExport>, List<ID.MethodExport>, List<ID.EffectExport>, List<ID.GlobalExport>)

is_empty_reexports : ReexportAcc -> Bool
is_empty_reexports (ReexportAcc(Nil, Nil, Nil, Nil, Nil, Nil)) = true
is_empty_reexports _ = false

/// Collects `pub import` targeted name re-exports into `RDeclReexport` declarations for `ModuleSummary` publication.
pub collect_header_reexports : (A.ModuleHeader, List<String>, List<ID.ModuleSummary>) -> List<R.ResolvedDecl>
collect_header_reexports (header, current_dir, summaries) = {
    let A.ModuleHeader(_, imports) = header
    let acc = collect_reexports_loop((imports, current_dir, summaries, ReexportAcc(Nil, Nil, Nil, Nil, Nil, Nil)))
    match is_empty_reexports(acc) {
        true => Nil
        false => {
            let ReexportAcc(ns, cs, ifs, ms, es, gs) = acc
            Cons(R.RDeclReexport(reverse(ns), reverse(cs), reverse(ifs), reverse(ms), reverse(es), reverse(gs)), Nil)
        }
    }
}

collect_reexports_loop : (List<A.ImportDecl>, List<String>, List<ID.ModuleSummary>, ReexportAcc) -> ReexportAcc
collect_reexports_loop (imports, current_dir, summaries, acc) = match imports {
    Nil => acc
    Cons(imp, rest) => {
        let acc1 = collect_one_reexport_import((imp, current_dir, summaries, acc))
        collect_reexports_loop((rest, current_dir, summaries, acc1))
    }
}

collect_one_reexport_import : (A.ImportDecl, List<String>, List<ID.ModuleSummary>, ReexportAcc) -> ReexportAcc
collect_one_reexport_import (imp, current_dir, summaries, acc) = {
    let A.ImportDecl(is_pub, mp, form, _) = imp
    match is_pub {
        false => acc
        true => match form {
            A.CompleteImport(_) => acc
            A.TargetedImport(items) => collect_reexport_by_path((mp, current_dir, summaries, items, acc))
        }
    }
}

collect_reexport_by_path : (A.ModulePath, List<String>, List<ID.ModuleSummary>, List<A.ImportItem>, ReexportAcc) -> ReexportAcc
collect_reexport_by_path (mp, current_dir, summaries, items, acc) = match canonicalize_module_path((mp, current_dir)) {
    PathErr(_) => acc
    PathOk(cp) => match find_summary((summaries, cp)) {
        None => acc
        Some(summary) => collect_reexport_items((summary, items, acc))
    }
}

collect_reexport_items : (ID.ModuleSummary, List<A.ImportItem>, ReexportAcc) -> ReexportAcc
collect_reexport_items (summary, items, acc) = match items {
    Nil => acc
    Cons(item, rest) => {
        let acc1 = match item {
            A.ImportName(target, alias_opt, sp) => collect_one_reexport_name((summary, target, alias_opt, sp, acc))
            _ => acc
        }
        collect_reexport_items((summary, rest, acc1))
    }
}

collect_one_reexport_name : (ID.ModuleSummary, A.SpannedName, Option<A.SpannedName>, ByteSpan, ReexportAcc) -> ReexportAcc
collect_one_reexport_name (summary, target, alias_opt, sp, acc) = {
    let A.SpannedName(src_name, _, _) = target
    let local_name = match alias_opt {
        Some(al) => {
            let A.SpannedName(w, _, _) = al
            w
        }
        None => src_name
    }
    let acc1 = reexport_type_channels((summary, src_name, local_name, sp, acc))
    reexport_term_channels((summary, src_name, local_name, sp, acc1))
}

reexport_type_channels : (ID.ModuleSummary, String, String, ByteSpan, ReexportAcc) -> ReexportAcc
reexport_type_channels (summary, src_name, local_name, sp, acc) = {
    let ReexportAcc(ns, cs, ifs, ms, es, gs) = acc
    let ns1 = match summary_find_nominal((summary, src_name)) {
        Some(ID.NominalExport(_, nid, opq, tvs, ncs, is_event, _)) => Cons(ID.NominalExport(local_name, nid, opq, tvs, ncs, is_event, sp), ns)
        None => ns
    }
    let ifs1 = match summary_find_interface((summary, src_name)) {
        Some(ID.InterfaceExport(_, iid, tvs, ims, _)) => Cons(ID.InterfaceExport(local_name, iid, tvs, ims, sp), ifs)
        None => ifs
    }
    let es1 = match summary_find_effect((summary, src_name)) {
        Some(ID.EffectExport(_, eid, tvs, ops, _)) => Cons(ID.EffectExport(local_name, eid, tvs, ops, sp), es)
        None => es
    }
    ReexportAcc(ns1, cs, ifs1, ms, es1, gs)
}

reexport_term_channels : (ID.ModuleSummary, String, String, ByteSpan, ReexportAcc) -> ReexportAcc
reexport_term_channels (summary, src_name, local_name, sp, acc) = {
    let ReexportAcc(ns, cs, ifs, ms, es, gs) = acc
    let cs1 = match summary_find_ctor((summary, src_name)) {
        Some(ID.ConstructorExport(_, cid, nid, true, _)) => Cons(ID.ConstructorExport(local_name, cid, nid, true, sp), cs)
        _ => cs
    }
    let ms1 = match summary_find_method((summary, src_name)) {
        Some(ID.MethodExport(_, mid, iid, _)) => Cons(ID.MethodExport(local_name, mid, iid, sp), ms)
        None => ms
    }
    let gs1 = match summary_find_global((summary, src_name)) {
        Some(ID.GlobalExport(_, bid, _)) => Cons(ID.GlobalExport(local_name, bid, sp), gs)
        None => gs
    }
    ReexportAcc(ns, cs1, ifs, ms1, es, gs1)
}
