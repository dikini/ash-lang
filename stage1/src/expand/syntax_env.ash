//! Immutable imported matcher environment and header-time syntax selection checks.
import @builtin.integer as I
import @builtin.string as S
import @std.core.option (Option, None, Some)
import @std.data.list (List, Nil, Cons, reverse)
import @stage1.source (ByteSpan)
import @stage1.lex.token as T
import @stage1.surface.ast as A
import @stage1.module.header (CanonicalModulePath, PathOutcome, PathOk, PathErr, canonical_path_equal, canonicalize_module_path)

/// Stable compiler identity for a checked syntax declaration.
pub type SyntaxId = SyntaxId(Int, Int)

/// Checked syntax export published by a dependency module.
pub type SyntaxExport = SyntaxExport(SyntaxId, CanonicalModulePath, A.SyntaxStyle, String, List<A.SyntaxMatcherPart>, A.SyntaxRhs, ByteSpan)

/// Dependency table of checked syntax exports.
pub type DependencySyntaxTable = DependencySyntaxTable(CanonicalModulePath, List<SyntaxExport>)

/// One selected syntax entry active in an importer's body parser and expander.
pub type SelectedSyntax = SelectedSyntax(SyntaxExport, String, ByteSpan, Bool)

/// Immutable imported matcher environment handed to body parsing and expansion.
pub type MatcherEnv = MatcherEnv(List<SelectedSyntax>, List<(Int, List<SelectedSyntax>)>)

/// Structured failure during syntax selection or expansion.
pub type SyntaxDiagnostic = SyntaxDiagnostic(String, ByteSpan, List<ByteSpan>)
    | SyntaxDependencyDiagnostic(String, String, ByteSpan)
    | SyntaxAuthoredDiagnostic(String, Option<String>, ByteSpan, List<ByteSpan>)
    | SyntaxResourceDiagnostic

pub type MatcherEnvOutcome =
    MatcherEnvOk(MatcherEnv)
    | MatcherEnvFailed(List<SyntaxDiagnostic>)

/// Empty matcher environment.
pub empty_matcher_env : Unit -> MatcherEnv
empty_matcher_env () = MatcherEnv(Nil, Nil)

/// Returns whether `name` is reserved by a selected named syntax matcher in `env`.
pub is_reserved_syntax_name : (MatcherEnv, String) -> Bool
is_reserved_syntax_name (MatcherEnv(entries, _), name) = has_named_entry((entries, name))

has_named_entry : (List<SelectedSyntax>, String) -> Bool
has_named_entry (entries, name) = match entries {
    Nil => false
    Cons(sel, rest) => {
        let SelectedSyntax(exp, local_name, _, _) = sel
        let SyntaxExport(_, _, style, _, _, _, _) = exp
        match is_infix_style(style) {
            true => has_named_entry((rest, name))
            false => match S.equal((local_name, name)) {
                true => true
                false => has_named_entry((rest, name))
            }
        }
    }
}

/// Looks up a selected named syntax entry by its local leading spelling.
pub lookup_named_syntax : (MatcherEnv, String) -> Option<SelectedSyntax>
lookup_named_syntax (MatcherEnv(entries, _), name) = find_named_entry((entries, name))

/// Attach the imported syntax selections of each checked defining module.
pub with_definition_matchers : (MatcherEnv, List<(Int, MatcherEnv)>) -> MatcherEnv
with_definition_matchers (MatcherEnv(entries, _), views) = MatcherEnv(entries, matcher_view_entries(views))

matcher_view_entries : List<(Int, MatcherEnv)> -> List<(Int, List<SelectedSyntax>)>
matcher_view_entries views = match views {
    Nil => Nil
    Cons((owner, MatcherEnv(entries, _)), rest) => Cons((owner, entries), matcher_view_entries(rest))
}

pub lookup_named_syntax_context : (MatcherEnv, String, T.TokenContext) -> Option<SelectedSyntax>
lookup_named_syntax_context (env, name, context) = lookup_named_syntax((context_matchers((env, context)), name))

pub lookup_infix_syntax_context : (MatcherEnv, A.InfixOp, T.TokenContext) -> Option<SelectedSyntax>
lookup_infix_syntax_context (env, op, context) = lookup_infix_syntax((context_matchers((env, context)), op))

context_matchers : (MatcherEnv, T.TokenContext) -> MatcherEnv
context_matchers (env, context) = match context {
    T.PlainContext => env
    T.CallerTokenContext(_) => env
    T.FreshTokenContext(_, _) => empty_matcher_env(())
    T.DefinitionTokenContext(owner, _, _) => {
        let MatcherEnv(_, views) = env
        find_definition_matchers((views, owner))
    }
}

find_definition_matchers : (List<(Int, List<SelectedSyntax>)>, Int) -> MatcherEnv
find_definition_matchers (views, owner) = match views {
    Nil => empty_matcher_env(())
    Cons((mid, entries), rest) => match I.equal((mid, owner)) {
        true => MatcherEnv(entries, Nil)
        false => find_definition_matchers((rest, owner))
    }
}

find_named_entry : (List<SelectedSyntax>, String) -> Option<SelectedSyntax>
find_named_entry (entries, name) = match entries {
    Nil => None
    Cons(sel, rest) => {
        let SelectedSyntax(exp, local_name, _, _) = sel
        let SyntaxExport(_, _, style, _, _, _, _) = exp
        match is_infix_style(style) {
            true => find_named_entry((rest, name))
            false => match S.equal((local_name, name)) {
                true => Some(sel)
                false => find_named_entry((rest, name))
            }
        }
    }
}

/// Looks up the selected infix binding for `op`, if any.
pub lookup_infix_syntax : (MatcherEnv, A.InfixOp) -> Option<SelectedSyntax>
lookup_infix_syntax (MatcherEnv(entries, _), op) = find_infix_entry((entries, op))

find_infix_entry : (List<SelectedSyntax>, A.InfixOp) -> Option<SelectedSyntax>
find_infix_entry (entries, op) = match entries {
    Nil => None
    Cons(sel, rest) => {
        let SelectedSyntax(exp, _, _, _) = sel
        let SyntaxExport(_, _, style, _, _, _, _) = exp
        match style_infix_matches((style, op)) {
            true => Some(sel)
            false => find_infix_entry((rest, op))
        }
    }
}

/// Builds an immutable `MatcherEnv` from module imports, optional implicit prelude selections, and dependency syntax tables.
pub build_matcher_env : (List<A.ImportDecl>, List<String>, List<SelectedSyntax>, List<DependencySyntaxTable>) -> MatcherEnvOutcome
build_matcher_env (imports, current_dir, implicit_prelude, dep_tables) = {
    let (entries, diags) = collect_import_syntax((imports, current_dir, dep_tables, implicit_prelude, Nil))
    match diags {
        Cons(_, _) => MatcherEnvFailed(reverse(diags))
        Nil => MatcherEnvOk(MatcherEnv(reverse(entries), Nil))
    }
}

collect_import_syntax : (List<A.ImportDecl>, List<String>, List<DependencySyntaxTable>, List<SelectedSyntax>, List<SyntaxDiagnostic>) -> (List<SelectedSyntax>, List<SyntaxDiagnostic>)
collect_import_syntax (imports, current_dir, dep_tables, acc, diags) = match imports {
    Nil => (acc, diags)
    Cons(imp, rest) => {
        let A.ImportDecl(is_pub, mp, form, _) = imp
        match form {
            A.CompleteImport(_) => collect_import_syntax((rest, current_dir, dep_tables, acc, diags))
            A.TargetedImport(items) => {
                let target_opt = resolve_dep_path((mp, current_dir))
                let (next_acc, next_diags) = collect_items_syntax((is_pub, target_opt, items, dep_tables, acc, diags))
                collect_import_syntax((rest, current_dir, dep_tables, next_acc, next_diags))
            }
        }
    }
}

resolve_dep_path : (A.ModulePath, List<String>) -> Option<CanonicalModulePath>
resolve_dep_path (mp, current_dir) = match canonicalize_module_path((mp, current_dir)) {
    PathOk(cp) => Some(cp)
    PathErr(_) => None
}

collect_items_syntax : (Bool, Option<CanonicalModulePath>, List<A.ImportItem>, List<DependencySyntaxTable>, List<SelectedSyntax>, List<SyntaxDiagnostic>) -> (List<SelectedSyntax>, List<SyntaxDiagnostic>)
collect_items_syntax (is_pub, target_opt, items, dep_tables, acc, diags) = match items {
    Nil => (acc, diags)
    Cons(item, rest) => match item {
        A.ImportSyntax(target, alias_opt, sp) => {
            let (next_acc, next_diags) = add_syntax_item((is_pub, target_opt, target, alias_opt, sp, dep_tables, acc, diags))
            collect_items_syntax((is_pub, target_opt, rest, dep_tables, next_acc, next_diags))
        }
        _ => collect_items_syntax((is_pub, target_opt, rest, dep_tables, acc, diags))
    }
}

/// Selects one explicit syntax export directly from a known dependency canonical path.
pub select_syntax_item : (Bool, CanonicalModulePath, A.SpannedName, Option<A.SpannedName>, ByteSpan, List<DependencySyntaxTable>, List<SelectedSyntax>, List<SyntaxDiagnostic>) -> (List<SelectedSyntax>, List<SyntaxDiagnostic>)
select_syntax_item (is_pub, dep_path, target, alias_opt, sp, dep_tables, acc, diags) = add_syntax_item((is_pub, Some(dep_path), target, alias_opt, sp, dep_tables, acc, diags))

add_syntax_item : (Bool, Option<CanonicalModulePath>, A.SpannedName, Option<A.SpannedName>, ByteSpan, List<DependencySyntaxTable>, List<SelectedSyntax>, List<SyntaxDiagnostic>) -> (List<SelectedSyntax>, List<SyntaxDiagnostic>)
add_syntax_item (is_pub, target_opt, target, alias_opt, sp, dep_tables, acc, diags) = match is_pub {
    true => (acc, Cons(SyntaxDiagnostic("syntax.public-reexport-forbidden", sp, Nil), diags))
    false => match target_opt {
        None => (acc, Cons(SyntaxDiagnostic("resolve.unavailable-export", sp, Nil), diags))
        Some(dep_path) => add_syntax_from_dep((dep_path, target, alias_opt, sp, dep_tables, acc, diags))
    }
}

add_syntax_from_dep : (CanonicalModulePath, A.SpannedName, Option<A.SpannedName>, ByteSpan, List<DependencySyntaxTable>, List<SelectedSyntax>, List<SyntaxDiagnostic>) -> (List<SelectedSyntax>, List<SyntaxDiagnostic>)
add_syntax_from_dep (dep_path, target, alias_opt, sp, dep_tables, acc, diags) = {
    let A.SpannedName(exp_name, _, _) = target
    match find_dep_syntax_export((dep_tables, dep_path, exp_name)) {
        None => (acc, Cons(SyntaxDiagnostic("resolve.unavailable-export", sp, Nil), diags))
        Some(exp) => {
            let local_name = match alias_opt {
                Some(al) => {
                    let A.SpannedName(w, _, _) = al
                    w
                }
                None => exp_name
            }
            insert_selected_syntax((exp, local_name, sp, acc, diags))
        }
    }
}

insert_selected_syntax : (SyntaxExport, String, ByteSpan, List<SelectedSyntax>, List<SyntaxDiagnostic>) -> (List<SelectedSyntax>, List<SyntaxDiagnostic>)
insert_selected_syntax (exp, local_name, sp, acc, diags) = {
    let SyntaxExport(sid, _, style, _, _, _, _) = exp
    match check_syntax_conflict((acc, sid, style, local_name)) {
        ConflictReplacePrelude => (Cons(SelectedSyntax(exp, local_name, sp, false), remove_implicit_by_id((acc, sid))), diags)
        ConflictDuplicate(prev_sp) => (acc, Cons(SyntaxDiagnostic("syntax.duplicate-selection", sp, Cons(prev_sp, Nil)), diags))
        ConflictInfix(prev_sp) => (acc, Cons(SyntaxDiagnostic("syntax.infix-conflict", sp, Cons(prev_sp, Nil)), diags))
        ConflictNone => (Cons(SelectedSyntax(exp, local_name, sp, false), acc), diags)
    }
}

type ConflictKind =
    ConflictNone
    | ConflictReplacePrelude
    | ConflictDuplicate(ByteSpan)
    | ConflictInfix(ByteSpan)

check_syntax_conflict : (List<SelectedSyntax>, SyntaxId, A.SyntaxStyle, String) -> ConflictKind
check_syntax_conflict (entries, sid, style, local_name) = match entries {
    Nil => ConflictNone
    Cons(sel, rest) => {
        let SelectedSyntax(prev_exp, prev_local, prev_sp, prev_implicit) = sel
        let SyntaxExport(prev_id, _, prev_style, _, _, _, _) = prev_exp
        match syntax_id_equal((prev_id, sid)) {
            true => match prev_implicit {
                true => ConflictReplacePrelude
                false => ConflictDuplicate(prev_sp)
            }
            false => check_distinct_conflict((prev_style, prev_local, prev_sp, style, local_name, rest, sid))
        }
    }
}

check_distinct_conflict : (A.SyntaxStyle, String, ByteSpan, A.SyntaxStyle, String, List<SelectedSyntax>, SyntaxId) -> ConflictKind
check_distinct_conflict (prev_style, prev_local, prev_sp, style, local_name, rest, sid) = match infix_styles_collide((prev_style, style)) {
    true => ConflictInfix(prev_sp)
    false => match same_named_local((prev_style, prev_local, style, local_name)) {
        true => ConflictDuplicate(prev_sp)
        false => check_syntax_conflict((rest, sid, style, local_name))
    }
}

same_named_local : (A.SyntaxStyle, String, A.SyntaxStyle, String) -> Bool
same_named_local (s1, n1, s2, n2) = match is_infix_style(s1) {
    true => false
    false => match is_infix_style(s2) {
        true => false
        false => S.equal((n1, n2))
    }
}

remove_implicit_by_id : (List<SelectedSyntax>, SyntaxId) -> List<SelectedSyntax>
remove_implicit_by_id (entries, sid) = reverse(remove_implicit_acc((entries, sid, Nil)))

remove_implicit_acc : (List<SelectedSyntax>, SyntaxId, List<SelectedSyntax>) -> List<SelectedSyntax>
remove_implicit_acc (entries, sid, acc) = match entries {
    Nil => acc
    Cons(sel, rest) => {
        let SelectedSyntax(exp, _, _, is_imp) = sel
        let SyntaxExport(eid, _, _, _, _, _, _) = exp
        match is_imp {
            true => match syntax_id_equal((eid, sid)) {
                true => remove_implicit_acc((rest, sid, acc))
                false => remove_implicit_acc((rest, sid, Cons(sel, acc)))
            }
            false => remove_implicit_acc((rest, sid, Cons(sel, acc)))
        }
    }
}

find_dep_syntax_export : (List<DependencySyntaxTable>, CanonicalModulePath, String) -> Option<SyntaxExport>
find_dep_syntax_export (tables, dep_path, name) = match tables {
    Nil => None
    Cons(tbl, rest) => {
        let DependencySyntaxTable(p, exps) = tbl
        match canonical_path_equal((p, dep_path)) {
            true => find_export_by_name((exps, name))
            false => find_dep_syntax_export((rest, dep_path, name))
        }
    }
}

find_export_by_name : (List<SyntaxExport>, String) -> Option<SyntaxExport>
find_export_by_name (exps, name) = match exps {
    Nil => None
    Cons(e, rest) => {
        let SyntaxExport(_, _, _, ename, _, _, _) = e
        match S.equal((ename, name)) {
            true => Some(e)
            false => find_export_by_name((rest, name))
        }
    }
}

pub syntax_id_equal : (SyntaxId, SyntaxId) -> Bool
syntax_id_equal (SyntaxId(m1, n1), SyntaxId(m2, n2)) = match I.equal((m1, m2)) {
    true => I.equal((n1, n2))
    false => false
}

pub is_infix_style : A.SyntaxStyle -> Bool
is_infix_style style = match style {
    A.SyntaxInfix(_) => true
    _ => false
}

infix_styles_collide : (A.SyntaxStyle, A.SyntaxStyle) -> Bool
infix_styles_collide (s1, s2) = match s1 {
    A.SyntaxInfix(op1) => style_infix_matches((s2, op1))
    _ => false
}

style_infix_matches : (A.SyntaxStyle, A.InfixOp) -> Bool
style_infix_matches (style, op) = match style {
    A.SyntaxInfix(op2) => infix_op_equal((op, op2))
    _ => false
}

pub infix_op_equal : (A.InfixOp, A.InfixOp) -> Bool
infix_op_equal (a, b) = S.equal((infix_op_name(a), infix_op_name(b)))

infix_op_name : A.InfixOp -> String
infix_op_name op = match op {
    A.OpAdd => "+"
    A.OpMul => "*"
    A.OpDiv => "/"
    A.OpEq => "=="
    A.OpTripleBang => "!!!"
    A.OpPipeForward => "|>"
}
