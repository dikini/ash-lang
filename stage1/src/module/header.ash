//! Fixed import-header discovery, canonical module paths, and acyclic dependency ordering.
import @builtin.integer as I
import @builtin.bytes as B
import @builtin.string as S
import @std.core.option (Option, None, Some)
import @std.data.list (List, Nil, Cons, append, reverse)
import @std.text.ascii as ASCII
import @std.text.string (split_byte)
import @stage1.source (ByteSpan)
import @stage1.lex.token as T
import @stage1.surface.ast as A

/// Canonical identity path for a module inside a compilation graph.
pub type CanonicalModulePath =
    EntryModule(String)
    | RootedModule(String, List<String>)
    | BuiltinModule(List<String>)
    | AshPreludeModule

/// One configured named root binding `(name, root_dir)`.
pub type RootConfig = RootConfig(String, String)

/// Structured header-discovery or module-graph failure.
pub type ModuleDiagnostic = ModuleDiagnostic(String, ByteSpan, List<ByteSpan>)

/// Result of fixed header discovery prior to body parsing and expansion.
pub type DiscoveredHeader = DiscoveredHeader(Option<ByteSpan>, Bool, List<A.ImportDecl>, List<CanonicalModulePath>, List<T.Token>)

pub type HeaderOutcome =
    HeaderOk(DiscoveredHeader)
    | HeaderFailed(List<ModuleDiagnostic>)

/// Acyclic module graph ordered with every dependency before its dependents.
pub type ModuleGraph = ModuleGraph(List<CanonicalModulePath>)

pub type GraphOutcome =
    GraphOk(ModuleGraph)
    | GraphFailed(ModuleDiagnostic)

root_name_byte : Int -> Bool
root_name_byte b = match (ASCII.is_alpha(b), ASCII.is_digit(b), I.equal((b, 95))) {
    (false, false, false) => false
    _ => true
}

root_name_tail : (Bytes, Int) -> Bool
root_name_tail (raw, i) = match B.at((raw, i)) {
    B.InvalidIndex => true
    B.ByteAt(b) => match root_name_byte(b) {
        true => root_name_tail((raw, I.add((i, 1))))
        false => false
    }
}

root_name_reserved : (String, List<String>) -> Bool
root_name_reserved (name, words) = match words {
    Nil => false
    Cons(word, rest) => match S.equal((name, word)) {
        true => true
        false => root_name_reserved((name, rest))
    }
}

root_name_start : Bytes -> Bool
root_name_start raw = match B.at((raw, 0)) {
    B.InvalidIndex => false
    B.ByteAt(b) => match (ASCII.is_lower(b), I.equal((b, 95))) {
        (false, false) => false
        _ => root_name_tail((raw, 1))
    }
}

valid_root_name : String -> Bool
valid_root_name name = {
    let reserved = split_byte(("true,false,fn,let,rec,and,type,match,import,syntax,as,pub,opaque,interface,impl,where,_", 44))
    match root_name_reserved((name, reserved)) {
        true => false
        false => root_name_start(S.to_utf8(name))
    }
}

root_name_present : (String, List<RootConfig>) -> Bool
root_name_present (name, roots) = match roots {
    Nil => false
    Cons(RootConfig(other, _), rest) => match S.equal((name, other)) {
        true => true
        false => root_name_present((name, rest))
    }
}

root_name_error : (String, List<RootConfig>) -> Option<ModuleDiagnostic>
root_name_error (name, rest) = match valid_root_name(name) {
    false => Some(ModuleDiagnostic("invocation.invalid-root-name", ByteSpan(0, 0), Nil))
    true => match is_reserved_root(name) {
        true => Some(ModuleDiagnostic("invocation.reserved-root", ByteSpan(0, 0), Nil))
        false => match root_name_present((name, rest)) {
            true => Some(ModuleDiagnostic("invocation.duplicate-root", ByteSpan(0, 0), Nil))
            false => None
        }
    }
}

/// Validates all configured root names before filesystem admission.
pub validate_root_configs : List<RootConfig> -> Option<ModuleDiagnostic>
validate_root_configs roots = match roots {
    Nil => None
    Cons(RootConfig(name, _), rest) => match root_name_error((name, rest)) {
        Some(diag) => Some(diag)
        None => validate_root_configs(rest)
    }
}

pub is_reserved_root : String -> Bool
is_reserved_root name = match S.equal((name, "ash")) {
    true => true
    false => match S.equal((name, "builtin")) {
        true => true
        false => S.equal((name, "foreign"))
    }
}

/// Discovers `no prelude`, `import`/`pub import` headers, and direct dependencies without body parsing or transformers.
pub discover_header : (T.Lexed, List<String>) -> HeaderOutcome
discover_header (lexed, current_dir) = {
    let T.Lexed(tokens, lex_diags) = lexed
    match lex_diags {
        Cons(ld, _) => {
            let T.LexDiagnostic(_, sp) = ld
            HeaderFailed(Cons(ModuleDiagnostic("lex.header-error", sp, Nil), Nil))
        }
        Nil => discover_header_tokens((tokens, current_dir))
    }
}

discover_header_tokens : (List<T.Token>, List<String>) -> HeaderOutcome
discover_header_tokens (tokens, current_dir) = {
    let (no_prelude, after_np) = parse_no_prelude(tokens)
    let (imports, remaining, diags) = parse_import_lines((after_np, Nil, Nil))
    let (deps, path_diags) = canonicalize_imports((imports, current_dir, Nil, Nil))
    let all_diags = append((diags, path_diags))
    match all_diags {
        Cons(_, _) => HeaderFailed(all_diags)
        Nil => {
            let uses_prelude = match no_prelude {
                Some(_) => false
                None => true
            }
            let full_deps = match uses_prelude {
                true => add_unique_path((AshPreludeModule, deps))
                false => deps
            }
            HeaderOk(DiscoveredHeader(no_prelude, uses_prelude, imports, full_deps, remaining))
        }
    }
}

parse_no_prelude : List<T.Token> -> (Option<ByteSpan>, List<T.Token>)
parse_no_prelude tokens = match tokens {
    Nil => (None, Nil)
    Cons(t1, rest1) => match is_ident_word((t1, "no")) {
        false => (None, tokens)
        true => parse_no_prelude_second((t1, rest1, tokens))
    }
}

parse_no_prelude_second : (T.Token, List<T.Token>, List<T.Token>) -> (Option<ByteSpan>, List<T.Token>)
parse_no_prelude_second (t1, rest1, orig) = match rest1 {
    Nil => (None, orig)
    Cons(t2, rest2) => match is_ident_word((t2, "prelude")) {
        false => (None, orig)
        true => {
            let (_, start_span) = T.token_parts(t1)
            let ByteSpan(s, _) = start_span
            let (_, stop_span) = T.token_parts(t2)
            let ByteSpan(_, e) = stop_span
            (Some(ByteSpan(s, e)), skip_line_ends(rest2))
        }
    }
}

parse_import_lines : (List<T.Token>, List<A.ImportDecl>, List<ModuleDiagnostic>) -> (List<A.ImportDecl>, List<T.Token>, List<ModuleDiagnostic>)
parse_import_lines (tokens, acc, diags) = {
    let tokens = skip_line_ends(tokens)
    match starts_import_tokens(tokens) {
        false => (reverse(acc), tokens, reverse(diags))
        true => {
            let (decl_opt, rest, err_opt) = parse_one_import(tokens)
            let next_acc = match decl_opt {
                Some(d) => Cons(d, acc)
                None => acc
            }
            let next_diags = match err_opt {
                Some(e) => Cons(e, diags)
                None => diags
            }
            parse_import_lines((rest, next_acc, next_diags))
        }
    }
}

starts_import_tokens : List<T.Token> -> Bool
starts_import_tokens tokens = match tokens {
    Nil => false
    Cons(t1, rest1) => match tok_tag_is((t1, "Import")) {
        true => true
        false => match tok_tag_is((t1, "Pub")) {
            true => next_is_import(rest1)
            false => false
        }
    }
}

next_is_import : List<T.Token> -> Bool
next_is_import tokens = match tokens {
    Cons(t2, _) => tok_tag_is((t2, "Import"))
    Nil => false
}

parse_one_import : List<T.Token> -> (Option<A.ImportDecl>, List<T.Token>, Option<ModuleDiagnostic>)
parse_one_import tokens = {
    let start_sp = head_span(tokens)
    let (is_pub, after_pub) = consume_tag((tokens, "Pub"))
    let (_, after_imp) = consume_tag((after_pub, "Import"))
    let (path, after_path) = parse_mod_path((after_imp, start_sp))
    parse_import_form((is_pub, path, after_path, start_sp))
}

parse_import_form : (Bool, A.ModulePath, List<T.Token>, ByteSpan) -> (Option<A.ImportDecl>, List<T.Token>, Option<ModuleDiagnostic>)
parse_import_form (is_pub, path, tokens, start_sp) = match tokens {
    Nil => (None, Nil, Some(ModuleDiagnostic("parse.expected-import-form", start_sp, Nil)))
    Cons(tok, rest) => match tok_tag_is((tok, "As")) {
        true => parse_complete_import((is_pub, path, rest, start_sp))
        false => match tok_tag_is((tok, "LeftParen")) {
            true => parse_targeted_import((is_pub, path, rest, start_sp))
            false => (None, skip_to_line_end(tokens), Some(ModuleDiagnostic("parse.expected-import-form", tok_span(tok), Nil)))
        }
    }
}

parse_complete_import : (Bool, A.ModulePath, List<T.Token>, ByteSpan) -> (Option<A.ImportDecl>, List<T.Token>, Option<ModuleDiagnostic>)
parse_complete_import (is_pub, path, tokens, start_sp) = match is_pub {
    true => (None, skip_to_line_end(tokens), Some(ModuleDiagnostic("resolve.public-complete-import", start_sp, Nil)))
    false => match tokens {
        Nil => (None, Nil, Some(ModuleDiagnostic("parse.expected-identifier", start_sp, Nil)))
        Cons(alias_tok, rest) => {
            let alias = tok_spanned_name(alias_tok)
            let sp = merge_spans((start_sp, tok_span(alias_tok)))
            (Some(A.ImportDecl(false, path, A.CompleteImport(alias), sp)), skip_to_line_end(rest), None)
        }
    }
}

parse_targeted_import : (Bool, A.ModulePath, List<T.Token>, ByteSpan) -> (Option<A.ImportDecl>, List<T.Token>, Option<ModuleDiagnostic>)
parse_targeted_import (is_pub, path, tokens, start_sp) = {
    let (items, after_items, end_sp) = parse_targeted_items((tokens, Nil, start_sp))
    let sp = merge_spans((start_sp, end_sp))
    (Some(A.ImportDecl(is_pub, path, A.TargetedImport(items), sp)), skip_to_line_end(after_items), None)
}

parse_targeted_items : (List<T.Token>, List<A.ImportItem>, ByteSpan) -> (List<A.ImportItem>, List<T.Token>, ByteSpan)
parse_targeted_items (tokens, acc, last_sp) = match tokens {
    Nil => (reverse(acc), Nil, last_sp)
    Cons(tok, rest) => match tok_tag_is((tok, "RightParen")) {
        true => (reverse(acc), rest, tok_span(tok))
        false => {
            let (item, after_item, item_sp) = parse_one_item(tokens)
            let (_, after_comma) = consume_tag((after_item, "Comma"))
            parse_targeted_items((after_comma, Cons(item, acc), item_sp))
        }
    }
}

parse_one_item : List<T.Token> -> (A.ImportItem, List<T.Token>, ByteSpan)
parse_one_item tokens = match tokens {
    Nil => (A.ImportName(A.SpannedName("", ByteSpan(0, 0), A.SourceContext), None, ByteSpan(0, 0)), Nil, ByteSpan(0, 0))
    Cons(tok, rest) => match tok_tag_is((tok, "Impl")) {
        true => parse_impl_item((tok_span(tok), rest))
        false => match tok_tag_is((tok, "SyntaxKeyword")) {
            true => parse_syntax_item((tok_span(tok), rest))
            false => parse_name_item((tok, rest))
        }
    }
}

parse_impl_item : (ByteSpan, List<T.Token>) -> (A.ImportItem, List<T.Token>, ByteSpan)
parse_impl_item (start_sp, tokens) = match tokens {
    Cons(name_tok, rest) => {
        let sp = merge_spans((start_sp, tok_span(name_tok)))
        (A.ImportImpl(tok_spanned_name(name_tok), sp), rest, sp)
    }
    Nil => (A.ImportImpl(A.SpannedName("", start_sp, A.SourceContext), start_sp), Nil, start_sp)
}

parse_syntax_item : (ByteSpan, List<T.Token>) -> (A.ImportItem, List<T.Token>, ByteSpan)
parse_syntax_item (start_sp, tokens) = match tokens {
    Cons(name_tok, rest) => {
        let target = tok_spanned_name(name_tok)
        let (alias, after, end_sp) = parse_optional_as((rest, tok_span(name_tok)))
        let sp = merge_spans((start_sp, end_sp))
        (A.ImportSyntax(target, alias, sp), after, sp)
    }
    Nil => (A.ImportSyntax(A.SpannedName("", start_sp, A.SourceContext), None, start_sp), Nil, start_sp)
}

parse_name_item : (T.Token, List<T.Token>) -> (A.ImportItem, List<T.Token>, ByteSpan)
parse_name_item (name_tok, rest) = {
    let target = tok_spanned_name(name_tok)
    let start_sp = tok_span(name_tok)
    let (alias, after, end_sp) = parse_optional_as((rest, start_sp))
    let sp = merge_spans((start_sp, end_sp))
    (A.ImportName(target, alias, sp), after, sp)
}

parse_optional_as : (List<T.Token>, ByteSpan) -> (Option<A.SpannedName>, List<T.Token>, ByteSpan)
parse_optional_as (tokens, fallback_sp) = match tokens {
    Cons(tok, rest) => match tok_tag_is((tok, "As")) {
        true => match rest {
            Cons(alias_tok, rest2) => (Some(tok_spanned_name(alias_tok)), rest2, tok_span(alias_tok))
            Nil => (None, Nil, fallback_sp)
        }
        false => (None, tokens, fallback_sp)
    }
    Nil => (None, Nil, fallback_sp)
}

parse_mod_path : (List<T.Token>, ByteSpan) -> (A.ModulePath, List<T.Token>)
parse_mod_path (tokens, fallback_sp) = {
    let (is_abs, after_at) = consume_tag((tokens, "At"))
    let (segs, rest, sp) = parse_path_segments((after_at, Nil, fallback_sp))
    match is_abs {
        true => match segs {
            Cons(root, tail) => (A.AbsolutePath(root, tail, sp), rest)
            Nil => (A.RelativePath(Nil, sp), rest)
        }
        false => (A.RelativePath(segs, sp), rest)
    }
}

parse_path_segments : (List<T.Token>, List<A.SpannedName>, ByteSpan) -> (List<A.SpannedName>, List<T.Token>, ByteSpan)
parse_path_segments (tokens, acc, last_sp) = match tokens {
    Nil => (reverse(acc), Nil, last_sp)
    Cons(tok, rest) => match is_path_segment_tok(tok) {
        false => (reverse(acc), tokens, last_sp)
        true => {
            let next_acc = Cons(tok_spanned_name(tok), acc)
            let next_sp = tok_span(tok)
            let (has_dot, after_dot) = consume_tag((rest, "Dot"))
            match has_dot {
                true => parse_path_segments((after_dot, next_acc, next_sp))
                false => (reverse(next_acc), rest, next_sp)
            }
        }
    }
}

is_path_segment_tok : T.Token -> Bool
is_path_segment_tok tok = {
    let (kind, _) = T.token_parts(tok)
    let (tag, _) = T.kind_tag_and_payload(kind)
    match S.equal((tag, "Identifier")) {
        true => true
        false => S.equal((tag, "SyntaxKeyword"))
    }
}

// --- Canonicalization and reserved-root checks ---

canonicalize_imports : (List<A.ImportDecl>, List<String>, List<CanonicalModulePath>, List<ModuleDiagnostic>) -> (List<CanonicalModulePath>, List<ModuleDiagnostic>)
canonicalize_imports (imports, current_dir, deps, diags) = match imports {
    Nil => (reverse(deps), reverse(diags))
    Cons(imp, rest) => {
        let A.ImportDecl(_, mp, _, sp) = imp
        match canonicalize_module_path((mp, current_dir)) {
            PathOk(cp) => canonicalize_imports((rest, current_dir, add_unique_path((cp, deps)), diags))
            PathErr(reason) => canonicalize_imports((rest, current_dir, deps, Cons(ModuleDiagnostic(reason, sp, Nil), diags)))
        }
    }
}

pub type PathOutcome =
    PathOk(CanonicalModulePath)
    | PathErr(String)

pub canonicalize_module_path : (A.ModulePath, List<String>) -> PathOutcome
canonicalize_module_path (mp, current_dir) = match mp {
    A.RelativePath(segs, _) => PathOk(RootedModule("", append((current_dir, spanned_names_text(segs)))))
    A.AbsolutePath(root, segs, _) => canonicalize_abs_path((root, spanned_names_text(segs)))
}

canonicalize_abs_path : (A.SpannedName, List<String>) -> PathOutcome
canonicalize_abs_path (root, segs) = {
    let A.SpannedName(root_name, _, _) = root
    match S.equal((root_name, "foreign")) {
        true => PathErr("module.unknown-foreign")
        false => canonicalize_abs_non_foreign((root_name, segs))
    }
}

canonicalize_abs_non_foreign : (String, List<String>) -> PathOutcome
canonicalize_abs_non_foreign (root_name, segs) = match S.equal((root_name, "ash")) {
    true => canonicalize_ash_path(segs)
    false => match S.equal((root_name, "builtin")) {
        true => canonicalize_builtin_path(segs)
        false => PathOk(RootedModule(root_name, segs))
    }
}

canonicalize_ash_path : List<String> -> PathOutcome
canonicalize_ash_path segs = match segs {
    Cons(first, rest) => check_ash_prelude((first, rest))
    Nil => PathErr("module.unknown-module")
}

check_ash_prelude : (String, List<String>) -> PathOutcome
check_ash_prelude (first, rest) = match rest {
    Nil => match S.equal((first, "prelude")) {
        true => PathOk(AshPreludeModule)
        false => PathErr("module.unknown-module")
    }
    Cons(_, _) => PathErr("module.unknown-module")
}

canonicalize_builtin_path : List<String> -> PathOutcome
canonicalize_builtin_path segs = match is_admitted_builtin(segs) {
    true => PathOk(BuiltinModule(segs))
    false => PathErr("module.unknown-builtin")
}

pub is_admitted_builtin : List<String> -> Bool
is_admitted_builtin segs = match segs {
    Nil => false
    Cons(first, rest) => is_admitted_builtin_tail((first, rest))
}

is_admitted_builtin_tail : (String, List<String>) -> Bool
is_admitted_builtin_tail (first, rest) = match rest {
    Nil => is_single_builtin(first)
    Cons(second, tail) => is_compiler_syntax_builtin((first, second, tail))
}

is_compiler_syntax_builtin : (String, String, List<String>) -> Bool
is_compiler_syntax_builtin (first, second, tail) = match tail {
    Nil => match S.equal((first, "compiler")) {
        true => S.equal((second, "syntax"))
        false => false
    }
    Cons(_, _) => false
}

is_single_builtin : String -> Bool
is_single_builtin name = match S.equal((name, "integer")) {
    true => true
    false => match S.equal((name, "bytes")) {
        true => true
        false => is_single_builtin_1(name)
    }
}

is_single_builtin_1 : String -> Bool
is_single_builtin_1 name = match S.equal((name, "string")) {
    true => true
    false => match S.equal((name, "foreign")) {
        true => true
        false => S.equal((name, "machine"))
    }
}

// --- Acyclic dependency graph topological ordering ---

/// One node in an unvalidated module dependency graph.
pub type ModuleNode = ModuleNode(CanonicalModulePath, List<CanonicalModulePath>)

/// Topologically orders `nodes` with every dependency before its dependents, rejecting cycles.
pub build_module_graph : List<ModuleNode> -> GraphOutcome
build_module_graph nodes = topo_loop((nodes, Nil, Nil))

topo_loop : (List<ModuleNode>, List<CanonicalModulePath>, List<CanonicalModulePath>) -> GraphOutcome
topo_loop (nodes, visiting, visited) = match nodes {
    Nil => GraphOk(ModuleGraph(reverse(visited)))
    Cons(mn, rest) => {
        let ModuleNode(path, _) = mn
        match contains_path((path, visited)) {
            true => topo_loop((rest, visiting, visited))
            false => match topo_visit((path, nodes, visiting, visited)) {
                VisitOk(next_visited) => topo_loop((rest, visiting, next_visited))
                VisitCycle(err) => GraphFailed(err)
            }
        }
    }
}

type VisitOutcome =
    VisitOk(List<CanonicalModulePath>)
    | VisitCycle(ModuleDiagnostic)

topo_visit : (CanonicalModulePath, List<ModuleNode>, List<CanonicalModulePath>, List<CanonicalModulePath>) -> VisitOutcome
topo_visit (path, all_nodes, visiting, visited) = match contains_path((path, visited)) {
    true => VisitOk(visited)
    false => match contains_path((path, visiting)) {
        true => VisitCycle(ModuleDiagnostic("module.import-cycle", ByteSpan(0, 0), Nil))
        false => {
            let deps = lookup_deps((path, all_nodes))
            match visit_deps((deps, all_nodes, Cons(path, visiting), visited)) {
                VisitOk(after_deps) => VisitOk(Cons(path, after_deps))
                VisitCycle(err) => VisitCycle(err)
            }
        }
    }
}

visit_deps : (List<CanonicalModulePath>, List<ModuleNode>, List<CanonicalModulePath>, List<CanonicalModulePath>) -> VisitOutcome
visit_deps (deps, all_nodes, visiting, visited) = match deps {
    Nil => VisitOk(visited)
    Cons(d, rest) => match topo_visit((d, all_nodes, visiting, visited)) {
        VisitOk(next_visited) => visit_deps((rest, all_nodes, visiting, next_visited))
        VisitCycle(err) => VisitCycle(err)
    }
}

lookup_deps : (CanonicalModulePath, List<ModuleNode>) -> List<CanonicalModulePath>
lookup_deps (target, nodes) = match nodes {
    Nil => Nil
    Cons(mn, rest) => {
        let ModuleNode(p, deps) = mn
        match canonical_path_equal((p, target)) {
            true => deps
            false => lookup_deps((target, rest))
        }
    }
}

pub canonical_path_equal : (CanonicalModulePath, CanonicalModulePath) -> Bool
canonical_path_equal (a, b) = match a {
    AshPreludeModule => match b {
        AshPreludeModule => true
        _ => false
    }
    EntryModule(sa) => match b {
        EntryModule(sb) => S.equal((sa, sb))
        _ => false
    }
    BuiltinModule(la) => match b {
        BuiltinModule(lb) => string_list_equal((la, lb))
        _ => false
    }
    RootedModule(ra, la) => match b {
        RootedModule(rb, lb) => match S.equal((ra, rb)) {
            true => string_list_equal((la, lb))
            false => false
        }
        _ => false
    }
}

pub string_list_equal : (List<String>, List<String>) -> Bool
string_list_equal (a, b) = match a {
    Nil => match b {
        Nil => true
        Cons(_, _) => false
    }
    Cons(ha, ta) => match b {
        Nil => false
        Cons(hb, tb) => match S.equal((ha, hb)) {
            true => string_list_equal((ta, tb))
            false => false
        }
    }
}

contains_path : (CanonicalModulePath, List<CanonicalModulePath>) -> Bool
contains_path (target, list) = match list {
    Nil => false
    Cons(p, rest) => match canonical_path_equal((p, target)) {
        true => true
        false => contains_path((target, rest))
    }
}

add_unique_path : (CanonicalModulePath, List<CanonicalModulePath>) -> List<CanonicalModulePath>
add_unique_path (p, list) = match contains_path((p, list)) {
    true => list
    false => Cons(p, list)
}

// --- Local token helpers ---

spanned_names_text : List<A.SpannedName> -> List<String>
spanned_names_text names = reverse(spanned_names_text_acc((names, Nil)))

spanned_names_text_acc : (List<A.SpannedName>, List<String>) -> List<String>
spanned_names_text_acc (names, acc) = match names {
    Nil => acc
    Cons(n, rest) => {
        let A.SpannedName(w, _, _) = n
        spanned_names_text_acc((rest, Cons(w, acc)))
    }
}

tok_tag_is : (T.Token, String) -> Bool
tok_tag_is (tok, expected) = {
    let (kind, _) = T.token_parts(tok)
    let (tag, _) = T.kind_tag_and_payload(kind)
    S.equal((tag, expected))
}

tok_span : T.Token -> ByteSpan
tok_span tok = {
    let (_, sp) = T.token_parts(tok)
    sp
}

head_span : List<T.Token> -> ByteSpan
head_span tokens = match tokens {
    Cons(tok, _) => tok_span(tok)
    Nil => ByteSpan(0, 0)
}

merge_spans : (ByteSpan, ByteSpan) -> ByteSpan
merge_spans (ByteSpan(s, _), ByteSpan(_, e)) = ByteSpan(s, e)

is_ident_word : (T.Token, String) -> Bool
is_ident_word (tok, expected) = {
    let (kind, _) = T.token_parts(tok)
    let (tag, payload) = T.kind_tag_and_payload(kind)
    match S.equal((tag, "Identifier")) {
        true => match payload {
            Some(w) => S.equal((w, expected))
            None => false
        }
        false => false
    }
}

tok_spanned_name : T.Token -> A.SpannedName
tok_spanned_name tok = {
    let (kind, sp) = T.token_parts(tok)
    let (tag, payload) = T.kind_tag_and_payload(kind)
    let text = match payload {
        Some(w) => w
        None => match S.equal((tag, "With")) {
            true => "with"
            false => match S.equal((tag, "SyntaxKeyword")) {
                true => "syntax"
                false => ""
            }
        }
    }
    A.SpannedName(text, sp, A.SourceContext)
}

consume_tag : (List<T.Token>, String) -> (Bool, List<T.Token>)
consume_tag (tokens, expected) = match tokens {
    Cons(tok, rest) => match tok_tag_is((tok, expected)) {
        true => (true, rest)
        false => (false, tokens)
    }
    Nil => (false, Nil)
}

skip_line_ends : List<T.Token> -> List<T.Token>
skip_line_ends tokens = match tokens {
    Cons(tok, rest) => match tok_tag_is((tok, "LineEnd")) {
        true => skip_line_ends(rest)
        false => tokens
    }
    Nil => Nil
}

skip_to_line_end : List<T.Token> -> List<T.Token>
skip_to_line_end tokens = match tokens {
    Nil => Nil
    Cons(tok, rest) => match tok_tag_is((tok, "LineEnd")) {
        true => rest
        false => match tok_tag_is((tok, "EndOfFile")) {
            true => tokens
            false => skip_to_line_end(rest)
        }
    }
}
