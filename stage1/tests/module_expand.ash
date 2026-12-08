//! Pure tests for module header discovery, acyclic graphs, and pre-resolution syntax expansion.
import @builtin.integer as I
import @builtin.string as S
import @std.core.option (Option, None, Some)
import @std.data.list (List, Nil, Cons, length)
import @stage1.source (ByteSpan)
import @stage1.lex.token as T
import @stage1.lex.lexer (lex_string)
import @stage1.surface.ast as A
import @stage1.module.header (CanonicalModulePath, RootedModule, BuiltinModule, AshPreludeModule, RootConfig, ModuleDiagnostic, DiscoveredHeader, HeaderOutcome, HeaderOk, HeaderFailed, ModuleNode, ModuleGraph, GraphOutcome, GraphOk, GraphFailed, validate_root_configs, discover_header, build_module_graph, canonical_path_equal)
import @stage1.expand.syntax_env (SyntaxId, SyntaxExport, DependencySyntaxTable, SelectedSyntax, MatcherEnv, SyntaxDiagnostic, MatcherEnvOutcome, MatcherEnvOk, MatcherEnvFailed, empty_matcher_env, is_reserved_syntax_name, build_matcher_env)
import @stage1.expand.expand (ExpansionRecord, ParseExpandOutcome, ParseExpandOk, ParseExpandProjectionFailed, ParseExpandSyntaxFailed, parse_and_expand)

both : (Bool, Bool) -> Bool
both (true, true) = true
both _ = false

test_header_and_reserved_roots : Unit -> Bool
test_header_and_reserved_roots () = {
    let bad_root = match validate_root_configs(Cons(RootConfig("builtin", "/tmp"), Nil)) {
        Some(ModuleDiagnostic(r, _, _)) => S.equal((r, "invocation.reserved-root"))
        None => false
    }
    let bad_foreign = match discover_header((lex_string("import @foreign.c as C\n"), Nil)) {
        HeaderFailed(Cons(ModuleDiagnostic(r, _, _), _)) => S.equal((r, "module.unknown-foreign"))
        _ => false
    }
    let with_prelude = match discover_header((lex_string("import math as Math\nmain = 1\n"), Nil)) {
        HeaderOk(DiscoveredHeader(None, true, imps, deps, _)) => both((I.equal((length(imps), 1)), I.equal((length(deps), 2))))
        _ => false
    }
    let no_prelude = match discover_header((lex_string("no prelude\nimport @builtin.integer as I\n"), Nil)) {
        HeaderOk(DiscoveredHeader(Some(_), false, imps, deps, _)) => both((I.equal((length(imps), 1)), I.equal((length(deps), 1))))
        _ => false
    }
    both((both((bad_root, bad_foreign)), both((with_prelude, no_prelude))))
}

test_module_graph_order_and_cycle : Unit -> Bool
test_module_graph_order_and_cycle () = {
    let a = RootedModule("", Cons("a", Nil))
    let b = RootedModule("", Cons("b", Nil))
    let ok_acyclic = match build_module_graph(Cons(ModuleNode(a, Cons(b, Nil)), Cons(ModuleNode(b, Nil), Nil))) {
        GraphOk(ModuleGraph(Cons(first, Cons(second, Nil)))) => both((canonical_path_equal((first, b)), canonical_path_equal((second, a))))
        _ => false
    }
    let ok_cycle = match build_module_graph(Cons(ModuleNode(a, Cons(b, Nil)), Cons(ModuleNode(b, Cons(a, Nil)), Nil))) {
        GraphFailed(ModuleDiagnostic(r, _, _)) => S.equal((r, "module.import-cycle"))
        _ => false
    }
    both((ok_acyclic, ok_cycle))
}

test_matcher_env_and_expansion : Unit -> Bool
test_matcher_env_and_expansion () = {
    let forms_path = RootedModule("", Cons("forms", Nil))
    let sp = ByteSpan(0, 1)
    let cap_x = A.MatcherCapture(A.SpannedName("x", sp, A.SourceContext), A.CaptureExpr, sp)
    let tmpl_toks = Cons(A.SurfaceToken(T.Identifier("helper"), sp, A.SourceContext), Cons(A.SurfaceToken(T.Dollar, sp, A.SourceContext), Cons(A.SurfaceToken(T.Identifier("x"), sp, A.SourceContext), Nil)))
    let wrap_exp = SyntaxExport(SyntaxId(2, 1), forms_path, A.SyntaxPrefix, "wrap", Cons(cap_x, Nil), A.SyntaxTemplate(tmpl_toks, sp), sp)
    let proc_exp = SyntaxExport(SyntaxId(2, 2), forms_path, A.SyntaxPrefix, "proc", Cons(cap_x, Nil), A.SyntaxTransformer(A.SpannedName("tr", sp, A.SourceContext), sp), sp)
    let dep_tables = Cons(DependencySyntaxTable(forms_path, Cons(wrap_exp, Cons(proc_exp, Nil))), Nil)
    let imp_wrap = A.ImportDecl(false, A.RelativePath(Cons(A.SpannedName("forms", sp, A.SourceContext), Nil), sp), A.TargetedImport(Cons(A.ImportSyntax(A.SpannedName("wrap", sp, A.SourceContext), None, sp), Nil)), sp)
    let imp_pub_syn = A.ImportDecl(true, A.RelativePath(Cons(A.SpannedName("forms", sp, A.SourceContext), Nil), sp), A.TargetedImport(Cons(A.ImportSyntax(A.SpannedName("wrap", sp, A.SourceContext), None, sp), Nil)), sp)
    let pub_rejected = match build_matcher_env((Cons(imp_pub_syn, Nil), Nil, Nil, dep_tables)) {
        MatcherEnvFailed(Cons(SyntaxDiagnostic(r, _, _), _)) => S.equal((r, "syntax.public-reexport-forbidden"))
        _ => false
    }
    let env_ok = match build_matcher_env((Cons(imp_wrap, Nil), Nil, Nil, dep_tables)) {
        MatcherEnvFailed(_) => false
        MatcherEnvOk(env) => {
            let reserved = is_reserved_syntax_name((env, "wrap"))
            let expanded_ok = match parse_and_expand((lex_string("f : Int -> Int\nf y = wrap y\n"), env)) {
                ParseExpandOk(_, recs) => I.equal((length(recs), 1))
                _ => false
            }
            let no_fallback = match parse_and_expand((lex_string("f : Int -> Int\nf y = wrap\n"), env)) {
                ParseExpandSyntaxFailed(Cons(SyntaxDiagnostic(r, _, _), _)) => S.equal((r, "syntax.invocation-mismatch"))
                _ => false
            }
            let recovery_blocked = match parse_and_expand((lex_string("f : Int\nf =\n"), env)) {
                ParseExpandProjectionFailed(_) => true
                _ => false
            }
            both((both((reserved, expanded_ok)), both((no_fallback, recovery_blocked))))
        }
    }
    let imp_proc = A.ImportDecl(false, A.RelativePath(Cons(A.SpannedName("forms", sp, A.SourceContext), Nil), sp), A.TargetedImport(Cons(A.ImportSyntax(A.SpannedName("proc", sp, A.SourceContext), None, sp), Nil)), sp)
    let proc_gated = match build_matcher_env((Cons(imp_proc, Nil), Nil, Nil, dep_tables)) {
        MatcherEnvOk(env) => match parse_and_expand((lex_string("f : Int -> Int\nf y = proc y\n"), env)) {
            ParseExpandSyntaxFailed(Cons(SyntaxDiagnostic(r, _, _), _)) => S.equal((r, "syntax.procedural-transformer-unsupported"))
            _ => false
        }
        MatcherEnvFailed(_) => false
    }
    both((both((pub_rejected, env_ok)), proc_gated))
}

main : Unit -> Bool
main () = {
    let ok = true
    let ok = both((ok, test_header_and_reserved_roots ()))
    let ok = both((ok, test_module_graph_order_and_cycle ()))
    let ok = both((ok, test_matcher_env_and_expansion ()))
    ok
}
