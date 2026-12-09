//! Pre-resolution syntax-expansion boundary with hygiene context tracking.
import @builtin.integer as I
import @builtin.string as S
import @std.core.option (Option, None, Some)
import @std.data.list (List, Nil, Cons, append, length, reverse)
import @stage1.source (ByteSpan)
import @stage1.lex.token as T
import @stage1.parse.parser (parse)
import @stage1.surface.ast as A
import @stage1.surface.project (ProjectionOutcome, Projected, ProjectionFailed, ProjectionFailure, project)
import @stage1.expand.syntax_env (MatcherEnv, SelectedSyntax, SyntaxExport, SyntaxId, SyntaxDiagnostic, lookup_named_syntax, lookup_infix_syntax, is_reserved_syntax_name)

/// Audit record of one syntax expansion with its fresh introduction mark.
pub type ExpansionRecord = ExpansionRecord(SyntaxId, Int, ByteSpan)

/// Outcome of expanding a recovery-free `SurfaceModule` under an immutable `MatcherEnv`.
pub type ExpandOutcome =
    ExpandedModule(A.SurfaceModule, List<ExpansionRecord>)
    | ExpandFailed(List<SyntaxDiagnostic>)

/// End-to-end outcome of parsing, recovery-rejecting projection, and pre-resolution expansion.
pub type ParseExpandOutcome =
    ParseExpandOk(A.SurfaceModule, List<ExpansionRecord>)
    | ParseExpandProjectionFailed(ProjectionFailure)
    | ParseExpandSyntaxFailed(List<SyntaxDiagnostic>)

/// Runs CST parsing, recovery-rejecting projection, and pre-resolution syntax expansion.
/// Recovery-bearing CSTs fail at projection and never reach expansion (AD-0005).
pub parse_and_expand : (T.Lexed, MatcherEnv) -> ParseExpandOutcome
parse_and_expand (lexed, env) = match project(parse(lexed)) {
    ProjectionFailed(pf) => ParseExpandProjectionFailed(pf)
    Projected(surface) => match expand_module((surface, env)) {
        ExpandedModule(expanded, records) => ParseExpandOk(expanded, records)
        ExpandFailed(diags) => ParseExpandSyntaxFailed(diags)
    }
}

type ExpandState = ExpandState(Int, List<ExpansionRecord>, List<SyntaxDiagnostic>)

/// Expands all selected syntax invocations in a recovery-free `SurfaceModule` before name resolution.
pub expand_module : (A.SurfaceModule, MatcherEnv) -> ExpandOutcome
expand_module (surface, env) = {
    let A.SurfaceModule(header, decls, sp) = surface
    let st0 = ExpandState(1, Nil, Nil)
    let (new_decls, st1) = expand_decls((decls, env, st0, Nil))
    let ExpandState(_, records, diags) = st1
    match diags {
        Cons(_, _) => ExpandFailed(reverse(diags))
        Nil => ExpandedModule(A.SurfaceModule(header, reverse(new_decls), sp), reverse(records))
    }
}

add_diag : (ExpandState, SyntaxDiagnostic) -> ExpandState
add_diag (ExpandState(next_id, recs, diags), d) = ExpandState(next_id, recs, Cons(d, diags))

record_expansion : (ExpandState, SyntaxId, ByteSpan) -> (Int, ExpandState)
record_expansion (ExpandState(next_id, recs, diags), sid, sp) = {
    let st = ExpandState(I.add((next_id, 1)), Cons(ExpansionRecord(sid, next_id, sp), recs), diags)
    (next_id, st)
}

expand_decls : (List<A.Decl>, MatcherEnv, ExpandState, List<A.Decl>) -> (List<A.Decl>, ExpandState)
expand_decls (decls, env, st, acc) = match decls {
    Nil => (acc, st)
    Cons(d, rest) => {
        let (d2, st2) = expand_decl((d, env, st))
        expand_decls((rest, env, st2, Cons(d2, acc)))
    }
}

expand_decl : (A.Decl, MatcherEnv, ExpandState) -> (A.Decl, ExpandState)
expand_decl (decl, env, st) = match decl {
    A.DeclGlobal(vis, pres, name, params, exp_p, ty, reqs, contract, eqs, sp) => {
        let (eqs2, st2) = expand_equations((eqs, env, st, Nil))
        (A.DeclGlobal(vis, pres, name, params, exp_p, ty, reqs, contract, reverse(eqs2), sp), st2)
    }
    A.DeclImpl(vis, params, exp_p, head, prereqs, eqs, assumes, sp) => {
        let (eqs2, st2) = expand_equations((eqs, env, st, Nil))
        (A.DeclImpl(vis, params, exp_p, head, prereqs, reverse(eqs2), assumes, sp), st2)
    }
    A.DeclSyntaxInvocation(head, args, sp) => expand_decl_invocation((head, args, sp, env, st))
    _ => (decl, st)
}

expand_decl_invocation : (A.SpannedName, List<A.SyntaxArg>, ByteSpan, MatcherEnv, ExpandState) -> (A.Decl, ExpandState)
expand_decl_invocation (head, args, sp, env, st) = {
    let A.SpannedName(w, _, _) = head
    match lookup_named_syntax((env, w)) {
        None => (A.DeclSyntaxInvocation(head, args, sp), add_diag((st, SyntaxDiagnostic("syntax.unknown-syntax", sp, Nil))))
        Some(sel) => {
            let SelectedSyntax(exp, _, _, _) = sel
            let SyntaxExport(sid, _, _, _, _, rhs, _) = exp
            match rhs {
                A.SyntaxTransformer(_, tsp) => (A.DeclSyntaxInvocation(head, args, sp), add_diag((st, SyntaxDiagnostic("syntax.procedural-transformer-unsupported", sp, Cons(tsp, Nil)))))
                A.SyntaxTemplate(_, _) => {
                    let (_, st2) = record_expansion((st, sid, sp))
                    (A.DeclSyntaxInvocation(head, args, sp), st2)
                }
            }
        }
    }
}

expand_equations : (List<A.Equation>, MatcherEnv, ExpandState, List<A.Equation>) -> (List<A.Equation>, ExpandState)
expand_equations (eqs, env, st, acc) = match eqs {
    Nil => (acc, st)
    Cons(eq, rest) => {
        let A.Equation(name, pats, body, sp) = eq
        let (body2, st2) = expand_expr((body, env, st))
        expand_equations((rest, env, st2, Cons(A.Equation(name, pats, body2, sp), acc)))
    }
}

expand_expr : (A.Expr, MatcherEnv, ExpandState) -> (A.Expr, ExpandState)
expand_expr (expr, env, st) = match expr {
    A.ExprVar(ref) => expand_var_expr((ref, expr, env, st))
    A.ExprApp(f, a, sp) => expand_app_expr((f, a, sp, env, st))
    A.ExprInfix(op, l, r, sp, ctx) => expand_infix_expr((op, l, r, sp, ctx, env, st))
    A.ExprParen(inner, sp) => {
        let (inner2, st2) = expand_expr((inner, env, st))
        (A.ExprParen(inner2, sp), st2)
    }
    A.ExprTuple(items, sp) => {
        let (items2, st2) = expand_expr_list((items, env, st, Nil))
        (A.ExprTuple(reverse(items2), sp), st2)
    }
    A.ExprLambda(pats, ret, body, sp) => {
        let (body2, st2) = expand_expr((body, env, st))
        (A.ExprLambda(pats, ret, body2, sp), st2)
    }
    A.ExprBlock(items, res, sp) => expand_block_expr((items, res, sp, env, st))
    A.ExprMatch(scrut, arms, sp) => expand_match_expr((scrut, arms, sp, env, st))
    A.ExprScope(sname, body, sp) => {
        let (body2, st2) = expand_expr((body, env, st))
        (A.ExprScope(sname, body2, sp), st2)
    }
    A.ExprEffectRequest(inst, op, arg_opt, sp) => match arg_opt {
        None => (A.ExprEffectRequest(inst, op, None, sp), st)
        Some(a) => {
            let (a2, st2) = expand_expr((a, env, st))
            (A.ExprEffectRequest(inst, op, Some(a2), sp), st2)
        }
    }
    A.ExprEffectHandler(sels, preds, is_cont, runner, body, sp) => {
        let (runner2, st1) = expand_expr((runner, env, st))
        let (body2, st2) = expand_expr((body, env, st1))
        (A.ExprEffectHandler(sels, preds, is_cont, runner2, body2, sp), st2)
    }
    A.ExprSyntaxInvocation(head, args, sp) => expand_expr_invocation((head, args, sp, env, st))
    _ => (expr, st)
}

expand_var_expr : (A.NameRef, A.Expr, MatcherEnv, ExpandState) -> (A.Expr, ExpandState)
expand_var_expr (ref, orig, env, st) = match ref {
    A.Qualified(_, _, _) => (orig, st)
    A.Unqualified(sn) => {
        let A.SpannedName(w, sp, _) = sn
        match is_reserved_syntax_name((env, w)) {
            true => (orig, add_diag((st, SyntaxDiagnostic("syntax.invocation-mismatch", sp, Nil))))
            false => (orig, st)
        }
    }
}

expand_app_expr : (A.Expr, A.Expr, ByteSpan, MatcherEnv, ExpandState) -> (A.Expr, ExpandState)
expand_app_expr (f, a, sp, env, st) = {
    let (head_expr, spine) = flatten_app_spine((f, Cons(a, Nil)))
    match head_expr {
        A.ExprVar(A.Unqualified(sn)) => {
            let A.SpannedName(w, hsp, _) = sn
            match lookup_named_syntax((env, w)) {
                Some(sel) => expand_selected_prefix((sel, spine, sp, env, st))
                None => expand_ordinary_app((f, a, sp, env, st))
            }
        }
        _ => expand_ordinary_app((f, a, sp, env, st))
    }
}

expand_ordinary_app : (A.Expr, A.Expr, ByteSpan, MatcherEnv, ExpandState) -> (A.Expr, ExpandState)
expand_ordinary_app (f, a, sp, env, st) = {
    let (f2, st1) = expand_expr((f, env, st))
    let (a2, st2) = expand_expr((a, env, st1))
    (A.ExprApp(f2, a2, sp), st2)
}

flatten_app_spine : (A.Expr, List<A.Expr>) -> (A.Expr, List<A.Expr>)
flatten_app_spine (expr, acc) = match expr {
    A.ExprApp(f, a, _) => flatten_app_spine((f, Cons(a, acc)))
    _ => (expr, acc)
}

expand_selected_prefix : (SelectedSyntax, List<A.Expr>, ByteSpan, MatcherEnv, ExpandState) -> (A.Expr, ExpandState)
expand_selected_prefix (sel, args, sp, env, st) = {
    let SelectedSyntax(exp, _, _, _) = sel
    let SyntaxExport(sid, _, _, _, parts, rhs, _) = exp
    let expected_caps = count_matcher_captures(parts)
    match I.equal((length(args), expected_caps)) {
        false => (A.ExprUnit(sp), add_diag((st, SyntaxDiagnostic("syntax.invocation-mismatch", sp, Nil))))
        true => apply_syntax_rhs((sid, parts, rhs, args, sp, env, st))
    }
}

expand_expr_invocation : (A.SpannedName, List<A.SyntaxArg>, ByteSpan, MatcherEnv, ExpandState) -> (A.Expr, ExpandState)
expand_expr_invocation (head, args, sp, env, st) = {
    let A.SpannedName(w, _, _) = head
    match lookup_named_syntax((env, w)) {
        None => (A.ExprUnit(sp), add_diag((st, SyntaxDiagnostic("syntax.unknown-syntax", sp, Nil))))
        Some(sel) => {
            let SelectedSyntax(exp, _, _, _) = sel
            let SyntaxExport(sid, _, _, _, parts, rhs, _) = exp
            let expr_args = syntax_args_to_exprs((args, sp))
            apply_syntax_rhs((sid, parts, rhs, expr_args, sp, env, st))
        }
    }
}

expand_infix_expr : (A.InfixOp, A.Expr, A.Expr, ByteSpan, A.SyntaxContext, MatcherEnv, ExpandState) -> (A.Expr, ExpandState)
expand_infix_expr (op, l, r, sp, ctx, env, st) = match lookup_infix_syntax((env, op)) {
    None => {
        let (l2, st1) = expand_expr((l, env, st))
        let (r2, st2) = expand_expr((r, env, st1))
        (A.ExprInfix(op, l2, r2, sp, ctx), st2)
    }
    Some(sel) => {
        let SelectedSyntax(exp, _, _, _) = sel
        let SyntaxExport(sid, _, _, _, parts, rhs, _) = exp
        apply_syntax_rhs((sid, parts, rhs, Cons(l, Cons(r, Nil)), sp, env, st))
    }
}

apply_syntax_rhs : (SyntaxId, List<A.SyntaxMatcherPart>, A.SyntaxRhs, List<A.Expr>, ByteSpan, MatcherEnv, ExpandState) -> (A.Expr, ExpandState)
apply_syntax_rhs (sid, parts, rhs, args, sp, env, st) = match rhs {
    A.SyntaxTransformer(_, tsp) => (A.ExprUnit(sp), add_diag((st, SyntaxDiagnostic("syntax.procedural-transformer-unsupported", sp, Cons(tsp, Nil)))))
    A.SyntaxTemplate(template_tokens, _) => {
        let (intro_id, st1) = record_expansion((st, sid, sp))
        let SyntaxId(def_mod, _) = sid
        let def_ctx = A.DefinitionContext(def_mod, intro_id)
        let cap_names = collect_capture_names(parts)
        let bindings = zip_captures((cap_names, args))
        let instantiated = instantiate_template((template_tokens, bindings, def_ctx, sp))
        expand_expr((instantiated, env, st1))
    }
}

type CaptureBinding = CaptureBinding(String, A.Expr)

count_matcher_captures : List<A.SyntaxMatcherPart> -> Int
count_matcher_captures parts = count_captures_acc((parts, 0))

count_captures_acc : (List<A.SyntaxMatcherPart>, Int) -> Int
count_captures_acc (parts, acc) = match parts {
    Nil => acc
    Cons(p, rest) => match p {
        A.MatcherCapture(_, _, _) => count_captures_acc((rest, I.add((acc, 1))))
        _ => count_captures_acc((rest, acc))
    }
}

collect_capture_names : List<A.SyntaxMatcherPart> -> List<String>
collect_capture_names parts = reverse(collect_capture_names_acc((parts, Nil)))

collect_capture_names_acc : (List<A.SyntaxMatcherPart>, List<String>) -> List<String>
collect_capture_names_acc (parts, acc) = match parts {
    Nil => acc
    Cons(p, rest) => match p {
        A.MatcherCapture(sn, _, _) => {
            let A.SpannedName(w, _, _) = sn
            collect_capture_names_acc((rest, Cons(w, acc)))
        }
        _ => collect_capture_names_acc((rest, acc))
    }
}

zip_captures : (List<String>, List<A.Expr>) -> List<CaptureBinding>
zip_captures (names, args) = match names {
    Nil => Nil
    Cons(n, nrest) => match args {
        Nil => Nil
        Cons(a, arest) => Cons(CaptureBinding(n, a), zip_captures((nrest, arest)))
    }
}

lookup_capture : (List<CaptureBinding>, String) -> Option<A.Expr>
lookup_capture (bindings, name) = match bindings {
    Nil => None
    Cons(b, rest) => {
        let CaptureBinding(bn, expr) = b
        match S.equal((bn, name)) {
            true => Some(expr)
            false => lookup_capture((rest, name))
        }
    }
}

/// Instantiates a simple template token stream into a hygiene-tagged expression,
/// preserving caller context on spliced captures and tagging template literals with `def_ctx`.
instantiate_template : (List<A.SurfaceToken>, List<CaptureBinding>, A.SyntaxContext, ByteSpan) -> A.Expr
instantiate_template (tokens, bindings, def_ctx, sp) = {
    let atoms = instantiate_atoms((tokens, bindings, def_ctx, Nil))
    fold_template_atoms((reverse(atoms), sp))
}

instantiate_atoms : (List<A.SurfaceToken>, List<CaptureBinding>, A.SyntaxContext, List<A.Expr>) -> List<A.Expr>
instantiate_atoms (tokens, bindings, def_ctx, acc) = match tokens {
    Nil => acc
    Cons(st, rest) => {
        let A.SurfaceToken(kind, tsp, _) = st
        let (tag, payload) = T.kind_tag_and_payload(kind)
        match S.equal((tag, "Dollar")) {
            true => instantiate_splice((rest, bindings, def_ctx, tsp, acc))
            false => instantiate_atoms((rest, bindings, def_ctx, push_literal_atom((tag, payload, tsp, def_ctx, acc))))
        }
    }
}

instantiate_splice : (List<A.SurfaceToken>, List<CaptureBinding>, A.SyntaxContext, ByteSpan, List<A.Expr>) -> List<A.Expr>
instantiate_splice (rest, bindings, def_ctx, tsp, acc) = match rest {
    Nil => acc
    Cons(nt, rest2) => {
        let A.SurfaceToken(nkind, _, _) = nt
        let (_, npayload) = T.kind_tag_and_payload(nkind)
        let spliced = match npayload {
            Some(cap_name) => match lookup_capture((bindings, cap_name)) {
                Some(expr) => A.ExprParen(expr, tsp)
                None => A.ExprUnit(tsp)
            }
            None => A.ExprUnit(tsp)
        }
        instantiate_atoms((rest2, bindings, def_ctx, Cons(spliced, acc)))
    }
}

push_literal_atom : (String, Option<String>, ByteSpan, A.SyntaxContext, List<A.Expr>) -> List<A.Expr>
push_literal_atom (tag, payload, tsp, def_ctx, acc) = match S.equal((tag, "Identifier")) {
    true => Cons(A.ExprVar(A.Unqualified(A.SpannedName(opt_s(payload), tsp, def_ctx))), acc)
    false => match S.equal((tag, "UpperIdentifier")) {
        true => Cons(A.ExprVar(A.Unqualified(A.SpannedName(opt_s(payload), tsp, def_ctx))), acc)
        false => push_literal_atom_1((tag, payload, tsp, acc))
    }
}

push_literal_atom_1 : (String, Option<String>, ByteSpan, List<A.Expr>) -> List<A.Expr>
push_literal_atom_1 (tag, payload, tsp, acc) = match S.equal((tag, "Integer")) {
    true => Cons(A.ExprInt(opt_s(payload), tsp), acc)
    false => match S.equal((tag, "True")) {
        true => Cons(A.ExprBool(true, tsp), acc)
        false => match S.equal((tag, "False")) {
            true => Cons(A.ExprBool(false, tsp), acc)
            false => acc
        }
    }
}

fold_template_atoms : (List<A.Expr>, ByteSpan) -> A.Expr
fold_template_atoms (atoms, sp) = match atoms {
    Nil => A.ExprUnit(sp)
    Cons(first, rest) => fold_app_atoms((first, rest, sp))
}

fold_app_atoms : (A.Expr, List<A.Expr>, ByteSpan) -> A.Expr
fold_app_atoms (head, rest, sp) = match rest {
    Nil => head
    Cons(arg, tail) => fold_app_atoms((A.ExprApp(head, arg, sp), tail, sp))
}

syntax_args_to_exprs : (List<A.SyntaxArg>, ByteSpan) -> List<A.Expr>
syntax_args_to_exprs (args, sp) = reverse(syntax_args_to_exprs_acc((args, sp, Nil)))

syntax_args_to_exprs_acc : (List<A.SyntaxArg>, ByteSpan, List<A.Expr>) -> List<A.Expr>
syntax_args_to_exprs_acc (args, sp, acc) = match args {
    Nil => acc
    Cons(arg, rest) => match arg {
        A.SyntaxArgExpr(e, _) => syntax_args_to_exprs_acc((rest, sp, Cons(e, acc)))
        A.SyntaxArgIdent(sn) => syntax_args_to_exprs_acc((rest, sp, Cons(A.ExprVar(A.Unqualified(sn)), acc)))
        _ => syntax_args_to_exprs_acc((rest, sp, Cons(A.ExprUnit(sp), acc)))
    }
}

expand_expr_list : (List<A.Expr>, MatcherEnv, ExpandState, List<A.Expr>) -> (List<A.Expr>, ExpandState)
expand_expr_list (exprs, env, st, acc) = match exprs {
    Nil => (acc, st)
    Cons(e, rest) => {
        let (e2, st2) = expand_expr((e, env, st))
        expand_expr_list((rest, env, st2, Cons(e2, acc)))
    }
}

expand_block_expr : (List<A.BlockItem>, A.Expr, ByteSpan, MatcherEnv, ExpandState) -> (A.Expr, ExpandState)
expand_block_expr (items, res, sp, env, st) = {
    let (items2, st1) = expand_block_items((items, env, st, Nil))
    let (res2, st2) = expand_expr((res, env, st1))
    (A.ExprBlock(reverse(items2), res2, sp), st2)
}

expand_block_items : (List<A.BlockItem>, MatcherEnv, ExpandState, List<A.BlockItem>) -> (List<A.BlockItem>, ExpandState)
expand_block_items (items, env, st, acc) = match items {
    Nil => (acc, st)
    Cons(item, rest) => {
        let (item2, st2) = expand_block_item((item, env, st))
        expand_block_items((rest, env, st2, Cons(item2, acc)))
    }
}

expand_block_item : (A.BlockItem, MatcherEnv, ExpandState) -> (A.BlockItem, ExpandState)
expand_block_item (item, env, st) = match item {
    A.BlockLet(pat, ann, rhs, sp) => {
        let (rhs2, st2) = expand_expr((rhs, env, st))
        (A.BlockLet(pat, ann, rhs2, sp), st2)
    }
    A.BlockLetRec(members, sp) => {
        let (members2, st2) = expand_rec_members((members, env, st, Nil))
        (A.BlockLetRec(reverse(members2), sp), st2)
    }
    A.BlockLexicalEvidence(head, eqs, sp) => {
        let (eqs2, st2) = expand_equations((eqs, env, st, Nil))
        (A.BlockLexicalEvidence(head, reverse(eqs2), sp), st2)
    }
    _ => (item, st)
}

expand_rec_members : (List<A.RecBinding>, MatcherEnv, ExpandState, List<A.RecBinding>) -> (List<A.RecBinding>, ExpandState)
expand_rec_members (members, env, st, acc) = match members {
    Nil => (acc, st)
    Cons(m, rest) => {
        let A.RecBinding(name, ann, rhs, sp) = m
        let (rhs2, st2) = expand_expr((rhs, env, st))
        expand_rec_members((rest, env, st2, Cons(A.RecBinding(name, ann, rhs2, sp), acc)))
    }
}

expand_match_expr : (A.Expr, List<A.MatchArm>, ByteSpan, MatcherEnv, ExpandState) -> (A.Expr, ExpandState)
expand_match_expr (scrut, arms, sp, env, st) = {
    let (scrut2, st1) = expand_expr((scrut, env, st))
    let (arms2, st2) = expand_match_arms((arms, env, st1, Nil))
    (A.ExprMatch(scrut2, reverse(arms2), sp), st2)
}

expand_match_arms : (List<A.MatchArm>, MatcherEnv, ExpandState, List<A.MatchArm>) -> (List<A.MatchArm>, ExpandState)
expand_match_arms (arms, env, st, acc) = match arms {
    Nil => (acc, st)
    Cons(arm, rest) => {
        let A.MatchArm(pat, body, sp) = arm
        let (body2, st2) = expand_expr((body, env, st))
        expand_match_arms((rest, env, st2, Cons(A.MatchArm(pat, body2, sp), acc)))
    }
}

opt_s : Option<String> -> String
opt_s opt = match opt {
    Some(s) => s
    None => ""
}
