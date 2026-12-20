//! Pre-resolution syntax-expansion boundary with hygiene context tracking.
import @builtin.integer as I
import @builtin.string as S
import @std.core.option (Option, None, Some)
import @std.core.ord (Ordering, Lt, compare_int)
import @std.data.list (List, Nil, Cons, append, reverse)
import @stage1.source (ByteSpan)
import @stage1.lex.token as T
import @stage1.parse.parser (parse_with_matchers, parse_expression_fragment)
import @stage1.parse.cst as CST
import @stage1.surface.project_expr (project_expression_fragment)
import @stage1.surface.ast as A
import @stage1.surface.project (ProjectionOutcome, Projected, ProjectionFailed, ProjectionFailure, project)
import @stage1.expand.syntax_env (MatcherEnv, SelectedSyntax, SyntaxExport, SyntaxId, SyntaxDiagnostic)
import @stage1.expand.syntax_env as SE
import @stage1.expand.compiled as SC
import @stage1.expand.host as Host
import @stage1.expand.template as Template
import @stage1.eval.machine as M
import @stage1.eval.value as V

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
parse_and_expand (lexed, env) = match project(parse_with_matchers((lexed, env))) {
    ProjectionFailed(pf) => ParseExpandProjectionFailed(pf)
    Projected(surface) => match expand_module((surface, env)) {
        ExpandedModule(expanded, records) => ParseExpandOk(expanded, records)
        ExpandFailed(diags) => ParseExpandSyntaxFailed(diags)
    }
}

type ExpandState = ExpandState(Int, List<ExpansionRecord>, List<SyntaxDiagnostic>, List<SC.CheckedSyntax>)

/// Expands all selected syntax invocations in a recovery-free `SurfaceModule` before name resolution.
pub expand_module : (A.SurfaceModule, MatcherEnv) -> ExpandOutcome
expand_module (surface, env) = expand_checked_module((surface, env, Nil))

pub expand_checked_module : (A.SurfaceModule, MatcherEnv, List<SC.CheckedSyntax>) -> ExpandOutcome
expand_checked_module (surface, env, published_syntax) = {
    let A.SurfaceModule(header, decls, sp) = surface
    let st0 = ExpandState(1, Nil, Nil, published_syntax)
    let (new_decls, st1) = expand_decls((decls, env, st0, Nil))
    let ExpandState(_, records, diags, _) = st1
    match diags {
        Cons(_, _) => ExpandFailed(reverse(diags))
        Nil => ExpandedModule(A.SurfaceModule(header, reverse(new_decls), sp), reverse(records))
    }
}

add_diag : (ExpandState, SyntaxDiagnostic) -> ExpandState
add_diag (ExpandState(next_id, recs, diags, published_syntax), d) = ExpandState(next_id, recs, Cons(d, diags), published_syntax)

record_expansion : (ExpandState, SyntaxId, ByteSpan) -> (Int, ExpandState)
record_expansion (ExpandState(next_id, recs, diags, published_syntax), sid, sp) = {
    let st = ExpandState(I.add((next_id, 1)), Cons(ExpansionRecord(sid, next_id, sp), recs), diags, published_syntax)
    (next_id, st)
}

expand_decls : (List<A.Decl>, MatcherEnv, ExpandState, List<A.Decl>) -> (List<A.Decl>, ExpandState)
expand_decls (decls, env, st, acc) = match decls {
    Nil => (acc, st)
    Cons(A.DeclDeriving(subject, tokens, derives, subject_span), rest) => {
        let request = DeriveSubject(subject, tokens, subject_span)
        let (generated, next) = expand_derives((request, derives, env, st))
        expand_decls((Cons(subject, append((generated, rest))), env, next, acc))
    }
    Cons(A.DeclSyntaxInvocation(head, args, span), rest) => {
        let (generated, next) = expand_decl_invocation((head, args, span, env, st))
        expand_decls((append((generated, rest)), env, next, acc))
    }
    Cons(d, rest) => {
        let (expanded, next) = expand_decl((d, env, st))
        expand_decls((rest, env, next, Cons(expanded, acc)))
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
    _ => (decl, st)
}

expand_decl_invocation : (A.SpannedName, List<A.SyntaxArg>, ByteSpan, MatcherEnv, ExpandState) -> (List<A.Decl>, ExpandState)
expand_decl_invocation (head, args, span, env, st) = {
    let A.SpannedName(name, _, context) = head
    match SE.lookup_named_syntax_context((env, name, token_context(context))) {
        None => (Nil, add_diag((st, SyntaxDiagnostic("syntax.unknown-syntax", span, Nil))))
        Some(SelectedSyntax(exp, _, _, _)) => {
            let (output, updated) = expand_syntax_tokens((exp, args, span, context, env, st))
            match output {
                None => (Nil, updated)
                Some(tokens) => admit_generated_decls((tokens, span, env, updated))
            }
        }
    }
}

type DeriveSubject = DeriveSubject(A.Decl, List<A.SurfaceToken>, ByteSpan)

expand_derives : (DeriveSubject, List<A.SpannedName>, MatcherEnv, ExpandState) -> (List<A.Decl>, ExpandState)
expand_derives (subject, derives, env, st) = match derives {
    Nil => (Nil, st)
    Cons(head, rest) => {
        let A.SpannedName(name, span, context) = head
        match SE.lookup_named_syntax_context((env, name, token_context(context))) {
            Some(SelectedSyntax(exp, _, _, _)) => expand_derive_and_rest((exp, head, subject, rest, env, st))
            None => (Nil, add_diag((st, SyntaxDiagnostic("syntax.unknown-syntax", span, Nil))))
        }
    }
}

expand_derive_and_rest : (SyntaxExport, A.SpannedName, DeriveSubject, List<A.SpannedName>, MatcherEnv, ExpandState) -> (List<A.Decl>, ExpandState)
expand_derive_and_rest (exp, head, subject, rest, env, st) = {
    let SyntaxExport(_, _, style, _, parts, _, _) = exp
    let A.SpannedName(_, span, context) = head
    match style {
        A.SyntaxDeriveStyle => {
            let args = derive_arguments((subject, parts))
            let (output, expanded) = expand_syntax_tokens((exp, args, span, context, env, st))
            match output {
                None => (Nil, expanded)
                Some(tokens) => {
                    let (generated, admitted) = admit_generated_decls((tokens, span, env, expanded))
                    let ExpandState(_, _, diagnostics, _) = admitted
                    match diagnostics {
                        Cons(_, _) => (Nil, admitted)
                        Nil => {
                            let (more, next) = expand_derives((subject, rest, env, admitted))
                            (append((generated, more)), next)
                        }
                    }
                }
            }
        }
        _ => (Nil, add_diag((st, SyntaxDiagnostic("syntax.unknown-syntax", span, Nil))))
    }
}

derive_arguments : (DeriveSubject, List<A.SyntaxMatcherPart>) -> List<A.SyntaxArg>
derive_arguments (DeriveSubject(subject, tokens, span), parts) = {
    let declaration = A.SyntaxArgDecl(tokens, span)
    match parts {
        Nil => Cons(declaration, Nil)
        Cons(_, _) => match subject {
            A.DeclType(_, _, name, _, _, _, _) => Cons(declaration, Cons(A.SyntaxArgIdent(name), Nil))
            A.DeclNewtype(_, _, name, _, _, _, _, _) => Cons(declaration, Cons(A.SyntaxArgIdent(name), Nil))
            _ => Cons(declaration, Nil)
        }
    }
}

admit_generated_decls : (List<A.SurfaceToken>, ByteSpan, MatcherEnv, ExpandState) -> (List<A.Decl>, ExpandState)
admit_generated_decls (tokens, span, env, st) = {
    let terminated = terminate_declarations((tokens, span))
    let parsed = parse_with_matchers((T.Lexed(output_tokens((terminated, span)), Nil), env))
    match project(parsed) {
        Projected(A.SurfaceModule(A.ModuleHeader(None, Nil), decls, _)) => match has_syntax_declaration(decls) {
            true => (Nil, add_diag((st, SyntaxDiagnostic("parse.unexpected-token", span, Nil))))
            false => (decls, st)
        }
        Projected(_) => (Nil, add_diag((st, SyntaxDiagnostic("parse.unexpected-token", span, Nil))))
        _ => (Nil, add_diag((st, SyntaxDiagnostic("syntax.invalid-output", span, Nil))))
    }
}

trim_leading_line_ends : List<A.SurfaceToken> -> List<A.SurfaceToken>
trim_leading_line_ends tokens = match tokens {
    Cons(A.SurfaceToken(T.LineEnd, _, _), rest) => trim_leading_line_ends(rest)
    _ => tokens
}

terminate_declarations : (List<A.SurfaceToken>, ByteSpan) -> List<A.SurfaceToken>
terminate_declarations (tokens, span) = {
    let trimmed = trim_leading_line_ends(tokens)
    match reverse(trimmed) {
        Nil => trimmed
        Cons(A.SurfaceToken(T.LineEnd, _, _), _) => trimmed
        Cons(_, _) => append((trimmed, Cons(A.SurfaceToken(T.LineEnd, span, A.SourceContext), Nil)))
    }
}

has_syntax_declaration : List<A.Decl> -> Bool
has_syntax_declaration decls = match decls {
    Nil => false
    Cons(A.DeclSyntax(_, _, _, _, _, _), _) => true
    Cons(_, rest) => has_syntax_declaration(rest)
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
    A.ExprApp(f, a, sp) => expand_ordinary_app((f, a, sp, env, st))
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
    A.ExprSyntaxQuote(parts, sp) => {
        let (expanded, next) = expand_quote_parts((parts, env, st, Nil))
        (A.ExprSyntaxQuote(reverse(expanded), sp), next)
    }
    A.ExprSyntaxInfix(op, left, right, span, context) => {
        match SE.lookup_infix_syntax_context((env, op, token_context(context))) {
            Some(SelectedSyntax(exp, _, _, _)) => expand_captured_invocation((exp, Cons(left, Cons(right, Nil)), span, context, env, st))
            None => expansion_failure((st, span, "syntax.unknown-syntax"))
        }
    }
    _ => (expr, st)
}

expand_quote_parts : (List<A.QuotePart>, MatcherEnv, ExpandState, List<A.QuotePart>) -> (List<A.QuotePart>, ExpandState)
expand_quote_parts (parts, env, st, acc) = match parts {
    Nil => (acc, st)
    Cons(A.QuoteSplice(expr), rest) => {
        let (expanded, next) = expand_expr((expr, env, st))
        expand_quote_parts((rest, env, next, Cons(A.QuoteSplice(expanded), acc)))
    }
    Cons(part, rest) => expand_quote_parts((rest, env, st, Cons(part, acc)))
}

expand_ordinary_app : (A.Expr, A.Expr, ByteSpan, MatcherEnv, ExpandState) -> (A.Expr, ExpandState)
expand_ordinary_app (f, a, sp, env, st) = {
    let (f2, st1) = expand_expr((f, env, st))
    let (a2, st2) = expand_expr((a, env, st1))
    (A.ExprApp(f2, a2, sp), st2)
}

expand_expr_invocation : (A.SpannedName, List<A.SyntaxArg>, ByteSpan, MatcherEnv, ExpandState) -> (A.Expr, ExpandState)
expand_expr_invocation (head, args, sp, env, st) = {
    let A.SpannedName(w, _, context) = head
    match SE.lookup_named_syntax_context((env, w, token_context(context))) {
        None => (A.ExprUnit(sp), add_diag((st, SyntaxDiagnostic("syntax.unknown-syntax", sp, Nil))))
        Some(sel) => {
            let SelectedSyntax(exp, _, _, _) = sel
            expand_captured_invocation((exp, args, sp, context, env, st))
        }
    }
}

expand_captured_invocation : (SyntaxExport, List<A.SyntaxArg>, ByteSpan, A.SyntaxContext, MatcherEnv, ExpandState) -> (A.Expr, ExpandState)
expand_captured_invocation (exp, args, span, context, env, st) = {
    let (output, updated) = expand_syntax_tokens((exp, args, span, context, env, st))
    match output {
        None => (A.ExprUnit(span), updated)
        Some(tokens) => expand_generated_expression((tokens, span, env, updated, expansion_definition((exp, st))))
    }
}

expand_syntax_tokens : (SyntaxExport, List<A.SyntaxArg>, ByteSpan, A.SyntaxContext, MatcherEnv, ExpandState) -> (Option<List<A.SurfaceToken>>, ExpandState)
expand_syntax_tokens (exp, args, span, caller, env, st) = {
    let SyntaxExport(sid, _, style, _, parts, rhs, definition) = exp
    let ExpandState(next, _, _, modules) = st
    match compare_int((next, 256)) {
        Lt => {
            let (mark, updated) = record_expansion((st, sid, span))
            let SyntaxId(owner, _) = sid
            let context = A.DefinitionContext(owner, mark, None)
            match rhs {
                A.SyntaxTemplate(tokens, _) => match Template.render((style, parts, args, tokens, context, span)) {
                    Some(rendered) => (Some(rendered), updated)
                    None => (None, add_diag((updated, SyntaxDiagnostic("syntax.invalid-template", span, Nil))))
                }
                A.SyntaxTransformer(_, _) => match SC.find_transformer((sid, modules)) {
                    None => (None, add_diag((updated, SyntaxDiagnostic("syntax.invalid-transformer", span, Nil))))
                    Some(transformer) => execute_transformer((transformer, args, span, definition, context, env, caller, updated))
                }
            }
        }
        _ => (None, add_diag((st, SE.SyntaxResourceDiagnostic)))
    }
}

execute_transformer : (SC.Transformer, List<A.SyntaxArg>, ByteSpan, ByteSpan, A.SyntaxContext, MatcherEnv, A.SyntaxContext, ExpandState) -> (Option<List<A.SurfaceToken>>, ExpandState)
execute_transformer (transformer, args, span, definition, context, env, caller, st) = {
    let SC.Transformer(_, binder, validated, file) = transformer
    let input = Host.make_input((capture_list(args), span, definition, context, env, caller))
    let result = M.eval_transformer((validated, binder, input, span, 100000))
    finish_transformer((result, span, definition, file, context, st))
}

finish_transformer : (V.EvalOutcome, ByteSpan, ByteSpan, String, A.SyntaxContext, ExpandState) -> (Option<List<A.SurfaceToken>>, ExpandState)
finish_transformer (outcome, span, definition, file, context, st) = match outcome {
    V.EvalFailed(_, _, _) => (None, add_diag((st, SyntaxDiagnostic("syntax.transformer-failed", span, Nil))))
    V.EvalOk(value, _, _) => match Host.decode_result((value, span, context)) {
        Host.HostExpanded(tokens) => (Some(tokens), record_token_owners((tokens, span, st)))
        Host.HostAuthoredRejection(message, primary, from_definition, related) => {
            let provider = match from_definition {
                true => Some(file)
                false => None
            }
            (None, add_diag((st, SE.SyntaxAuthoredDiagnostic(message, provider, primary, related))))
        }
        Host.HostRejected(reason, primary) => (None, add_diag((st, transformer_diagnostic((reason, primary, file, definition, span)))))
    }
}

record_token_owners : (List<A.SurfaceToken>, ByteSpan, ExpandState) -> ExpandState
record_token_owners (tokens, span, st) = match tokens {
    Nil => st
    Cons(A.SurfaceToken(_, _, ctx), rest) => match ctx {
        A.DefinitionContext(owner, _, _) => {
            let ExpandState(next, records, diags, modules) = st
            let st1 = ExpandState(next, Cons(ExpansionRecord(SyntaxId(owner, 0), 0, span), records), diags, modules)
            record_token_owners((rest, span, st1))
        }
        _ => record_token_owners((rest, span, st))
    }
}

expansion_failure : (ExpandState, ByteSpan, String) -> (A.Expr, ExpandState)
expansion_failure (st, span, code) = (A.ExprUnit(span), add_diag((st, SyntaxDiagnostic(code, span, Nil))))

expand_generated_expression : (List<A.SurfaceToken>, ByteSpan, MatcherEnv, ExpandState, Option<(String, ByteSpan)>) -> (A.Expr, ExpandState)
expand_generated_expression (tokens, span, env, st, provider) = {
    let lexed = T.Lexed(output_tokens((tokens, span)), Nil)
    let parsed = parse_expression_fragment((lexed, env))
    match project_expression_fragment(parsed) {
        Some(expr) => expand_expr((expr, env, st))
        None => (A.ExprUnit(span), add_diags((st, generated_expression_failures((parsed, tokens, span, provider)))))
    }
}

add_diags : (ExpandState, List<SyntaxDiagnostic>) -> ExpandState
add_diags (st, ds) = match ds {
    Nil => st
    Cons(d, rest) => add_diags((add_diag((st, d)), rest))
}

expansion_definition : (SyntaxExport, ExpandState) -> Option<(String, ByteSpan)>
expansion_definition (exp, st) = {
    let SyntaxExport(sid, _, _, _, _, _, definition) = exp
    let ExpandState(_, _, _, modules) = st
    match SC.find_transformer((sid, modules)) {
        Some(SC.Transformer(_, _, _, file)) => Some((file, definition))
        None => None
    }
}

generated_expression_failures : (CST.Parsed, List<A.SurfaceToken>, ByteSpan, Option<(String, ByteSpan)>) -> List<SyntaxDiagnostic>
generated_expression_failures (parsed, tokens, invocation, provider) = {
    let CST.Parsed(_, _, diags, _, _) = parsed
    match diags {
        Nil => Cons(SyntaxDiagnostic("syntax.invalid-output", invocation, Nil), Nil)
        Cons(_, _) => map_parse_diagnostics((diags, tokens, invocation, provider))
    }
}

map_parse_diagnostics : (List<CST.ParseDiagnostic>, List<A.SurfaceToken>, ByteSpan, Option<(String, ByteSpan)>) -> List<SyntaxDiagnostic>
map_parse_diagnostics (diags, tokens, invocation, provider) = match diags {
    Nil => Nil
    Cons(CST.ParseDiagnostic(reason, span, _, found, _, _), rest) => {
        let primary = match found {
            Some(T.EndOfFile) => final_output_span((tokens, span))
            _ => span
        }
        let diag = match provider {
            None => SyntaxDiagnostic(reason, primary, Nil)
            Some((file, definition)) => transformer_diagnostic((reason, primary, file, definition, invocation))
        }
        Cons(diag, map_parse_diagnostics((rest, tokens, invocation, provider)))
    }
}

final_output_span : (List<A.SurfaceToken>, ByteSpan) -> ByteSpan
final_output_span (tokens, current) = match tokens {
    Nil => current
    Cons(A.SurfaceToken(_, span, _), rest) => final_output_span((rest, span))
}

transformer_diagnostic : (String, ByteSpan, String, ByteSpan, ByteSpan) -> SyntaxDiagnostic
transformer_diagnostic (reason, primary, file, definition, invocation) = match S.equal((reason, "syntax.expansion-resource")) {
    true => SyntaxDiagnostic("syntax.transformer-failed", invocation, Nil)
    false => {
        let ByteSpan(start, stop) = primary
        let ByteSpan(lo, hi) = definition
        match (I.equal((start, lo)), I.equal((stop, hi))) {
            (true, true) => SE.SyntaxDependencyDiagnostic(reason, file, definition)
            _ => SyntaxDiagnostic(reason, primary, Nil)
        }
    }
}

output_tokens : (List<A.SurfaceToken>, ByteSpan) -> List<T.Token>
output_tokens (tokens, fallback) = match tokens {
    Nil => Cons(T.Token(T.EndOfFile, fallback, T.PlainContext), Nil)
    Cons(A.SurfaceToken(kind, span, context), rest) => {
        let token = T.Token(kind, span, token_context(context))
        Cons(token, output_tokens((rest, fallback)))
    }
}

token_context : A.SyntaxContext -> T.TokenContext
token_context A.SourceContext = T.PlainContext
token_context (A.CallerContext(origin)) = T.CallerTokenContext(origin)
token_context (A.DefinitionContext(owner, mark, origin)) = T.DefinitionTokenContext(owner, mark, origin)
token_context (A.FreshContext(mark, origin)) = T.FreshTokenContext(mark, origin)

capture_list : List<A.SyntaxArg> -> List<Host.Capture>
capture_list args = match args {
    Nil => Nil
    Cons(arg, rest) => Cons(capture_argument(arg), capture_list(rest))
}

capture_argument : A.SyntaxArg -> Host.Capture
capture_argument arg = match arg {
    A.SyntaxArgRepeated(args, _) => Host.CapturedRepeat(capture_list(args))
    A.SyntaxArgCaptured(inner, tokens, span) => capture_leaf((inner, tokens, span))
    A.SyntaxArgIdent(name) => Host.CapturedIdentifier(name)
    A.SyntaxArgTokens(tokens, span) => Host.CapturedExpression(tokens, span)
    A.SyntaxArgDecl(tokens, span) => Host.CapturedDeclaration(tokens, span)
    _ => Host.CapturedRepeat(Nil)
}

capture_leaf : (A.SyntaxArg, List<A.SurfaceToken>, ByteSpan) -> Host.Capture
capture_leaf (arg, tokens, span) = match arg {
    A.SyntaxArgIdent(name) => Host.CapturedIdentifier(name)
    A.SyntaxArgType(_, _) => Host.CapturedType(tokens, span)
    A.SyntaxArgPattern(_, _) => Host.CapturedPattern(tokens, span)
    A.SyntaxArgDecl(decl_tokens, decl_span) => Host.CapturedDeclaration(decl_tokens, decl_span)
    _ => Host.CapturedExpression(tokens, span)
}

expand_infix_expr : (A.InfixOp, A.Expr, A.Expr, ByteSpan, A.SyntaxContext, MatcherEnv, ExpandState) -> (A.Expr, ExpandState)
expand_infix_expr (op, left, right, span, context, env, st) = {
    let (new_left, left_done) = expand_expr((left, env, st))
    let (new_right, right_done) = expand_expr((right, env, left_done))
    (A.ExprInfix(op, new_left, new_right, span, context), right_done)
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
