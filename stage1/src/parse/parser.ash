//! Pure recursive-descent grammar with one precedence owner.
import @builtin.bytes as B
import @builtin.integer as I
import @builtin.string as S
import @std.core.ord (Ordering, Lt, Gt, compare_int, sub_int)
import @std.core.option (Option, None, Some)
import @std.data.list (List, Nil, Cons)
import @stage1.expand.syntax_env as SE
import @stage1.surface.ast as A
import @stage1.parse.state as PS
import @stage1.source (ByteSpan)
import @stage1.lex.token as T
import @stage1.parse.cst as C
import @stage1.parse.limits (check_quotes)
import @stage1.parse.matcher as M
import @stage1.parse.imported_matcher as IM
import @stage1.parse.state (State, initial, position, mark, depth, mode, set_mode, stop_depth, set_stop_depth, failed, nth, span, at, nth_at, word, nth_word, name, either, both, not, start, finish, bump, optional, expect, report, report_at, error, lower, upper, expect_word, line_boundary, consume_line, rest_error, enter, leave, wrap, result, recovered_group, set_recovered_group, fail_depth, diagnostic_count, pending, related_current, resolve_pending, reset_matcher, remember_capture, matcher_summary, set_summary, remaining_tokens, clear_recovered_group, has_captures, register_capture)

/// Parses the standalone source grammar; dependency selection and expansion are later stages.
pub parse : T.Lexed -> C.Parsed
parse (T.Lexed(tokens, diags)) = check_quotes(result((module_body(module_header(start((initial(tokens), C.Module)))), tokens, diags)))

/// Parses a module body against syntax already selected from its imports.
pub parse_with_matchers : (T.Lexed, SE.MatcherEnv) -> C.Parsed
parse_with_matchers (T.Lexed(tokens, diags), env) = check_quotes(result((module_body(module_header(start((PS.initial_with_matchers((tokens, env, expression_selected)), C.Module)))), tokens, diags)))

pub parse_expression_fragment : (T.Lexed, SE.MatcherEnv) -> C.Parsed
parse_expression_fragment (lexed, env) = parse_fragment((lexed, env, expression))

pub parse_type_fragment : (T.Lexed, SE.MatcherEnv) -> C.Parsed
parse_type_fragment (lexed, env) = parse_fragment((lexed, env, type_expr))

pub parse_pattern_fragment : (T.Lexed, SE.MatcherEnv) -> C.Parsed
parse_pattern_fragment (lexed, env) = parse_fragment((lexed, env, pattern))

pub parse_declaration_fragment : (T.Lexed, SE.MatcherEnv) -> C.Parsed
parse_declaration_fragment (lexed, env) = parse_fragment((lexed, env, declaration_fragment))

declaration_fragment : State -> State
declaration_fragment s = match at((s, "EndOfFile")) {
    true => error((s, "parse.unexpected-token"))
    false => declaration(s)
}

parse_fragment : (T.Lexed, SE.MatcherEnv, State -> State) -> C.Parsed
parse_fragment (T.Lexed(tokens, diags), env, category) = {
    let s = start((PS.initial_with_matchers((tokens, env, expression_selected)), C.Module))
    let s = category(s)
    let s = optional((s, "LineEnd"))
    let s = match remaining_tokens(s) {
        Cons(_, Nil) => module_end(s)
        _ => finish(rest_error(error((s, "parse.unexpected-token"))))
    }
    check_quotes(result((s, tokens, diags)))
}

module_header : State -> State
module_header s = {
    let s = match both((word((s, "no")), nth_word((s, 1, "prelude")))) {
        true => expect((bump(bump(s)), "LineEnd", C.ExpectLineEnd))
        false => s
    }
    import_headers(s)
}
import_headers : State -> State
import_headers s = match either((at((s, "Import")), both((at((s, "Pub")), nth_at((s, 1, "Import")))))) {
    true => {
        let s = import_declaration(s)
        match at((s, "LineEnd")) {
            true => import_headers(bump(s))
            false => expect((s, "LineEnd", C.ExpectLineEnd))
        }
    }
    false => s
}
module_body : State -> State
module_body s = match failed(s) {
    true => s
    false => module_body_active(s)
}
module_body_active : State -> State
module_body_active s = match starts_declaration(s) {
    true => {
        module_after_declaration(declaration(s))
    }
    false => module_end(s)
}
module_after_declaration : State -> State
module_after_declaration s = {
    let recovered = recovered_group(s)
    let s = clear_recovered_group(s)
    module_declaration_boundary((s, recovered))
}
module_declaration_boundary : (State, Bool) -> State
module_declaration_boundary (s, recovered) = match at((s, "LineEnd")) {
    true => module_body(bump(s))
    false => match both((at((s, "EndOfFile")), recovered)) {
        true => module_end(s)
        false => finish(rest_error(expect((s, "LineEnd", C.ExpectLineEnd))))
    }
}
module_end : State -> State
module_end s = match at((s, "EndOfFile")) {
    true => finish(bump(s))
    false => finish(rest_error(error((s, unexpected_reason(s)))))
}
unexpected_reason : State -> String
unexpected_reason s = match at((s, "Semicolon")) {
    true => "parse.semicolon"
    false => match at((s, "And")) {
        true => "parse.unexpected-and"
        false => "parse.unexpected-token"
    }
}

import_declaration : State -> State
import_declaration s = {
    let public = at((s, "Pub"))
    let s = bump(optional((start((s, C.ImportDeclaration)), "Pub")))
    let s = module_path(s)
    let s = match at((s, "As")) {
        true => match public {
            true => reject_import_line((s, C.ExpectLeftParen))
            false => upper(bump(s))
        }
        false => match at((s, "LeftParen")) {
            true => import_targeted(s)
            false => match public {
                true => reject_import_line((s, C.ExpectLeftParen))
                false => report((s, C.ExpectIdentifier))
            }
        }
    }
    finish(s)
}
module_path : State -> State
module_path s = match builtin_syntax_path(s) {
    true => finish(bump(bump(bump(bump(bump(bump(start((s, C.ModulePath)))))))))
    false => ordinary_module_path(s)
}
ordinary_module_path : State -> State
ordinary_module_path s = {
    let s = start((s, C.ModulePath))
    let absolute = at((s, "At"))
    let s = lower(optional((s, "At")))
    let s = match absolute {
        true => lower(expect((s, "Dot", C.ExpectIdentifier)))
        false => s
    }
    finish(path_tail(s))
}
path_tail : State -> State
path_tail s = match at((s, "Dot")) {
    true => path_tail(lower(bump(s)))
    false => s
}
import_targeted : State -> State
import_targeted s = {
    let s = expect((s, "LeftParen", C.ExpectLeftParen))
    let s = import_item(s)
    expect((import_items(s), "RightParen", C.ExpectRightParen))
}
import_items : State -> State
import_items s = match at((s, "Comma")) {
    true => import_items(import_item(bump(s)))
    false => s
}
import_name : State -> State
import_name s = match either((at((s, "Identifier")), at((s, "UpperIdentifier")))) {
    true => bump(s)
    false => report((s, C.ExpectIdentifier))
}
import_item : State -> State
import_item s = {
    let s = start((s, C.ImportItem))
    let s = match at((s, "Impl")) {
        true => upper(bump(s))
        false => import_named_item(s)
    }
    finish(s)
}
import_named_item : State -> State
import_named_item s = match at((s, "SyntaxKeyword")) {
    true => {
        let s = syntax_name(bump(s))
        match at((s, "As")) {
            true => syntax_name(bump(s))
            false => s
        }
    }
    false => {
        let s = import_name(s)
        match at((s, "As")) {
            true => import_name(bump(s))
            false => s
        }
    }
}
syntax_name : State -> State
syntax_name s = match at((s, "With")) {
    true => bump(s)
    false => match valid_syntax_name(s) {
        true => bump(s)
        false => report((s, C.ExpectIdentifier))
    }
}

starts_declaration : State -> Bool
starts_declaration s = match IM.declaration_matcher(s) {
    Some(_) => true
    None => starts_plain_declaration(s)
}
starts_plain_declaration : State -> Bool
starts_plain_declaration s = match PS.current_kind(s) {
    T.Pub => {
        let s = bump(s)
        match PS.current_kind(s) {
            T.SyntaxKeyword => true
            T.Opaque => true
            _ => starts_declaration_token(s)
        }
    }
    _ => starts_declaration_token(s)
}
starts_declaration_token : State -> Bool
starts_declaration_token s = match starts_global(s) {
    true => true
    false => starts_other_declaration(s)
}
starts_global : State -> Bool
starts_global s = match PS.current_kind(s) {
    T.Identifier(_) => match nth((s, 1)) {
        T.Colon => true
        T.Less => true
        _ => false
    }
    T.Fn => nth_at((s, 1, "Identifier"))
    _ => false
}
starts_other_declaration : State -> Bool
starts_other_declaration s = match PS.current_kind(s) {
    T.Type => true
    T.Newtype => true
    T.Interface => true
    T.Impl => true
    T.SyntaxKeyword => false
    T.ProtectedDeclarationStart => true
    T.Identifier(_) => starts_contextual_declaration(s)
    _ => false
}
starts_contextual_declaration : State -> Bool
starts_contextual_declaration s = either((starts_usage_declaration(s), either((starts_foreign(s), either((starts_index(s), either((starts_law(s), starts_effect(s)))))))))
starts_usage_declaration : State -> Bool
starts_usage_declaration s = both((usage(s), either((nth_at((s, 1, "Type")), nth_at((s, 1, "Newtype"))))))
starts_foreign : State -> Bool
starts_foreign s = both((word((s, "foreign")), either((word((bump(s), "library")), at((consume_usage(bump(s)), "Type"))))))
starts_index : State -> Bool
starts_index s = both((word((s, "index")), either((nth_word((s, 1, "event")), nth_word((s, 1, "unit"))))))
starts_law : State -> Bool
starts_law s = either((both((word((s, "law")), nth_at((s, 1, "UpperIdentifier")))), both((nth_at((s, 1, "Identifier")), either((word((s, "prove")), both((word((s, "unsafe")), nth_word((s, 1, "assume"))))))))))
starts_effect : State -> Bool
starts_effect s = both((word((s, "effect")), nth_at((s, 1, "UpperIdentifier"))))

usage : State -> Bool
usage s = either((word((s, "linear")), word((s, "affine"))))
consume_usage : State -> State
consume_usage s = match usage(s) {
    true => bump(s)
    false => s
}
optional_pub_opaque : State -> State
optional_pub_opaque s = match at((s, "Pub")) {
    true => optional((bump(s), "Opaque"))
    false => s
}
declaration : State -> State
declaration s = match IM.declaration_matcher(s) {
    Some(parts) => IM.match_invocation((s, parts, C.DeclarationSyntaxInvocation, matcher_categories ()))
    None => plain_declaration(s)
}
plain_declaration : State -> State
plain_declaration s = {
    let look = consume_usage(optional_pub_opaque(s))
    match PS.current_kind(look) {
        T.Type => nominal((s, false, true))
        T.Newtype => nominal((s, true, true))
        T.Interface => interface_declaration(s)
        T.Impl => implementation(s)
        T.Fn => operational(s)
        T.SyntaxKeyword => syntax_declaration(s)
        T.ProtectedDeclarationStart => protected_declaration(s)
        _ => contextual_declaration((s, look))
    }
}
protected_declaration : State -> State
protected_declaration s = {
    let s = enter((bump(s), 1))
    let s = declaration(s)
    close_protected_fragment((s, C.ExpectIdentifier))
}

close_protected_fragment : (State, C.ExpectedForm) -> State
close_protected_fragment (s, expected) = leave((expect((optional((s, "LineEnd")), "ProtectedEnd", expected)), 1))

contextual_declaration : (State, State) -> State
contextual_declaration (s, look) = match starts_effect(look) {
    true => effect_declaration(s)
    false => contextual_declaration_1((s, look))
}
contextual_declaration_1 : (State, State) -> State
contextual_declaration_1 (s, look) = match starts_index(look) {
    true => finish(upper(bump(bump(optional((start((s, C.IndexDeclaration)), "Pub"))))))
    false => contextual_declaration_2((s, look))
}
contextual_declaration_2 : (State, State) -> State
contextual_declaration_2 (s, look) = match starts_foreign(look) {
    true => foreign_declaration(s)
    false => contextual_declaration_3((s, look))
}
contextual_declaration_3 : (State, State) -> State
contextual_declaration_3 (s, look) = match both((word((look, "law")), starts_law(look))) {
    true => law_declaration(s)
    false => contextual_declaration_4((s, look))
}
contextual_declaration_4 : (State, State) -> State
contextual_declaration_4 (s, look) = match both((word((look, "prove")), starts_law(look))) {
    true => law_proof(s)
    false => contextual_declaration_5((s, look))
}
contextual_declaration_5 : (State, State) -> State
contextual_declaration_5 (s, look) = match both((word((look, "unsafe")), starts_law(look))) {
    true => law_proof(s)
    false => equational(s)
}

binder : State -> State
binder s = finish(lower(start((s, C.Binder))))
qualified : (State, Bool) -> State
qualified (s, uppercase) = {
    let s = expect((upper(start((s, C.QualifiedName))), "Dot", C.ExpectIdentifier))
    let s = match uppercase {
        true => upper(s)
        false => import_name(s)
    }
    finish(s)
}
upper_reference : State -> State
upper_reference s = match starts_qualification(s) {
    true => qualified((s, true))
    false => upper(s)
}
starts_qualification : State -> Bool
starts_qualification s = both((nth_at((s, 1, "Dot")), not(IM.capture_stop((s, T.Dot)))))

reject_lower : State -> State
reject_lower s = finish(optional_name(bump(bump(error((start((s, C.Error)), "parse.unexpected-token"))))))
optional_name : State -> State
optional_name s = match either((at((s, "Identifier")), at((s, "UpperIdentifier")))) {
    true => bump(s)
    false => s
}

nominal : (State, Bool, Bool) -> State
nominal (s, is_newtype, allow_deriving) = {
    let k = match is_newtype {
        true => C.NewtypeDeclaration
        false => C.TypeDeclaration
    }
    let s = consume_usage(optional_pub_opaque(start((s, k))))
    let s = upper(bump(s))
    let s = parameters(s)
    let s = expect((s, "Equal", C.ExpectEqual))
    let s = match is_newtype {
        true => newtype_constructor(s)
        false => constructor(optional((s, "LineEnd")))
    }
    let s = match is_newtype {
        true => reject_newtype_constructors(s)
        false => constructors((s, false))
    }
    let s = match allow_deriving {
        true => deriving(s)
        false => s
    }
    finish(s)
}
constructors : (State, Bool) -> State
constructors (s, is_newtype) = match both((at((s, "LineEnd")), nth_at((s, 1, "Pipe")))) {
    true => constructors((constructor(bump(bump(s))), is_newtype))
    false => s
}
constructor : State -> State
constructor s = {
    let s = upper(start((s, C.ConstructorDeclaration)))
    let s = match at((s, "LeftParen")) {
        true => {
            let opening = span(s)
            let s = type_list(type_expr(bump(s)))
            close_group((s, opening))
        }
        false => s
    }
    finish(s)
}
newtype_constructor : State -> State
newtype_constructor s = {
    let s = start((s, C.ConstructorDeclaration))
    match at((s, "UpperIdentifier")) {
        true => newtype_payload(bump(s))
        false => finish(report((s, C.ExpectIdentifier)))
    }
}
newtype_payload : State -> State
newtype_payload s = match at((s, "LeftParen")) {
    true => {
        let opening = span(s)
        let s = type_expr(bump(s))
        let s = match at((s, "Comma")) {
            true => finish(optional((consume_payload_tail(pending(report((start((s, C.Error)), C.ExpectRightParen)))), "RightParen")))
            false => close_group((s, opening))
        }
        finish(s)
    }
    false => finish(report((s, C.ExpectLeftParen)))
}
consume_payload_tail : State -> State
consume_payload_tail s = match either((line_boundary(s), at((s, "RightParen")))) {
    true => s
    false => consume_payload_tail(bump(s))
}
reject_newtype_constructors : State -> State
reject_newtype_constructors s = match both((at((s, "LineEnd")), nth_at((s, 1, "Pipe")))) {
    true => reject_newtype_constructors(finish(consume_header_line(pending(report((start((bump(s), C.Error)), C.ExpectLineEnd))))))
    false => match at((s, "Pipe")) {
        true => finish(consume_header_line(pending(report((start((s, C.Error)), C.ExpectLineEnd)))))
        false => s
    }
}

deriving : State -> State
deriving s = match both((at((s, "LineEnd")), both((nth_word((s, 1, "deriving")), nth_at((s, 2, "LeftParen")))))) {
    true => finish(expect((syntax_names(syntax_name(bump(bump(start((bump(s), C.DerivingClause)))))), "RightParen", C.ExpectRightParen)))
    false => s
}
syntax_names : State -> State
syntax_names s = match at((s, "Comma")) {
    true => {
        let s = bump(s)
        match at((s, "RightParen")) {
            true => s
            false => syntax_names(syntax_name(s))
        }
    }
    false => s
}
parameters : State -> State
parameters s = match at((s, "Less")) {
    true => finish(expect((parameter_tail(parameter(bump(start((s, C.TypeParameters))))), "Greater", C.ExpectGreater)))
    false => s
}
parameter_tail : State -> State
parameter_tail s = match at((s, "Comma")) {
    true => parameter_tail(parameter(bump(s)))
    false => s
}
parameter : State -> State
parameter s = {
    let s = start((s, C.TypeParameter))
    let s = match at((s, "UpperIdentifier")) {
        true => bump(s)
        false => recover_parameter_name(report((s, C.ExpectIdentifier)))
    }
    let s = match at((s, "Colon")) {
        true => kind_expr(bump(s))
        false => s
    }
    finish(s)
}
kind_expr : State -> State
kind_expr s = {
    let s = kind_atom(start((s, C.Kind)))
    let s = match at((s, "Arrow")) {
        true => leave((kind_expr(enter((bump(s), 1))), 1))
        false => s
    }
    finish(s)
}
kind_atom : State -> State
kind_atom s = match at((s, "LeftParen")) {
    true => {
        let opening = span(s)
        finish(close_group((leave((kind_expr(enter((bump(start((s, C.ParenthesizedKind))), 1))), 1)), opening)))
    }
    false => match valid_kind(s) {
        true => bump(s)
        false => report((s, C.ExpectKind))
    }
}

/// Function arrows recurse on their right; all application arguments share this path.
type_expr : State -> State
type_expr s = type_mode((s, false))
type_mode : (State, Bool) -> State
type_mode (s, indexed) = {
    let s = qualified_type((start((s, C.Type)), indexed))
    let s = match both((indexed, index_operator(s))) {
        true => index_tail(s)
        false => arrow_tail(s)
    }
    finish(s)
}
index_operator : State -> Bool
index_operator s = either((at((s, "PlusPlus")), either((at((s, "Star")), at((s, "Slash"))))))
index_tail : State -> State
index_tail s = match index_operator(s) {
    true => index_tail(qualified_type((bump(s), true)))
    false => s
}
arrow_tail : State -> State
arrow_tail s = match both((at((s, "Arrow")), not(IM.capture_stop((s, T.Arrow))))) {
    true => authority(row_annotation(arrow_result(bump(s))))
    false => s
}
arrow_result : State -> State
arrow_result s = {
    let stops = PS.capture_stops(s)
    let nested = IM.enter_with_stops(s)
    PS.set_capture_stops((leave((type_expr(nested), 1)), stops))
}

computation_type : State -> State
computation_type s = authority(row_annotation(type_expr(s)))
row_annotation : State -> State
row_annotation s = match both((at((s, "Bang")), not(IM.capture_stop((s, T.Bang))))) {
    true => effect_row(bump(s))
    false => s
}
qualified_type : (State, Bool) -> State
qualified_type (s, indexed) = {
    let before = mark(s)
    let qualified_usage = usage(s)
    let s = match qualified_usage {
        true => enter((bump(start((s, C.QualifiedType))), 1))
        false => s
    }
    let s = atomic_type((s, indexed))
    let s = match both((at((s, "At")), not(IM.capture_stop((s, T.At))))) {
        true => finish(support(match qualified_usage {
            true => s
            false => wrap((s, before, C.QualifiedType))
        }))
        false => match qualified_usage {
            true => finish(s)
            false => s
        }
    }
    match qualified_usage {
        true => leave((s, 1))
        false => s
    }
}
atomic_type : (State, Bool) -> State
atomic_type (s, indexed) = {
    let s = start((s, C.AtomicType))
    let s = match PS.current_kind(s) {
        T.LeftParen => parenthesized_type((s, indexed))
        T.ProtectedTypeStart => protected_type(s)
        T.UpperIdentifier(_) => arguments(upper_reference(s))
        T.IntType => builtin_type(s)
        T.BytesType => builtin_type(s)
        T.StringType => builtin_type(s)
        T.BoolType => builtin_type(s)
        T.UnitType => builtin_type(s)
        T.Identifier(_) => match nth_at((s, 1, "Dot")) {
            true => reject_lower(s)
            false => report((s, C.ExpectType))
        }
        T.LeftBracket => match indexed {
            true => trace_literal(s)
            false => report((s, C.ExpectType))
        }
        T.Integer(value) => match both((indexed, S.equal((value, "1")))) {
            true => bump(s)
            false => report((s, C.ExpectType))
        }
        _ => report((s, C.ExpectType))
    }
    finish(s)
}
protected_type : State -> State
protected_type s = {
    let s = enter((bump(start((s, C.ParenthesizedType))), 1))
    finish(close_protected_fragment((type_expr(s), C.ExpectType)))
}

builtin_type : State -> State
builtin_type s = {
    let s = bump(s)
    match both((at((s, "Less")), not(IM.capture_stop((s, T.Less))))) {
        true => arguments(error((s, "parse.unexpected-token")))
        false => s
    }
}
parenthesized_type : (State, Bool) -> State
parenthesized_type (s, indexed) = {
    let opening = span(s)
    let s = enter((bump(start((s, C.ParenthesizedType))), 1))
    let before = mark(s)
    let s = type_mode((s, indexed))
    let s = match at((s, "Comma")) {
        true => finish(type_list(wrap((s, before, C.TupleType))))
        false => s
    }
    finish(close_group((leave((s, 1)), opening)))
}
type_list : State -> State
type_list s = match at((s, "Comma")) {
    true => type_list(type_expr(bump(s)))
    false => s
}
arguments : State -> State
arguments s = match both((at((s, "Less")), not(IM.capture_stop((s, T.Less))))) {
    true => expect((argument_tail(argument(bump(s))), "Greater", C.ExpectType))
    false => s
}
argument : State -> State
argument s = match at((s, "LeftBrace")) {
    true => leave((effect_row(enter((s, 1))), 1))
    false => type_mode((s, true))
}
argument_tail : State -> State
argument_tail s = match at((s, "Comma")) {
    true => argument_tail(argument(bump(s)))
    false => s
}
trace_literal : State -> State
trace_literal s = {
    let s = bump(start((s, C.TraceLiteral)))
    let s = match at((s, "RightBracket")) {
        true => s
        false => trace_tail(upper_reference(s))
    }
    finish(expect((s, "RightBracket", C.ExpectType)))
}
trace_tail : State -> State
trace_tail s = match at((s, "Comma")) {
    true => trace_tail(upper_reference(bump(s)))
    false => s
}
effect_row : State -> State
effect_row s = {
    let s = expect((start((s, C.EffectRow)), "LeftBrace", C.ExpectEffectRow))
    let s = match at((s, "UpperIdentifier")) {
        true => effect_instances(effect_instance(s))
        false => s
    }
    let s = match at((s, "Pipe")) {
        true => upper(bump(s))
        false => s
    }
    finish(expect((s, "RightBrace", C.ExpectEffectRow)))
}
effect_instances : State -> State
effect_instances s = match at((s, "Comma")) {
    true => effect_instances(effect_instance(bump(s)))
    false => s
}
effect_instance : State -> State
effect_instance s = {
    let s = start((s, C.EffectInstance))
    match PS.current_kind(s) {
        T.ProtectedTypeStart => protected_effect_instance(s)
        _ => finish(arguments(effect_reference(s)))
    }
}

protected_effect_instance : State -> State
protected_effect_instance s = {
    let s = enter((bump(s), 1))
    let s = arguments(effect_reference(s))
    finish(close_protected_fragment((s, C.ExpectType)))
}
support : State -> State
support s = {
    let s = expect((bump(start((s, C.ScopeSupport))), "LeftBrace", C.ExpectLeftBrace))
    let s = match at((s, "RightBrace")) {
        true => s
        false => support_tail(support_atom(s))
    }
    finish(expect((s, "RightBrace", C.ExpectRightBrace)))
}
support_tail : State -> State
support_tail s = match at((s, "Comma")) {
    true => support_tail(support_atom(bump(s)))
    false => s
}
support_atom : State -> State
support_atom s = match word((s, "support")) {
    true => finish(expect((upper(expect((bump(start((s, C.SupportProjection))), "LeftParen", C.ExpectLeftParen))), "RightParen", C.ExpectRightParen)))
    false => upper_reference(s)
}
authority : State -> State
authority s = match word((s, "state")) {
    true => {
        let s = expect((bump(start((s, C.AuthorityContract))), "LeftBrace", C.ExpectLeftBrace))
        let s = match at((s, "RightBrace")) {
            true => s
            false => authority_tail(authority_step(s))
        }
        finish(expect((s, "RightBrace", C.ExpectRightBrace)))
    }
    false => s
}
authority_tail : State -> State
authority_tail s = match at((s, "Comma")) {
    true => authority_tail(authority_step(bump(s)))
    false => s
}
authority_step : State -> State
authority_step s = finish(upper(expect((upper(expect((upper_reference(start((s, C.AuthorityStep))), "Colon", C.ExpectColon))), "Arrow", C.ExpectArrow))))

close_group : (State, ByteSpan) -> State
close_group (s, opening) = match at((s, "RightParen")) {
    true => bump(s)
    false => related_current(report_at((s, "parse.unclosed-group", C.ExpectRightParen, opening)))
}

starts_pattern : State -> Bool
starts_pattern s = match failed(s) {
    true => false
    false => pattern_token_start(s)
}
pattern_token_start : State -> Bool
pattern_token_start s = match PS.current_kind(s) {
    T.Identifier(_) => true
    T.UpperIdentifier(_) => true
    T.Wildcard => true
    T.True => true
    T.False => true
    T.LeftParen => true
    T.ProtectedPatternStart => true
    _ => false
}
pattern : State -> State
pattern s = pattern_mode((s, false))
pattern_mode : (State, Bool) -> State
pattern_mode (s, juxtaposed) = {
    let structured = either((at((s, "UpperIdentifier")), at((s, "LeftParen"))))
    let s = start((s, C.Pattern))
    let s = match structured {
        true => enter((s, 8))
        false => s
    }
    let s = pattern_form((s, juxtaposed))
    let s = match structured {
        true => leave((s, 8))
        false => s
    }
    finish(s)
}
pattern_form : (State, Bool) -> State
pattern_form (s, juxtaposed) = match PS.current_kind(s) {
    T.Identifier(_) => match nth_at((s, 1, "Dot")) {
        true => reject_lower(s)
        false => binder(s)
    }
    T.Wildcard => finish(bump(start((s, C.WildcardPattern))))
    T.True => finish(bump(start((s, C.BooleanPattern))))
    T.False => finish(bump(start((s, C.BooleanPattern))))
    T.UpperIdentifier(_) => constructor_pattern((s, juxtaposed))
    T.LeftParen => parenthesized_pattern(s)
    T.ProtectedPatternStart => protected_pattern(s)
    _ => report((s, C.ExpectPattern))
}
protected_pattern : State -> State
protected_pattern s = {
    let s = enter((bump(s), 1))
    close_protected_fragment((pattern(s), C.ExpectPattern))
}

constructor_pattern : (State, Bool) -> State
constructor_pattern (s, juxtaposed) = {
    let s = upper_reference(start((s, C.ConstructorPattern)))
    let s = match at((s, "LeftParen")) {
        true => pattern_group(bump(s))
        false => match both((juxtaposed, starts_pattern(s))) {
            true => pattern_mode((s, true))
            false => s
        }
    }
    finish(s)
}
pattern_group : State -> State
pattern_group s = {
    let before = mark(s)
    let s = pattern(s)
    let s = match at((s, "Comma")) {
        true => finish(pattern_list(wrap((s, before, C.TuplePattern))))
        false => s
    }
    expect((s, "RightParen", C.ExpectRightParen))
}
parenthesized_pattern : State -> State
parenthesized_pattern s = {
    let s = bump(s)
    match at((s, "RightParen")) {
        true => finish(bump(start((s, C.UnitPattern))))
        false => {
            let before = mark(s)
            let s = pattern_mode((s, true))
            let s = match at((s, "Comma")) {
                true => finish(pattern_list(wrap((s, before, C.TuplePattern))))
                false => s
            }
            expect((s, "RightParen", C.ExpectRightParen))
        }
    }
}
pattern_list : State -> State
pattern_list s = match at((s, "Comma")) {
    true => pattern_list(pattern(bump(s)))
    false => s
}
typed_pattern : State -> State
typed_pattern s = finish(type_expr(expect((pattern(start((s, C.TypedPattern))), "Colon", C.ExpectColon))))

matcher_categories : Unit -> IM.Categories
matcher_categories () = IM.Categories(capture_category, starts_capture)

capture_category : (State, A.SyntaxCaptureCategory, Bool) -> State
capture_category (s, category, allow_suffix) = match category {
    A.CaptureExpr => match IM.at_capture_stop(s) {
        true => report((s, C.ExpectExpression))
        false => expression_with_suffix((s, allow_suffix))
    }
    A.CaptureType => match IM.at_capture_stop(s) {
        true => report((s, C.ExpectType))
        false => type_expr(s)
    }
    A.CaptureBlock => block(s)
    A.CapturePattern => match IM.at_capture_stop(s) {
        true => report((s, C.ExpectPattern))
        false => pattern(s)
    }
    A.CaptureDeclaration => capture_declaration(s)
    A.CaptureIdent => match at((s, "UpperIdentifier")) {
        true => upper(s)
        false => lower(s)
    }
}

capture_declaration : State -> State
capture_declaration s = match at((s, "LeftBrace")) {
    false => report((s, C.ExpectLeftBrace))
    true => {
        let s = capture_line_ends(enter((bump(s), 1)))
        let s = capture_ordinary_declaration(s)
        let s = capture_line_ends(s)
        leave((expect((s, "RightBrace", C.ExpectRightBrace)), 1))
    }
}

capture_line_ends : State -> State
capture_line_ends s = match both((not(failed(s)), at((s, "LineEnd")))) {
    true => capture_line_ends(bump(s))
    false => s
}

capture_ordinary_declaration : State -> State
capture_ordinary_declaration s = match IM.declaration_matcher(s) {
    Some(_) => report((s, C.ExpectIdentifier))
    None => {
        let look = consume_usage(optional_pub_opaque(s))
        let admissible = both((starts_plain_declaration(s), not(either((at((look, "SyntaxKeyword")), starts_effect(look))))))
        match admissible {
            true => finish(plain_declaration(start((s, C.DeclarationFragment))))
            false => report((s, C.ExpectIdentifier))
        }
    }
}

starts_capture : (State, A.SyntaxCaptureCategory) -> Bool
starts_capture (s, category) = match category {
    A.CaptureExpr => starts_expression(s)
    A.CaptureType => starts_type(s)
    A.CaptureBlock => at((s, "LeftBrace"))
    A.CapturePattern => starts_pattern(s)
    A.CaptureDeclaration => at((s, "LeftBrace"))
    A.CaptureIdent => either((at((s, "Identifier")), at((s, "UpperIdentifier"))))
}

starts_expression : State -> Bool
starts_expression s = match PS.selected_matchers(s) {
    None => both((not(failed(s)), expression_token_start(s)))
    Some(_) => starts_matched_expression(s)
}

starts_matched_expression : State -> Bool
starts_matched_expression s = match either((failed(s), IM.at_capture_stop(s))) {
    true => false
    false => match IM.prefix_matcher(s) {
        Some(_) => true
        None => expression_token_start(s)
    }
}
expression_token_start : State -> Bool
expression_token_start s = match starts_primary(s) {
    true => true
    false => match PS.current_kind(s) {
        T.LeftBrace => true
        T.Fn => true
        T.Match => true
        _ => false
    }
}
starts_primary : State -> Bool
starts_primary s = match either((failed(s), logical_stop(s))) {
    true => false
    false => match primary_token(s) {
        true => match PS.selected_matchers(s) {
            None => true
            Some(_) => not(either((IM.at_capture_stop(s), IM.reserved_expression_head(s))))
        }
        false => false
    }
}
primary_token : State -> Bool
primary_token s = match PS.current_kind(s) {
    T.Identifier(_) => true
    T.UpperIdentifier(_) => true
    T.Integer(_) => true
    T.FloatLiteral(_) => true
    T.StringLiteral(_) => true
    T.True => true
    T.False => true
    T.LeftParen => true
    T.ProtectedExpressionStart => true
    T.SyntaxKeyword => true
    T.Question => both((I.equal((mode(s), 0)), nth_at((s, 1, "Identifier"))))
    T.Dollar => not(I.equal((mode(s), 0)))
    _ => false
}
logical_stop : State -> Bool
logical_stop s = match I.equal((depth(s), stop_depth(s))) {
    true => {
        let current_mode = mode(s)
        match I.equal((current_mode, 1)) {
            true => logical_stop_proposition(s)
            false => match I.equal((current_mode, 6)) {
                true => word((s, "step"))
                false => false
            }
        }
    }
    false => false
}
logical_stop_proposition : State -> Bool
logical_stop_proposition s = match PS.current_kind(s) {
    T.Identifier(name) => either((S.equal((name, "ensures")), either((S.equal((name, "or")), either((S.equal((name, "implies")), S.equal((name, "by"))))))))
    _ => false
}

expression : State -> State
expression s = match failed(s) {
    true => s
    false => match PS.selected_expression(s) {
        None => expression_form(s)
        Some(parse_selected) => parse_selected(s)
    }
}

expression_selected : State -> State
expression_selected s = expression_with_suffix((s, true))

expression_with_suffix : (State, Bool) -> State
expression_with_suffix (s, allow_suffix) = match failed(s) {
    true => s
    false => match IM.at_capture_stop(s) {
        true => report((s, C.ExpectExpression))
        false => {
            let before = mark(s)
            let s = match IM.prefix_matcher(s) {
                Some(parts) => IM.match_invocation((s, parts, C.SyntaxInvocation, matcher_categories ()))
                None => expression_form(s)
            }
            match allow_suffix {
                true => suffix_tail((s, before, 0))
                false => s
            }
        }
    }
}

suffix_tail : (State, Int, Int) -> State
suffix_tail (s, before, chain_depth) = match either((failed(s), IM.at_capture_stop(s))) {
    true => s
    false => match IM.selected_head(s) {
        Some((A.SyntaxSuffix, Cons(_, parts))) => match_suffix((s, before, parts, C.SyntaxCapturedArgument, chain_depth))
        Some((A.SyntaxOperandFirst, parts)) => match_suffix((s, before, drop_last_matcher(parts), C.SyntaxLastOperand, chain_depth))
        _ => s
    }
}

match_suffix : (State, Int, List<A.SyntaxMatcherPart>, C.NodeKind, Int) -> State
match_suffix (s, before, parts, operand, chain_depth) = {
    let next_depth = I.add((chain_depth, 1))
    let s = expression_limit((s, next_depth))
    let s = PS.charge((s, sub_int((mark(s), before))))
    match failed(s) {
        true => s
        false => match_suffix_inner((s, before, parts, operand, next_depth))
    }
}
match_suffix_inner : (State, Int, List<A.SyntaxMatcherPart>, C.NodeKind, Int) -> State
match_suffix_inner (s, before, parts, operand, next_depth) = {
    let s = finish(wrap((wrap((s, before, C.SyntaxInvocation)), I.add((before, 1)), operand)))
    let s = finish(IM.match_invocation_tail((s, parts, false, matcher_categories ())))
    suffix_tail((s, before, next_depth))
}

drop_last_matcher : List<A.SyntaxMatcherPart> -> List<A.SyntaxMatcherPart>
drop_last_matcher parts = match parts {
    Cons(part, Cons(next, rest)) => Cons(part, drop_last_matcher(Cons(next, rest)))
    _ => Nil
}

expression_form : State -> State
expression_form s = match PS.current_kind(s) {
    T.LeftBrace => block(s)
    T.Fn => function(s)
    T.Match => match_expression(s)
    _ => match both((word((s, "scope")), nth_at((s, 1, "Less")))) {
        true => scope_expression(s)
        false => precedence((s, 0))
    }
}
precedence : (State, Int) -> State
precedence pair = {
    let (s, _) = precedence_depth(pair)
    s
}
precedence_depth : (State, Int) -> (State, Int)
precedence_depth (s, minimum) = {
    let before = mark(s)
    precedence_tail((primary(s), before, minimum, 0, 0))
}
/// Binding powers: application 40, multiplication 30, addition 20, equality 10, loose 5.
binding_power : State -> Int
binding_power s = match PS.current_kind(s) {
    T.Star => 30
    T.Slash => 30
    T.Plus => 20
    T.EqualEqual => 10
    T.TripleBang => 5
    T.PipeForward => 5
    _ => 0
}
operator_kind : State -> C.NodeKind
operator_kind s = match PS.current_kind(s) {
    T.Star => C.MultiplicativeExpression
    T.Plus => C.AdditiveExpression
    T.EqualEqual => C.EqualityExpression
    _ => C.UnresolvedInfixExpression
}
is_less : (Int, Int) -> Bool
is_less pair = match compare_int(pair) {
    Lt => true
    _ => false
}
maximum : (Int, Int) -> Int
maximum (a, b) = match is_less((a, b)) {
    true => b
    false => a
}
precedence_tail : (State, Int, Int, Int, Int) -> (State, Int)
precedence_tail (s, before, minimum, nonassoc, left_depth) = match failed(s) {
    true => (s, left_depth)
    false => match both((starts_primary(s), not(is_less((40, minimum))))) {
        true => {
            let (s, right_depth) = precedence_depth((s, 41))
            let next_depth = I.add((maximum((left_depth, right_depth)), 1))
            let s = expression_limit((s, next_depth))
            match failed(s) {
                true => (s, left_depth)
                false => precedence_tail((finish(wrap((s, before, C.ApplicationExpression))), before, minimum, nonassoc, next_depth))
            }
        }
        false => infix_tail((s, before, minimum, nonassoc, left_depth))
    }
}
expression_limit : (State, Int) -> State
expression_limit (s, expression_depth) = match is_less((128, I.add((depth(s), expression_depth)))) {
    true => fail_depth(s)
    false => s
}
infix_tail : (State, Int, Int, Int, Int) -> (State, Int)
infix_tail (s, before, minimum, nonassoc, left_depth) = {
    let power = binding_power(s)
    match either((IM.at_capture_stop(s), either((I.equal((power, 0)), is_less((power, minimum)))))) {
        true => (s, left_depth)
        false => match I.equal((nonassoc, power)) {
            true => {
                let reason = match I.equal((power, 10)) {
                    true => "parse.repeated-equality"
                    false => "parse.non-associative"
                }
                let opening = span(s)
                let s = error((start((s, C.Error)), reason))
                let (s, _) = right_operand((bump(s), I.add((power, 1)), opening))
                precedence_tail((finish(s), before, minimum, nonassoc, left_depth))
            }
            false => infix_operand((s, before, minimum, power, left_depth))
        }
    }
}
infix_operand : (State, Int, Int, Int, Int) -> (State, Int)
infix_operand (s, before, minimum, power, left_depth) = {
    let selected = IM.selected_infix(s)
    let kind = match selected {
        true => C.SyntaxInfixInvocation
        false => operator_kind(s)
    }
    let arg_kind = match selected {
        true => C.SyntaxCapturedArgument
        false => C.SyntaxArgument
    }
    let opening = span(s)
    let unresolved = either((selected, either((I.equal((power, 5)), at((s, "Slash"))))))
    let s = match unresolved {
        true => finish(wrap((wrap((s, before, kind)), I.add((before, 1)), arg_kind)))
        false => s
    }
    let s = bump(s)
    let s = match unresolved {
        true => start((s, arg_kind))
        false => s
    }
    let (s, right_depth) = right_operand((s, I.add((power, 1)), opening))
    let next_depth = I.add((maximum((left_depth, right_depth)), 1))
    let s = expression_limit((s, next_depth))
    match failed(s) {
        true => (s, left_depth)
        false => {
            let s = match unresolved {
                true => finish(s)
                false => wrap((s, before, kind))
            }
            let next_nonassoc = match either((I.equal((power, 5)), I.equal((power, 10)))) {
                true => power
                false => 0
            }
            precedence_tail((finish(s), before, minimum, next_nonassoc, next_depth))
        }
    }
}
right_operand : (State, Int, ByteSpan) -> (State, Int)
right_operand (s, power, opening) = match starts_primary(s) {
    true => precedence_depth((s, power))
    false => (missing_operand((s, opening)), 0)
}

primary : State -> State
primary s = finish(primary_form(start((s, C.PrimaryExpression))))
primary_form : State -> State
primary_form s = match PS.current_kind(s) {
    T.LeftParen => parenthesized_expression(s)
    T.ProtectedExpressionStart => protected_expression(s)
    T.SyntaxKeyword => syntax_quote(s)
    T.Question => match both((I.equal((mode(s), 0)), nth_at((s, 1, "Identifier")))) {
        true => bump(bump(s))
        false => report_at((s, "parse.expected-operand", C.ExpectOperand, span(s)))
    }
    T.Identifier(_) => identifier_expression(s)
    T.UpperIdentifier(_) => match starts_qualification(s) {
        true => qualified((s, false))
        false => bump(s)
    }
    T.Integer(_) => bump(s)
    T.FloatLiteral(_) => bump(s)
    T.StringLiteral(_) => bump(s)
    T.True => bump(s)
    T.False => bump(s)
    T.Dollar => dollar_expression(s)
    _ => report_at((s, "parse.expected-operand", C.ExpectOperand, span(s)))
}
identifier_expression : State -> State
identifier_expression s = match starts_qualification(s) {
    true => reject_lower(s)
    false => contextual_expression(s)
}
contextual_expression : State -> State
contextual_expression s = match starts_request(s) {
    true => effect_request(s)
    false => match starts_handler(s) {
        true => effect_handler(s)
        false => bump(s)
    }
}
protected_expression : State -> State
protected_expression s = {
    let s = enter((bump(start((s, C.ParenthesizedExpression))), 1))
    finish(close_protected_fragment((expression(s), C.ExpectExpression)))
}

parenthesized_expression : State -> State
parenthesized_expression s = {
    let opening = span(s)
    let s = bump(start((s, C.ParenthesizedExpression)))
    match at((s, "RightParen")) {
        true => finish(bump(s))
        false => parenthesized_nonempty((s, opening))
    }
}
parenthesized_nonempty : (State, ByteSpan) -> State
parenthesized_nonempty (s, opening) = {
    let s = enter((s, 1))
    let before = mark(s)
    let since = diagnostic_count(s)
    let s = leave((expression(s), 1))
    let s = match at((s, "Comma")) {
        true => finish(expression_list(wrap((s, before, C.TupleExpression))))
        false => s
    }
    let s = match at((s, "RightParen")) {
        true => resolve_pending((s, since, "parenthesis-closing"))
        false => resolve_line((s, since))
    }
    let recover = both((not(at((s, "RightParen"))), either((at((s, "RightBrace")), at((s, "EndOfFile"))))))
    let s = match recover {
        true => set_recovered_group(s)
        false => s
    }
    finish(close_group((s, opening)))
}
expression_list : State -> State
expression_list s = match at((s, "Comma")) {
    true => expression_list(leave((expression(enter((bump(s), 1))), 1)))
    false => s
}
block : State -> State
block s = {
    let s = enter((start((s, C.Block)), 1))
    match failed(s) {
        true => finish(s)
        false => block_contents(s)
    }
}
block_contents : State -> State
block_contents s = {
    let s = expect((expect((s, "LeftBrace", C.ExpectLeftBrace)), "LineEnd", C.ExpectLineEnd))
    let s = locals(s)
    let s = match starts_expression(s) {
        true => expression(s)
        false => report((s, C.ExpectExpression))
    }
    finish(leave((expect((optional((s, "LineEnd")), "RightBrace", C.ExpectRightBrace)), 1)))
}
locals : State -> State
locals s = match failed(s) {
    true => s
    false => locals_active(s)
}
locals_active : State -> State
locals_active s = match PS.current_kind(s) {
    T.Let => {
        let s = match nth_at((s, 1, "Rec")) {
            true => recursive_group(s)
            false => local_binding(s)
        }
        locals(expect((s, "LineEnd", C.ExpectLineEnd)))
    }
    T.Newtype => locals(expect((nominal((s, true, false)), "LineEnd", C.ExpectLineEnd)))
    T.With => match starts_selected_with(s) {
        true => s
        false => locals(expect((lexical_evidence(s), "LineEnd", C.ExpectLineEnd)))
    }
    T.And => locals(optional((finish(consume_line(error((start((s, C.Error)), "parse.unexpected-and")))), "LineEnd")))
    _ => match both((word((s, "unsafe")), nth_word((s, 1, "assume")))) {
        true => locals(expect((finish(proposition(bump(bump(start((s, C.BlockAssumption)))))), "LineEnd", C.ExpectLineEnd)))
        false => s
    }
}
starts_selected_with : State -> Bool
starts_selected_with s = match IM.prefix_matcher(s) {
    None => false
    Some(_) => match remaining_tokens(s) {
        Nil => false
        Cons(_, rest) => has_using_separator(rest)
    }
}

has_using_separator : List<T.Token> -> Bool
has_using_separator tokens = match tokens {
    Nil => false
    Cons(token, rest) => {
        let (kind, _) = T.token_parts(token)
        match kind {
            T.Using => true
            T.LeftBrace => false
            T.LineEnd => false
            T.EndOfFile => false
            _ => has_using_separator(rest)
        }
    }
}


local_binding : State -> State
local_binding s = {
    let since = diagnostic_count(s)
    let s = pattern(bump(start((s, C.LocalBinding))))
    let s = match at((s, "Colon")) {
        true => type_expr(bump(s))
        false => s
    }
    finish(resolve_line((expression(expect((s, "Equal", C.ExpectEqual))), since)))
}
recursive_group : State -> State
recursive_group s = finish(recursive_tail(recursive_member(bump(bump(start((s, C.RecursiveBindingGroup)))))))
recursive_tail : State -> State
recursive_tail s = match both((at((s, "LineEnd")), nth_at((s, 1, "And")))) {
    true => recursive_tail(recursive_member(bump(bump(s))))
    false => s
}
recursive_member : State -> State
recursive_member s = {
    let s = start((s, C.RecursiveBindingMember))
    match at((s, "Identifier")) {
        true => {
            let s = type_expr(expect((binder(s), "Colon", C.ExpectColon)))
            finish(expression(expect((s, "Equal", C.ExpectEqual))))
        }
        false => finish(report_at((s, "parse.expected-recursive-member", C.ExpectIdentifier, span(s))))
    }
}
function : State -> State
function s = {
    let s = enter((bump(start((s, C.FunctionExpression))), 1))
    let s = pattern_list(pattern(expect((s, "LeftParen", C.ExpectLeftParen))))
    finish(leave((block(expect((s, "RightParen", C.ExpectRightParen))), 1)))
}
match_expression : State -> State
match_expression s = {
    let s = enter((start((s, C.MatchExpression)), 32))
    match failed(s) {
        true => finish(s)
        false => {
            let s = expect((expect((expression(bump(s)), "LeftBrace", C.ExpectLeftBrace)), "LineEnd", C.ExpectLineEnd))
            let s = match at((s, "RightBrace")) {
                true => report((s, C.ExpectPattern))
                false => s
            }
            finish(leave((expect((match_arms(s), "RightBrace", C.ExpectRightBrace)), 32)))
        }
    }
}
match_arms : State -> State
match_arms s = match either((at((s, "RightBrace")), at((s, "EndOfFile")))) {
    true => s
    false => {
        let since = diagnostic_count(s)
        let s = finish(resolve_line((expression(expect((pattern(start((s, C.MatchArm))), "FatArrow", C.ExpectFatArrow))), since)))
        match at((s, "LineEnd")) {
            true => match_arms(bump(s))
            false => s
        }
    }
}
scope_expression : State -> State
scope_expression s = {
    let s = expect((upper(expect((bump(start((s, C.ScopeExpression))), "Less", C.ExpectType))), "Greater", C.ExpectGreater))
    finish(leave((block(enter((s, 1))), 1)))
}
starts_request : State -> Bool
starts_request s = match word((s, "perform")) {
    true => match nth((s, 1)) {
        T.ProtectedTypeStart => true
        T.UpperIdentifier(_) => either((nth_at((s, 2, "Dot")), nth_at((s, 2, "Less"))))
        _ => false
    }
    false => false
}
effect_request : State -> State
effect_request s = {
    let s = lower(expect((effect_instance(bump(start((s, C.EffectRequest)))), "Dot", C.ExpectIdentifier)))
    let s = match at((s, "LeftParen")) {
        true => parenthesized_expression(s)
        false => report((s, C.ExpectLeftParen))
    }
    finish(s)
}
starts_handler : State -> Bool
starts_handler s = match word((s, "handle")) {
    true => {
        let predicates = nth_word((s, 1, "matching"))
        let opening = match predicates {
            true => 2
            false => 1
        }
        let next = nth((s, I.add((opening, 1))))
        let starts_instance = match next {
            T.UpperIdentifier(_) => true
            T.ProtectedTypeStart => not(predicates)
            _ => false
        }
        let head = both((nth_at((s, opening, "LeftParen")), starts_instance))
        match head {
            true => handler_tokens((skip_tokens((remaining_tokens(s), I.add((opening, 1)))), 1, predicates))
            false => false
        }
    }
    false => false
}
handler_tokens : (List<T.Token>, Int, Bool) -> Bool
handler_tokens (tokens, nesting, predicates) = match tokens {
    Nil => false
    Cons(token, rest) => {
        let (kind, _) = T.token_parts(token)
        match kind {
            T.EndOfFile => false
            T.LeftParen => handler_tokens((rest, I.add((nesting, 1)), predicates))
            T.RightParen => match I.equal((nesting, 1)) {
                true => handler_follow((rest, predicates))
                false => handler_tokens((rest, sub_int((nesting, 1)), predicates))
            }
            _ => handler_tokens((rest, nesting, predicates))
        }
    }
}
handler_follow : (List<T.Token>, Bool) -> Bool
handler_follow (tokens, predicates) = match tokens {
    Nil => false
    Cons(token, rest) => {
        let (kind, _) = T.token_parts(token)
        match kind {
            T.LineEnd => handler_follow((rest, predicates))
            T.Using => true
            T.Identifier(text) => both((not(predicates), S.equal((text, "matching"))))
            _ => false
        }
    }
}

effect_handler : State -> State
effect_handler s = {
    let s = bump(start((s, C.EffectHandler)))
    let s = match at((s, "LeftParen")) {
        true => optional((expect((effect_instances(effect_instance(bump(s))), "RightParen", C.ExpectRightParen)), "LineEnd"))
        false => s
    }
    let s = handler_matching(s)
    let s = expect((s, "Using", C.ExpectIdentifier))
    let s = match word((s, "continuation")) {
        true => bump(s)
        false => s
    }
    let s = match at((s, "LeftParen")) {
        true => parenthesized_expression(s)
        false => report((s, C.ExpectLeftParen))
    }
    finish(block(s))
}
handler_matching : State -> State
handler_matching s = match word((s, "matching")) {
    true => optional((expect((effect_match_tail(effect_match(expect((bump(s), "LeftParen", C.ExpectLeftParen)))), "RightParen", C.ExpectRightParen)), "LineEnd"))
    false => s
}
effect_match_tail : State -> State
effect_match_tail s = match at((s, "Comma")) {
    true => effect_match_tail(effect_match(bump(s)))
    false => s
}
effect_match : State -> State
effect_match s = {
    let s = lower(expect((effect_reference(start((s, C.EffectMatch))), "Dot", C.ExpectIdentifier)))
    let s = match at((s, "Colon")) {
        true => type_expr(bump(s))
        false => s
    }
    finish(s)
}

interface_application : State -> State
interface_application s = {
    let s = upper_reference(start((s, C.InterfaceApplication)))
    let s = expect((s, "Less", C.ExpectInterfaceApplication))
    let s = argument_tail(argument(s))
    finish(expect((s, "Greater", C.ExpectInterfaceApplication)))
}
interface_applications : State -> State
interface_applications s = match at((s, "Comma")) {
    true => interface_applications(interface_application(bump(s)))
    false => s
}
where_clause : State -> State
where_clause s = match at((s, "Where")) {
    true => finish(interface_applications(interface_application(bump(start((s, C.WhereClause))))))
    false => s
}
interface_declaration : State -> State
interface_declaration s = {
    let s = upper(bump(optional((start((s, C.InterfaceDeclaration)), "Pub"))))
    let s = match at((s, "Less")) {
        true => parameters(s)
        false => report((s, C.ExpectInterfaceParameter))
    }
    let s = match at((s, "Where")) {
        true => determination(expect((determination(bump(s)), "Arrow", C.ExpectArrow)))
        false => s
    }
    let s = match word((s, "implies")) {
        true => interface_applications(interface_application(bump(s)))
        false => s
    }
    let s = expect((expect((s, "LeftBrace", C.ExpectLeftBrace)), "LineEnd", C.ExpectLineEnd))
    let s = interface_members((s, false))
    finish(expect((s, "RightBrace", C.ExpectRightBrace)))
}
determination : State -> State
determination s = match at((s, "LeftParen")) {
    true => expect((upper_list(upper(bump(s))), "RightParen", C.ExpectRightParen))
    false => upper(s)
}
upper_list : State -> State
upper_list s = match at((s, "Comma")) {
    true => upper_list(upper(bump(s)))
    false => s
}
interface_members : (State, Bool) -> State
interface_members (s, any_method) = match failed(s) {
    true => s
    false => interface_members_active((s, any_method))
}
interface_members_active : (State, Bool) -> State
interface_members_active (s, any_method) = match either((at((s, "RightBrace")), at((s, "EndOfFile")))) {
    true => match any_method {
        true => s
        false => report((s, C.ExpectInterfaceMethod))
    }
    false => {
        let law = both((word((s, "law")), nth_at((s, 1, "UpperIdentifier"))))
        let s = match law {
            true => finish(law_instance(bump(start((s, C.InterfaceLaw)))))
            false => match at((s, "Identifier")) {
                true => interface_method(s)
                false => finish(consume_line(pending(report((start((s, C.Error)), C.ExpectInterfaceMethod)))))
            }
        }
        interface_members((optional((s, "LineEnd")), either((any_method, not(law)))))
    }
}
interface_method : State -> State
interface_method s = {
    let s = parameters(binder(start((s, C.InterfaceMethod))))
    let s = match at((s, "Colon")) {
        true => {
            let s = bump(s)
            match starts_type(s) {
                true => interface_method_end(type_expr(s))
                false => consume_line(pending(report((s, C.ExpectType))))
            }
        }
        false => consume_line(pending(report((s, C.ExpectColon))))
    }
    finish(s)
}
interface_method_end : State -> State
interface_method_end s = match line_boundary(s) {
    true => s
    false => finish(consume_line(pending(report((start((s, C.Error)), C.ExpectLineEnd)))))
}
starts_type : State -> Bool
starts_type s = either((usage(s), either((at((s, "Identifier")), starts_atomic_type(s)))))
starts_atomic_type : State -> Bool
starts_atomic_type s = match PS.current_kind(s) {
    T.UpperIdentifier(_) => true
    T.IntType => true
    T.BytesType => true
    T.StringType => true
    T.BoolType => true
    T.UnitType => true
    T.LeftParen => true
    T.ProtectedTypeStart => true
    _ => false
}

effect_declaration : State -> State
effect_declaration s = {
    let s = parameters(upper(bump(optional((start((s, C.EffectDeclaration)), "Pub")))))
    let s = expect_word((s, "handler"))
    let s = expect((upper(expect((upper(expect((s, "Less", C.ExpectType))), "Comma", C.ExpectComma))), "Greater", C.ExpectGreater))
    finish(interface_application(expect_word((s, "uses"))))
}
implementation : State -> State
implementation s = {
    let s = parameters(bump(optional((start((s, C.ImplementationDeclaration)), "Pub"))))
    let s = where_clause(interface_application(s))
    let s = expect((expect((s, "LeftBrace", C.ExpectLeftBrace)), "LineEnd", C.ExpectLineEnd))
    finish(expect((implementation_members((s, true)), "RightBrace", C.ExpectRightBrace)))
}
implementation_members : (State, Bool) -> State
implementation_members (s, allow_assumptions) = match failed(s) {
    true => s
    false => implementation_members_active((s, allow_assumptions))
}
implementation_members_active : (State, Bool) -> State
implementation_members_active (s, allow_assumptions) = match either((at((s, "RightBrace")), at((s, "EndOfFile")))) {
    true => s
    false => {
        let before = position(s)
        let s = match both((allow_assumptions, starts_implementation_assumption(s))) {
            true => implementation_assumption(s)
            false => equation(s)
        }
        match I.equal((before, position(s))) {
            true => consume_line(s)
            false => implementation_members((optional((s, "LineEnd")), allow_assumptions))
        }
    }
}
starts_implementation_assumption : State -> Bool
starts_implementation_assumption s = match both((word((s, "unsafe")), both((nth_word((s, 1, "assume")), nth_at((s, 2, "UpperIdentifier")))))) {
    true => assumption_no_equal((skip_tokens((remaining_tokens(s), 3)), 0))
    false => false
}
assumption_no_equal : (List<T.Token>, Int) -> Bool
assumption_no_equal (tokens, nesting) = match tokens {
    Nil => true
    Cons(token, rest) => {
        let (kind, _) = T.token_parts(token)
        assumption_no_equal_kind((kind, rest, nesting))
    }
}
assumption_no_equal_kind : (T.TokenKind, List<T.Token>, Int) -> Bool
assumption_no_equal_kind (kind, rest, nesting) = match kind {
    T.Equal => match I.equal((nesting, 0)) {
        true => false
        false => assumption_no_equal((rest, nesting))
    }
    T.LineEnd => match I.equal((nesting, 0)) {
        true => true
        false => assumption_no_equal((rest, nesting))
    }
    T.RightBrace => match I.equal((nesting, 0)) {
        true => true
        false => assumption_no_equal((rest, sub_int((nesting, 1))))
    }
    T.EndOfFile => true
    T.LeftParen => assumption_no_equal((rest, I.add((nesting, 1))))
    T.LeftBracket => assumption_no_equal((rest, I.add((nesting, 1))))
    T.LeftBrace => assumption_no_equal((rest, I.add((nesting, 1))))
    T.RightParen => assumption_no_equal((rest, maximum((0, sub_int((nesting, 1))))))
    T.RightBracket => assumption_no_equal((rest, maximum((0, sub_int((nesting, 1))))))
    _ => assumption_no_equal((rest, nesting))
}
implementation_assumption : State -> State
implementation_assumption s = finish(law_instance(bump(bump(start((s, C.ImplementationLawAssumption))))))
lexical_evidence : State -> State
lexical_evidence s = {
    let s = interface_application(bump(start((s, C.LexicalEvidenceDeclaration))))
    let s = expect((expect((s, "LeftBrace", C.ExpectLeftBrace)), "LineEnd", C.ExpectLineEnd))
    finish(expect((implementation_members((s, false)), "RightBrace", C.ExpectRightBrace)))
}
equational : State -> State
equational s = {
    let s = optional((start((s, C.EquationalGlobal)), "Pub"))
    let function_name = name(s)
    let s = parameters(binder(start((s, C.ExternalInterface))))
    let s = type_expr(expect((s, "Colon", C.ExpectColon)))
    let s = contracts(where_clause(s))
    let s = match either((at((s, "Using")), both((at((s, "LineEnd")), nth_at((s, 1, "Using")))))) {
        true => fixed_effect_contract(optional((s, "LineEnd")))
        false => s
    }
    let s = header_line_end(finish(s))
    finish(equations((equation(s), function_name)))
}
header_line_end : State -> State
header_line_end s = match at((s, "LineEnd")) {
    true => bump(s)
    false => finish(optional((consume_line(report((start((s, C.Error)), C.ExpectLineEnd))), "LineEnd")))
}
equations : (State, String) -> State
equations (s, function_name) = match both((at((s, "LineEnd")), nth_word((s, 1, function_name)))) {
    true => match equation_ahead((s, 2, 0)) {
        true => equations((equation(bump(s)), function_name))
        false => s
    }
    false => s
}
equation_ahead : (State, Int, Int) -> Bool
equation_ahead (s, n, nesting) = equation_tokens((skip_tokens((remaining_tokens(s), n)), nesting))
skip_tokens : (List<T.Token>, Int) -> List<T.Token>
skip_tokens (tokens, n) = match I.equal((n, 0)) {
    true => tokens
    false => match tokens {
        Nil => Nil
        Cons(_, rest) => skip_tokens((rest, sub_int((n, 1))))
    }
}
equation_tokens : (List<T.Token>, Int) -> Bool
equation_tokens (tokens, nesting) = match tokens {
    Nil => false
    Cons(token, rest) => {
        let (kind, _) = T.token_parts(token)
        match kind {
            T.EndOfFile => false
            T.LineEnd => false
            T.Equal => match I.equal((nesting, 0)) {
                true => true
                false => equation_tokens((rest, nesting))
            }
            T.LeftParen => equation_tokens((rest, I.add((nesting, 1))))
            T.RightParen => equation_tokens((rest, maximum((0, sub_int((nesting, 1))))))
            _ => equation_tokens((rest, nesting))
        }
    }
}

equation : State -> State
equation s = {
    let since = diagnostic_count(s)
    let s = equation_inner(s)
    resolve_line((s, since))
}
equation_inner : State -> State
equation_inner s = {
    let s = binder(start((s, C.Equation)))
    match starts_pattern(s) {
        true => equation_equal(equation_patterns(s))
        false => finish(consume_line(report((s, C.ExpectPattern))))
    }
}
equation_equal : State -> State
equation_equal s = match at((s, "Equal")) {
    true => equation_body(bump(s))
    false => finish(consume_line(report((s, C.ExpectEqual))))
}
equation_body : State -> State
equation_body s = match starts_expression(s) {
    true => equation_end(expression(s))
    false => finish(consume_line(report((s, C.ExpectExpression))))
}
equation_end : State -> State
equation_end s = {
    let s = match line_boundary(s) {
        true => s
        false => consume_line(equation_boundary_error(s))
    }
    finish(s)
}
equation_boundary_error : State -> State
equation_boundary_error s = match either((at((s, "Semicolon")), at((s, "And")))) {
    true => error((s, unexpected_reason(s)))
    false => report((s, C.ExpectLineEnd))
}

equation_patterns : State -> State
equation_patterns s = match starts_pattern(s) {
    true => equation_patterns(pattern(s))
    false => s
}
operational : State -> State
operational s = {
    let s = bump(start((optional((start((s, C.InlineOperationalGlobal)), "Pub")), C.InlineOperationalHeader)))
    let s = parameters(binder(s))
    let s = typed_patterns(typed_pattern(expect((s, "LeftParen", C.ExpectLeftParen))))
    let s = expect((expect((s, "RightParen", C.ExpectRightParen)), "Arrow", C.ExpectArrow))
    let s = finish(contracts(where_clause(computation_type(s))))
    finish(block(s))
}
typed_patterns : State -> State
typed_patterns s = match at((s, "Comma")) {
    true => typed_patterns(typed_pattern(bump(s)))
    false => s
}
fixed_effect_contract : State -> State
fixed_effect_contract s = {
    let s = expect((bump(start((s, C.FixedEffectContract))), "LeftParen", C.ExpectLeftParen))
    let s = fixed_slots(fixed_slot(s))
    let s = expect_word((expect((s, "RightParen", C.ExpectRightParen)), "answering"))
    finish(type_expr(s))
}
fixed_slot : State -> State
fixed_slot s = finish(type_expr(expect((effect_instance(start((s, C.FixedEffectSlot))), "Colon", C.ExpectColon))))
fixed_slots : State -> State
fixed_slots s = match at((s, "Comma")) {
    true => fixed_slots(fixed_slot(bump(s)))
    false => s
}

contracts : State -> State
contracts s = {
    let s = match word((s, "requires")) {
        true => finish(proposition(bump(start((s, C.RequiresClause)))))
        false => s
    }
    match word((s, "ensures")) {
        true => {
            let s = proposition(bump(start((s, C.EnsuresClause))))
            let s = match word((s, "by")) {
                true => expect_word((expect_word((bump(s), "unsafe")), "assume"))
                false => s
            }
            finish(s)
        }
        false => s
    }
}
proposition : State -> State
proposition s = {
    let s = enter((s, 1))
    let before = mark(s)
    let s = disjunction(s)
    let s = match word((s, "implies")) {
        true => finish(proposition(bump(wrap((s, before, C.PropositionImplies)))))
        false => s
    }
    leave((s, 1))
}
disjunction : State -> State
disjunction s = {
    let before = mark(s)
    let s = conjunction(s)
    match word((s, "or")) {
        true => finish(disjunction_tail(wrap((s, before, C.PropositionOr))))
        false => s
    }
}
disjunction_tail : State -> State
disjunction_tail s = match word((s, "or")) {
    true => disjunction_tail(conjunction(bump(s)))
    false => s
}
conjunction : State -> State
conjunction s = {
    let before = mark(s)
    let s = proposition_operand(s)
    match at((s, "And")) {
        true => finish(conjunction_tail(wrap((s, before, C.PropositionAnd))))
        false => s
    }
}
conjunction_tail : State -> State
conjunction_tail s = match at((s, "And")) {
    true => conjunction_tail(proposition_operand(bump(s)))
    false => s
}
proposition_operand : State -> State
proposition_operand s = match word((s, "not")) {
    true => finish(leave((proposition_operand(enter((bump(start((s, C.PropositionNot))), 1))), 1)))
    false => proposition_special(s)
}
proposition_special : State -> State
proposition_special s = match word((s, "forall")) {
    true => {
        let s = logical_binders(logical_binder(expect((bump(start((s, C.PropositionForall))), "LeftParen", C.ExpectLeftParen))))
        let s = expect((expect((s, "RightParen", C.ExpectRightParen)), "Dot", C.ExpectIdentifier))
        finish(proposition(s))
    }
    false => match both((word((s, "law")), nth_at((s, 1, "UpperIdentifier")))) {
        true => finish(law_instance(bump(start((s, C.PropositionLaw)))))
        false => match at((s, "Match")) {
            true => proposition_match(s)
            false => proposition_atom(s)
        }
    }
}
proposition_atom : State -> State
proposition_atom s = {
    let s = logical_term(start((s, C.PropositionAtom)))
    let s = match either((at((s, "Equal")), at((s, "Less")))) {
        true => logical_comparison_right(s)
        false => s
    }
    finish(s)
}
logical_term : State -> State
logical_term s = {
    let old = mode(s)
    let old_stop = stop_depth(s)
    set_stop_depth((set_mode((expression(set_stop_depth((set_mode((s, 1)), depth(s)))), old)), old_stop))
}
logical_binder : State -> State
logical_binder s = finish(type_expr(expect((binder(start((s, C.TypedBinder))), "Colon", C.ExpectColon))))
logical_binders : State -> State
logical_binders s = match at((s, "Comma")) {
    true => logical_binders(logical_binder(bump(s)))
    false => s
}
law_instance : State -> State
law_instance s = {
    let s = upper_reference(start((s, C.LawInstance)))
    let s = match at((s, "Less")) {
        true => expect((type_list(type_expr(bump(s))), "Greater", C.ExpectGreater))
        false => s
    }
    let s = match at((s, "LeftParen")) {
        true => {
            let s = bump(s)
            let s = match at((s, "RightParen")) {
                true => s
                false => logical_terms(logical_term(s))
            }
            expect((s, "RightParen", C.ExpectRightParen))
        }
        false => s
    }
    finish(s)
}
logical_terms : State -> State
logical_terms s = match at((s, "Comma")) {
    true => logical_terms(logical_term(bump(s)))
    false => s
}
law_declaration : State -> State
law_declaration s = {
    let s = parameters(upper(bump(optional((start((s, C.LawDeclaration)), "Pub")))))
    let s = match at((s, "LeftParen")) {
        true => {
            let s = bump(s)
            let s = match at((s, "RightParen")) {
                true => s
                false => logical_binders(logical_binder(s))
            }
            expect((s, "RightParen", C.ExpectRightParen))
        }
        false => s
    }
    finish(proposition(expect((s, "Equal", C.ExpectEqual))))
}
law_proof : State -> State
law_proof s = {
    let s = optional((start((s, C.LawProof)), "Pub"))
    let assumed = word((s, "unsafe"))
    let s = match assumed {
        true => bump(bump(s))
        false => bump(s)
    }
    let s = law_instance(expect((binder(s), "Equal", C.ExpectEqual)))
    let s = match both((not(assumed), at((s, "Using")))) {
        true => premises(bump(s))
        false => s
    }
    finish(s)
}
premises : State -> State
premises s = {
    let s = start((s, C.LawPremise))
    let s = finish(match at((s, "UpperIdentifier")) {
        true => qualified((s, false))
        false => lower(s)
    })
    match at((s, "Comma")) {
        true => premises(bump(s))
        false => s
    }
}

foreign_declaration : State -> State
foreign_declaration s = {
    let look = bump(optional((s, "Pub")))
    match word((look, "library")) {
        true => foreign_library(s)
        false => foreign_abstract(s)
    }
}
foreign_abstract : State -> State
foreign_abstract s = {
    let s = consume_usage(bump(optional((start((s, C.ForeignAbstractDeclaration)), "Pub"))))
    let s = parameters(upper(expect((s, "Type", C.ExpectType))))
    finish(type_expr(expect((s, "Colon", C.ExpectColon))))
}
foreign_library : State -> State
foreign_library s = {
    let s = upper(bump(bump(optional((start((s, C.ForeignLibrary)), "Pub")))))
    let s = expect((expect((s, "LeftBrace", C.ExpectLeftBrace)), "LineEnd", C.ExpectLineEnd))
    finish(expect((foreign_members(s), "RightBrace", C.ExpectRightBrace)))
}
foreign_members : State -> State
foreign_members s = {
    let before = position(s)
    let s = foreign_member(s)
    match either((at((s, "RightBrace")), I.equal((position(s), before)))) {
        true => s
        false => match at((s, "LineEnd")) {
            true => match nth_at((s, 1, "RightBrace")) {
                true => bump(s)
                false => foreign_members(bump(s))
            }
            false => expect((s, "LineEnd", C.ExpectLineEnd))
        }
    }
}
foreign_member : State -> State
foreign_member s = {
    let s = start((s, C.ForeignMember))
    let s = match word((s, "profile")) {
        true => expect((bump(s), "StringLiteral", C.ExpectOperand))
        false => match word((s, "symbol")) {
            true => foreign_symbol(s)
            false => report((s, C.ExpectIdentifier))
        }
    }
    finish(s)
}
foreign_symbol : State -> State
foreign_symbol s = {
    let s = parameters(upper(bump(s)))
    let s = type_expr(expect((s, "Colon", C.ExpectColon)))
    let s = optional((expect((s, "LeftBrace", C.ExpectLeftBrace)), "LineEnd"))
    let s = expect((expect_word((s, "name")), "StringLiteral", C.ExpectOperand))
    let s = optional((s, "LineEnd"))
    let s = match word((s, "callable")) {
        true => optional((lower(bump(s)), "LineEnd"))
        false => s
    }
    expect((s, "RightBrace", C.ExpectRightBrace))
}


effect_reference : State -> State
effect_reference s = match both((nth_at((s, 1, "Dot")), nth_at((s, 2, "UpperIdentifier")))) {
    true => qualified((s, true))
    false => upper(s)
}

type SyntaxStyle = PrefixStyle
    | DeclarationStyle
    | DeriveStyle
    | InfixStyle
    | SuffixStyle
    | OperandStyle

syntax_style : State -> SyntaxStyle
syntax_style s = match both((word((s, "declaration")), both((nth_at((s, 1, "Colon")), nth_at((s, 2, "LeftParen")))))) {
    true => DeclarationStyle
    false => match both((word((s, "derive")), both((nth_at((s, 1, "Colon")), nth_at((s, 2, "LeftParen")))))) {
        true => DeriveStyle
        false => named_syntax_style(s)
    }
}
named_syntax_style : State -> SyntaxStyle
named_syntax_style s = match nth_at((s, 1, "LeftParen")) {
    true => named_style_word(s)
    false => PrefixStyle
}
named_style_word : State -> SyntaxStyle
named_style_word s = match word((s, "infix")) {
    true => InfixStyle
    false => match word((s, "suffix")) {
        true => SuffixStyle
        false => match word((s, "operand_first")) {
            true => OperandStyle
            false => PrefixStyle
        }
    }
}
syntax_header : (State, SyntaxStyle) -> State
syntax_header (s, style) = match style {
    PrefixStyle => syntax_name(s)
    DeclarationStyle => expect((syntax_name(bump(bump(bump(s)))), "RightParen", C.ExpectRightParen))
    DeriveStyle => expect((syntax_name(bump(bump(bump(s)))), "RightParen", C.ExpectRightParen))
    _ => expect((syntax_name(bump(bump(s))), "RightParen", C.ExpectRightParen))
}
syntax_declaration : State -> State
syntax_declaration s = {
    let s = bump(optional((start((s, C.SyntaxDeclaration)), "Pub")))
    let style = syntax_style(s)
    let s = reset_matcher(syntax_header((s, style)))
    let s = match style {
        InfixStyle => syntax_infix_header(s)
        DeriveStyle => derive_capture(s)
        SuffixStyle => {
            let capture_name = metaname(bump(s))
            syntax_matcher((remember_capture((infix_capture(s), capture_name)), style))
        }
        _ => syntax_matcher((s, style))
    }
    let s = match style {
        OperandStyle => operand_matcher_end(s)
        DeriveStyle => derive_matcher_end(s)
        _ => s
    }
    finish(syntax_body((s, style)))
}
syntax_infix_header : State -> State
syntax_infix_header s = {
    let left = metaname(bump(s))
    let s = infix_capture(s)
    let s = match I.equal((binding_power(s), 0)) {
        true => error((s, "parse.unexpected-token"))
        false => bump(s)
    }
    let s = match S.equal((left, metaname(bump(s)))) {
        true => error((s, "parse.unexpected-token"))
        false => s
    }
    infix_capture(s)
}
infix_capture : State -> State
infix_capture s = {
    let s = lower(expect((start((s, C.SyntaxCapture)), "Dollar", C.ExpectIdentifier)))
    let s = expect((s, "Colon", C.ExpectColon))
    let s = match word((s, "expr")) {
        true => bump(s)
        false => report((s, C.ExpectExpression))
    }
    finish(s)
}

syntax_body : (State, SyntaxStyle) -> State
syntax_body (s, style) = {
    let s = expect((s, "FatArrow", C.ExpectFatArrow))
    match at((s, "Using")) {
        true => lower(bump(s))
        false => {
            let s = template_body((s, style))
            match both((at((s, "With")), permits_generators(style))) {
                true => template_generators(s)
                false => s
            }
        }
    }
}
is_declaration_style : SyntaxStyle -> Bool
is_declaration_style style = match style {
    DeclarationStyle => true
    _ => false
}
syntax_matcher : (State, SyntaxStyle) -> State
syntax_matcher (s, style) = matcher_flat((s, style, mark(s), false, false))
matcher_flat : (State, SyntaxStyle, Int, Bool, Bool) -> State
matcher_flat (s, style, before, previous, final_expr) = match either((failed(s), either((at((s, "FatArrow")), either((at((s, "LineEnd")), at((s, "EndOfFile")))))))) {
    true => matcher_end((s, style, previous, final_expr))
    false => match matcher_extended(s) {
        true => {
            let prefix = M.prefix((previous, not(I.equal((mark(s), before)))))
            let (s, summary) = matcher_sequence((wrap((s, before, C.SyntaxMatcherSequence)), "", false, is_declaration_style(style), prefix))
            let (_, final_expr, _) = matcher_summary(s)
            let complete = both((has_captures(s), either((final_expr, M.required_repeat(summary)))))
            finish(matcher_extended_end((s, style, complete)))
        }
        false => matcher_flat_item((s, style, before, previous))
    }
}
matcher_flat_item : (State, SyntaxStyle, Int, Bool) -> State
matcher_flat_item (s, style, before, previous) = match at((s, "Dollar")) {
    true => {
        let final_expr = nth_word((s, 3, "expr"))
        let s = syntax_capture((s, is_declaration_style(style), previous))
        matcher_flat((s, style, before, true, final_expr))
    }
    false => {
        let s = match either((at((s, "RightParen")), at((s, "RightBrace")))) {
            true => report((s, C.ExpectFatArrow))
            false => s
        }
        matcher_flat((bump(s), style, before, false, false))
    }
}
matcher_end : (State, SyntaxStyle, Bool, Bool) -> State
matcher_end (s, style, previous, final_expr) = match style {
    DeclarationStyle => s
    SuffixStyle => s
    _ => match both((previous, final_expr)) {
        true => s
        false => report((s, C.ExpectIdentifier))
    }
}
matcher_extended : State -> Bool
matcher_extended s = either((at((s, "LeftParen")), either((at((s, "LeftBrace")), both((at((s, "Dollar")), either((nth_at((s, 1, "LeftParen")), nth_word((s, 3, "block"))))))))))
syntax_capture : (State, Bool, Bool) -> State
syntax_capture (s, declaration, previous) = {
    let s = start((s, C.SyntaxCapture))
    let s = match both((previous, not(nth_word((s, 3, "block"))))) {
        true => report((s, C.ExpectIdentifier))
        false => s
    }
    let s = expect((s, "Dollar", C.ExpectIdentifier))
    let capture_name = metaname(s)
    let s = register_capture((s, capture_name))
    let s = match declaration {
        true => declaration_metaname(s)
        false => lower(s)
    }
    let s = expect((s, "Colon", C.ExpectColon))
    let final_expr = either((word((s, "expr")), word((s, "block"))))
    let previous = not(word((s, "block")))
    let s = set_summary((s, previous, final_expr, false))
    let s = match capture_kind((s, declaration)) {
        true => bump(s)
        false => report((s, C.ExpectIdentifier))
    }
    finish(s)
}
capture_kind : (State, Bool) -> Bool
capture_kind (s, declaration) = either((word((s, "ident")), either((word((s, "expr")), either((word((s, "block")), either((at((s, "Type")), both((declaration, either((word((s, "pattern")), word((s, "declaration"))))))))))))))
matcher_sequence : (State, String, Bool, Bool, M.Summary) -> (State, M.Summary)
matcher_sequence (s, closing, braces, declaration, summary) = match matcher_sequence_end((s, closing, braces)) {
    true => (s, summary)
    false => match either((at((s, "RightParen")), at((s, "RightBrace")))) {
        true => (report((s, C.ExpectIdentifier)), summary)
        false => {
            let primary = span(s)
            let (s, part) = matcher_part((s, declaration))
            let (s, next) = M.combine((s, summary, part, primary))
            matcher_sequence((s, closing, braces, declaration, next))
        }
    }
}
matcher_sequence_end : (State, String, Bool) -> Bool
matcher_sequence_end (s, closing, braces) = either((failed(s), either((at((s, closing)), either((at((s, "FatArrow")), either((at((s, "EndOfFile")), both((not(braces), at((s, "LineEnd"))))))))))))
matcher_part : (State, Bool) -> (State, M.Summary)
matcher_part (s, declaration) = match PS.current_kind(s) {
    T.LeftParen => matcher_group((s, "RightParen", false, declaration))
    T.LeftBrace => matcher_group((s, "RightBrace", true, declaration))
    T.Dollar => match nth_at((s, 1, "LeftParen")) {
        true => matcher_repeat((s, declaration))
        false => {
            let kind = matcher_capture_kind(nth((s, 3)))
            (syntax_capture((s, declaration, false)), M.capture(kind))
        }
    }
    token => (set_summary((bump(s), false, false, false)), M.literal(token))
}
matcher_capture_kind : T.TokenKind -> M.CaptureKind
matcher_capture_kind token = match token {
    T.Type => M.TypeCapture
    T.Identifier(text) => capture_kind_word(text)
    _ => M.IdentCapture
}
capture_kind_word : String -> M.CaptureKind
capture_kind_word text = match S.equal((text, "expr")) {
    true => M.ExprCapture
    false => match S.equal((text, "block")) {
        true => M.BlockCapture
        false => capture_kind_word_other(text)
    }
}
capture_kind_word_other : String -> M.CaptureKind
capture_kind_word_other text = match S.equal((text, "pattern")) {
    true => M.PatternCapture
    false => match S.equal((text, "declaration")) {
        true => M.DeclarationCapture
        false => M.IdentCapture
    }
}
matcher_group : (State, String, Bool, Bool) -> (State, M.Summary)
matcher_group (s, closing, braces, declaration) = {
    let opening = PS.current_kind(s)
    let s = enter((bump(start((s, C.SyntaxMatcherGroup))), 1))
    let (s, _) = matcher_sequence((s, closing, braces, declaration, M.empty ()))
    let expected = match braces {
        true => C.ExpectRightBrace
        false => C.ExpectRightParen
    }
    let s = finish(leave((expect((s, closing, expected)), 1)))
    (set_summary((s, false, false, false)), M.literal(opening))
}
matcher_repeat : (State, Bool) -> (State, M.Summary)
matcher_repeat (s, declaration) = {
    let opening = span(s)
    let s = enter((bump(bump(start((s, C.SyntaxMatcherRepeat)))), 1))
    let (s, body) = matcher_sequence((s, "RightParen", false, declaration, M.empty ()))
    let s = expect((s, "RightParen", C.ExpectRightParen))
    let separator_span = span(s)
    let (s, separator) = matcher_separator(s)
    let optional = at((s, "Question"))
    let s = match (optional, separator) {
        (true, Some(_)) => report((s, C.ExpectIdentifier))
        _ => s
    }
    let nullable = either((optional, at((s, "Star"))))
    let required = at((s, "Plus"))
    let s = match repetition_operator(s) {
        true => bump(s)
        false => report((s, C.ExpectIdentifier))
    }
    let primary = match separator {
        Some(_) => separator_span
        None => opening
    }
    let (s, summary) = M.repeat((s, body, separator, nullable, required, optional, primary))
    let s = finish(leave((s, 1)))
    (set_summary((s, M.last_capture(summary), false, required)), summary)
}
matcher_separator : State -> (State, Option<T.TokenKind>)
matcher_separator s = match repetition_operator(s) {
    true => (s, None)
    false => match separator_forbidden(PS.current_kind(s)) {
        true => (report((s, C.ExpectIdentifier)), None)
        false => (bump(s), Some(PS.current_kind(s)))
    }
}
separator_forbidden : T.TokenKind -> Bool
separator_forbidden token = match token {
    T.Dollar => true
    T.FatArrow => true
    T.LineEnd => true
    T.LeftParen => true
    T.RightParen => true
    T.LeftBrace => true
    T.RightBrace => true
    T.EndOfFile => true
    _ => false
}

repetition_operator : State -> Bool
repetition_operator s = either((at((s, "Star")), either((at((s, "Plus")), at((s, "Question"))))))

template_body : (State, SyntaxStyle) -> State
template_body (s, style) = {
    let old = mode(s)
    let next = match style {
        DeclarationStyle => 4
        DeriveStyle => 7
        _ => 3
    }
    let s = template_group((set_mode((start((s, C.TemplateBody)), next)), "RightBrace", "LeftBrace"))
    finish(set_mode((s, old)))
}
template_group : (State, String, String) -> State
template_group (s, closing, opening) = match at((s, opening)) {
    true => leave((template_tokens((enter((bump(s), 1)), closing)), 1))
    false => report((s, C.ExpectLeftBrace))
}

template_tokens : (State, String) -> State
template_tokens (s, closing) = match either((failed(s), at((s, closing)))) {
    true => optional((s, closing))
    false => match at((s, "EndOfFile")) {
        true => report((s, C.ExpectRightBrace))
        false => template_token((s, closing))
    }
}
template_token : (State, String) -> State
template_token (s, closing) = match PS.current_kind(s) {
    T.RightParen => template_missing_close((s, closing))
    T.RightBrace => template_missing_close((s, closing))
    T.LeftBrace => template_tokens((template_group((s, "RightBrace", "LeftBrace")), closing))
    T.LeftParen => template_tokens((template_group((s, "RightParen", "LeftParen")), closing))
    T.SyntaxKeyword => match nth_at((s, 1, "LeftBrace")) {
        true => template_tokens((syntax_quote(s), closing))
        false => template_tokens((bump(s), closing))
    }
    T.Dollar => match nth_at((s, 1, "LeftBrace")) {
        true => template_tokens((syntax_escape(s), closing))
        false => match nth_at((s, 1, "LeftParen")) {
            true => template_tokens((template_repeat(s), closing))
            false => template_tokens((bump(s), closing))
        }
    }
    _ => template_tokens((bump(s), closing))
}
syntax_quote : State -> State
syntax_quote s = {
    let old = mode(s)
    let next = match either((I.equal((old, 3)), either((I.equal((old, 4)), I.equal((old, 7)))))) {
        true => old
        false => 2
    }
    let s = enter((expect((bump(start((s, C.SyntaxQuote))), "LeftBrace", C.ExpectLeftBrace)), 1))
    let s = expression(set_mode((optional((s, "LineEnd")), next)))
    finish(leave((set_mode((expect((optional((s, "LineEnd")), "RightBrace", C.ExpectRightBrace)), old)), 1)))
}
syntax_escape : State -> State
syntax_escape s = {
    let old = mode(s)
    let s = bump(start((s, C.SyntaxEscape)))
    let s = set_mode((s, 5))
    let s = match nth_at((s, 1, "LineEnd")) {
        true => block(s)
        false => leave((expect((expression(bump(enter((s, 1)))), "RightBrace", C.ExpectRightBrace)), 1))
    }
    finish(set_mode((s, old)))
}
quote_hole : State -> State
quote_hole s = {
    let s = bump(start((s, quote_hole_kind(s))))
    let s = match I.equal((mode(s), 4)) {
        true => declaration_metaname(s)
        false => match I.equal((mode(s), 2)) {
            true => lower(s)
            false => import_name(s)
        }
    }
    finish(s)
}

quote_hole_kind : State -> C.NodeKind
quote_hole_kind s = match I.equal((mode(s), 2)) {
    true => C.QuoteHole
    false => match I.equal((mode(s), 5)) {
        true => C.EscapeCaptureRead
        false => C.TemplateSplice
    }
}
template_generators : State -> State
template_generators s = {
    let s = enter((expect((bump(start((s, C.TemplateGeneratorClause))), "LeftBrace", C.ExpectLeftBrace)), 1))
    let s = optional((s, "LineEnd"))
    let s = match at((s, "RightBrace")) {
        true => report((s, C.ExpectIdentifier))
        false => s
    }
    finish(leave((expect((generator_bindings(s), "RightBrace", C.ExpectRightBrace)), 1)))
}
generator_bindings : State -> State
generator_bindings s = match either((at((s, "RightBrace")), at((s, "EndOfFile")))) {
    true => s
    false => {
        let s = expect((start((s, C.TemplateGenerator)), "Dollar", C.ExpectIdentifier))
        let s = expect_word((import_name(s), "from"))
        let old = mode(s)
        let old_stop = stop_depth(s)
        let s = start((s, C.TemplateGeneratorSeed))
        let s = set_stop_depth((set_mode((s, 6)), depth(s)))
        let s = finish(set_stop_depth((set_mode((expression(s), old)), old_stop)))
        let s = expect_word((s, "step"))
        let s = match at((s, "UpperIdentifier")) {
            true => qualified((s, false))
            false => syntax_name(s)
        }
        let s = finish(s)
        match at((s, "LineEnd")) {
            true => generator_bindings(bump(s))
            false => match at((s, "RightBrace")) {
                true => s
                false => report((s, C.ExpectLineEnd))
            }
        }
    }
}

valid_kind : State -> Bool
valid_kind s = either((S.equal((name(s), "Type")), either((S.equal((name(s), "Scope")), either((S.equal((name(s), "EffectRow")), either((S.equal((name(s), "Trace")), S.equal((name(s), "Dimension"))))))))))

allows_escape : Int -> Bool
allows_escape m = either((I.equal((m, 2)), either((I.equal((m, 3)), either((I.equal((m, 4)), I.equal((m, 7))))))))

dollar_expression : State -> State
dollar_expression s = match I.equal((mode(s), 0)) {
    true => report_at((s, "parse.expected-operand", C.ExpectOperand, span(s)))
    false => match both((nth_at((s, 1, "LeftBrace")), allows_escape(mode(s)))) {
        true => syntax_escape(s)
        false => quote_hole(s)
    }
}

logical_comparison_right : State -> State
logical_comparison_right s = {
    let ByteSpan(_, end) = span(s)
    let less = at((s, "Less"))
    let s = bump(s)
    let ByteSpan(start, _) = span(s)
    let s = match both((less, both((at((s, "Equal")), I.equal((start, end)))))) {
        true => bump(s)
        false => s
    }
    logical_term(s)
}

proposition_match : State -> State
proposition_match s = {
    let s = logical_term(bump(start((s, C.PropositionMatch))))
    let s = expect((expect((s, "LeftBrace", C.ExpectLeftBrace)), "LineEnd", C.ExpectLineEnd))
    let s = match either((at((s, "RightBrace")), at((s, "EndOfFile")))) {
        true => report((s, C.ExpectPattern))
        false => s
    }
    finish(expect((proposition_arms(s), "RightBrace", C.ExpectRightBrace)))
}
proposition_arms : State -> State
proposition_arms s = match either((at((s, "RightBrace")), at((s, "EndOfFile")))) {
    true => s
    false => {
        let s = finish(proposition(expect((pattern(start((s, C.PropositionArm))), "FatArrow", C.ExpectFatArrow))))
        match at((s, "LineEnd")) {
            true => proposition_arms(bump(s))
            false => s
        }
    }
}

reject_import_line : (State, C.ExpectedForm) -> State
reject_import_line (s, expected) = finish(consume_header_line(report((start((s, C.Error)), expected))))
consume_header_line : State -> State
consume_header_line s = match either((at((s, "LineEnd")), at((s, "EndOfFile")))) {
    true => s
    false => consume_header_line(bump(s))
}

missing_operand : (State, ByteSpan) -> State
missing_operand (s, opening) = {
    let owner = either((line_boundary(s), at((s, "RightParen"))))
    let s = report_at((s, "parse.expected-operand", C.ExpectOperand, opening))
    match owner {
        true => pending(s)
        false => related_current(s)
    }
}
resolve_line : (State, Int) -> State
resolve_line (s, since) = match at((s, "LineEnd")) {
    true => resolve_pending((s, since, "logical-line-end"))
    false => match at((s, "RightBrace")) {
        true => resolve_pending((s, since, "block-closing-brace"))
        false => match at((s, "EndOfFile")) {
            true => resolve_pending((s, since, "end-of-file"))
            false => s
        }
    }
}

valid_syntax_name : State -> Bool
valid_syntax_name s = match PS.current_kind(s) {
    T.Identifier(text) => match B.at((S.to_utf8(text), 0)) {
        B.ByteAt(byte) => both((not(is_less((byte, 97))), not(is_less((122, byte)))))
        _ => false
    }
    _ => false
}

builtin_syntax_path : State -> Bool
builtin_syntax_path s = {
    let words = both((nth_word((s, 1, "builtin")), both((nth_word((s, 3, "compiler")), nth_at((s, 5, "SyntaxKeyword"))))))
    let dots = both((nth_at((s, 2, "Dot")), nth_at((s, 4, "Dot"))))
    both((at((s, "At")), both((words, both((dots, not(nth_at((s, 6, "Dot")))))))))
}

metaname : State -> String
metaname s = match PS.current_kind(s) {
    T.Identifier(text) => text
    T.UpperIdentifier(text) => text
    k => {
        let (tag, _) = T.kind_tag_and_payload(k)
        tag
    }
}
matcher_extended_end : (State, SyntaxStyle, Bool) -> State
matcher_extended_end (s, style, complete) = match style {
    DeclarationStyle => s
    SuffixStyle => s
    _ => match complete {
        true => s
        false => report((s, C.ExpectIdentifier))
    }
}

permits_generators : SyntaxStyle -> Bool
permits_generators style = match style {
    DeclarationStyle => true
    DeriveStyle => true
    _ => false
}

template_missing_close : (State, String) -> State
template_missing_close (s, closing) = match S.equal((closing, "RightParen")) {
    true => report((s, C.ExpectRightParen))
    false => report((s, C.ExpectRightBrace))
}

recover_parameter_name : State -> State
recover_parameter_name s = match PS.current_kind(s) {
    T.Colon => s
    T.Comma => s
    T.Greater => s
    T.LineEnd => s
    T.EndOfFile => s
    T.Equal => s
    T.LeftParen => s
    T.LeftBrace => s
    _ => bump(s)
}

derive_capture : State -> State
derive_capture s = match at((s, "Dollar")) {
    true => {
        let s = syntax_name(bump(start((s, C.SyntaxCapture))))
        let s = expect((s, "Colon", C.ExpectColon))
        finish(expect_word((s, "ident")))
    }
    false => s
}
derive_matcher_end : State -> State
derive_matcher_end s = match either((at((s, "FatArrow")), line_boundary(s))) {
    true => s
    false => consume_to_arrow(report((s, C.ExpectFatArrow)))
}
consume_to_arrow : State -> State
consume_to_arrow s = match either((at((s, "FatArrow")), line_boundary(s))) {
    true => s
    false => consume_to_arrow(bump(s))
}
operand_matcher_end : State -> State
operand_matcher_end s = {
    let (previous, final_expr, required) = matcher_summary(s)
    match both((final_expr, both((not(previous), not(required))))) {
        true => s
        false => report((s, C.ExpectExpression))
    }
}
declaration_metaname : State -> State
declaration_metaname s = match valid_metaname(PS.current_kind(s)) {
    true => bump(s)
    false => report((s, C.ExpectIdentifier))
}
valid_metaname : T.TokenKind -> Bool
valid_metaname kind = match kind {
    T.Identifier(_) => true
    T.UpperIdentifier(_) => true
    T.True => true
    T.False => true
    T.Fn => true
    T.Let => true
    T.Rec => true
    T.And => true
    T.Type => true
    T.Newtype => true
    T.Match => true
    T.With => true
    T.Using => true
    T.Import => true
    T.SyntaxKeyword => true
    T.As => true
    T.Pub => true
    T.Opaque => true
    T.Interface => true
    T.Impl => true
    T.Where => true
    T.IntType => true
    T.BytesType => true
    T.StringType => true
    T.BoolType => true
    T.UnitType => true
    _ => false
}

template_repeat : State -> State
template_repeat s = {
    let s = template_group((bump(s), "RightParen", "LeftParen"))
    let quantified = either((at((s, "Star")), at((s, "Plus"))))
    let s = match both((not(quantified), either((nth_at((s, 1, "Star")), nth_at((s, 1, "Plus")))))) {
        true => bump(s)
        false => s
    }
    match either((at((s, "Star")), at((s, "Plus")))) {
        true => template_repeat_generator(bump(s))
        false => s
    }
}
template_repeat_generator : State -> State
template_repeat_generator s = {
    let allowed = either((I.equal((mode(s), 4)), I.equal((mode(s), 7))))
    match both((allowed, both((at((s, "With")), nth_at((s, 1, "LeftBrace")))))) {
        true => template_generators(s)
        false => s
    }
}
