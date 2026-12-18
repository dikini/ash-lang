//! Token substitution for templates selected by the body parser.
import @builtin.string as S
import @std.core.option (Option, None, Some)
import @std.data.list (List, Nil, Cons, append, reverse)
import @stage1.source (ByteSpan)
import @stage1.lex.token as T
import @stage1.surface.ast as A
import @stage1.expand.host_tokens (identifier_kind)

type Binding = Binding(String, A.SyntaxArg)

pub render : (A.SyntaxStyle, List<A.SyntaxMatcherPart>, List<A.SyntaxArg>, List<A.SurfaceToken>, A.SyntaxContext, ByteSpan) -> Option<List<A.SurfaceToken>>
render (style, parts, args, template, context, span) = {
    let body = match style {
        A.SyntaxDeclarationStyle => declaration_body(template)
        A.SyntaxDeriveStyle => declaration_body(template)
        _ => template
    }
    substitute((body, bind((capture_names(parts), args)), context, span))
}

declaration_body : List<A.SurfaceToken> -> List<A.SurfaceToken>
declaration_body tokens = match tokens {
    Cons(A.SurfaceToken(T.LeftBrace, _, _), body) => match reverse(body) {
        Cons(A.SurfaceToken(T.RightBrace, _, _), reversed_body) => trim_leading_line_ends(reverse(reversed_body))
        _ => trim_leading_line_ends(tokens)
    }
    _ => trim_leading_line_ends(tokens)
}

trim_leading_line_ends : List<A.SurfaceToken> -> List<A.SurfaceToken>
trim_leading_line_ends tokens = match tokens {
    Cons(A.SurfaceToken(T.LineEnd, _, _), rest) => trim_leading_line_ends(rest)
    _ => tokens
}

capture_names : List<A.SyntaxMatcherPart> -> List<String>
capture_names parts = match parts {
    Nil => Nil
    Cons(part, rest) => append((part_names(part), capture_names(rest)))
}

part_names : A.SyntaxMatcherPart -> List<String>
part_names part = match part {
    A.MatcherCapture(A.SpannedName(name, _, _), _, _) => Cons(name, Nil)
    A.MatcherGroup(body, _) => capture_names(body)
    A.MatcherRepeat(body, _, _, _) => capture_names(body)
    A.MatcherOptional(body, _) => capture_names(body)
    A.MatcherLiteral(_, _) => Nil
}

bind : (List<String>, List<A.SyntaxArg>) -> List<Binding>
bind (names, args) = match (names, args) {
    (Cons(name, rest), Cons(arg, more)) => Cons(Binding(name, arg), bind((rest, more)))
    _ => Nil
}

lookup : (List<Binding>, String) -> Option<A.SyntaxArg>
lookup (bindings, name) = match bindings {
    Nil => None
    Cons(Binding(candidate, arg), rest) => match S.equal((name, candidate)) {
        true => Some(arg)
        false => lookup((rest, name))
    }
}

substitute : (List<A.SurfaceToken>, List<Binding>, A.SyntaxContext, ByteSpan) -> Option<List<A.SurfaceToken>>
substitute (tokens, bindings, context, span) = match tokens {
    Nil => Some(Nil)
    Cons(A.SurfaceToken(T.Dollar, _, _), rest) => substitute_dollar((rest, bindings, context, span))
    Cons(A.SurfaceToken(kind, tok_span, _), rest) => add_tokens((Cons(A.SurfaceToken(kind, span, literal_context((context, tok_span))), Nil), substitute((rest, bindings, context, span))))
}

literal_context : (A.SyntaxContext, ByteSpan) -> A.SyntaxContext
literal_context (context, tok_span) = match context {
    A.DefinitionContext(owner, mark, _) => A.DefinitionContext(owner, mark, Some((owner, tok_span)))
    _ => context
}

substitute_dollar : (List<A.SurfaceToken>, List<Binding>, A.SyntaxContext, ByteSpan) -> Option<List<A.SurfaceToken>>
substitute_dollar (tokens, bindings, context, span) = match tokens {
    Cons(A.SurfaceToken(T.LeftParen, _, _), rest) => {
        let (body, after) = take_group((rest, Nil))
        let (separator, tail) = repeat_suffix(after)
        match substitute_repeat((body, repeated_bindings((body, bindings)), separator, context, span)) {
            Some(part) => add_tokens((part, substitute((tail, bindings, context, span))))
            None => None
        }
    }
    Cons(A.SurfaceToken(kind, _, _), rest) => match T.metaname_spelling(kind) {
        Some(name) => match lookup((bindings, name)) {
            Some(A.SyntaxArgRepeated(_, _)) => None
            Some(arg) => add_tokens((capture_tokens((Some(arg), context)), substitute((rest, bindings, context, span))))
            None => None
        }
        None => None
    }
    _ => None
}

add_tokens : (List<A.SurfaceToken>, Option<List<A.SurfaceToken>>) -> Option<List<A.SurfaceToken>>
add_tokens (head, tail) = match tail {
    Some(rest) => Some(append((head, rest)))
    None => None
}

capture_tokens : (Option<A.SyntaxArg>, A.SyntaxContext) -> List<A.SurfaceToken>
capture_tokens (arg, context) = match arg {
    Some(A.SyntaxArgCaptured(inner, tokens, span)) => match inner {
        A.SyntaxArgExpr(_, _) => protected_tokens((T.ProtectedExpressionStart, tokens, span, context))
        A.SyntaxArgType(_, _) => protected_tokens((T.ProtectedTypeStart, tokens, span, context))
        A.SyntaxArgPattern(_, _) => protected_tokens((T.ProtectedPatternStart, tokens, span, context))
        A.SyntaxArgDecl(decl_tokens, decl_span) => protected_tokens((T.ProtectedDeclarationStart, decl_tokens, decl_span, context))
        _ => tokens
    }
    Some(A.SyntaxArgIdent(A.SpannedName(name, span, context))) => Cons(A.SurfaceToken(identifier_kind(name), span, context), Nil)
    Some(A.SyntaxArgTokens(tokens, _)) => tokens
    _ => Nil
}

protected_tokens : (T.TokenKind, List<A.SurfaceToken>, ByteSpan, A.SyntaxContext) -> List<A.SurfaceToken>
protected_tokens (kind, tokens, span, context) = {
    let start = A.SurfaceToken(kind, span, context)
    let end = A.SurfaceToken(T.ProtectedEnd, span, A.SourceContext)
    Cons(start, append((tokens, Cons(end, Nil))))
}

take_group : (List<A.SurfaceToken>, List<A.SurfaceToken>) -> (List<A.SurfaceToken>, List<A.SurfaceToken>)
take_group (tokens, acc) = match tokens {
    Nil => (reverse(acc), Nil)
    Cons(A.SurfaceToken(T.RightParen, _, _), rest) => (reverse(acc), rest)
    Cons(A.SurfaceToken(T.LeftParen, span, context), rest) => {
        let (body, after) = take_group((rest, Nil))
        let wrapped = Cons(A.SurfaceToken(T.LeftParen, span, context), append((body, Cons(A.SurfaceToken(T.RightParen, span, context), Nil))))
        take_group((after, append((reverse(wrapped), acc))))
    }
    Cons(token, rest) => take_group((rest, Cons(token, acc)))
}

repeat_suffix : List<A.SurfaceToken> -> (Option<T.TokenKind>, List<A.SurfaceToken>)
repeat_suffix tokens = match tokens {
    Cons(A.SurfaceToken(T.Star, _, _), rest) => (None, rest)
    Cons(A.SurfaceToken(T.Plus, _, _), rest) => (None, rest)
    Cons(A.SurfaceToken(T.Question, _, _), rest) => (None, rest)
    Cons(A.SurfaceToken(kind, _, _), Cons(A.SurfaceToken(T.Star, _, _), rest)) => (Some(kind), rest)
    Cons(A.SurfaceToken(kind, _, _), Cons(A.SurfaceToken(T.Plus, _, _), rest)) => (Some(kind), rest)
    _ => (None, tokens)
}

mentions_capture : (List<A.SurfaceToken>, String) -> Bool
mentions_capture (tokens, name) = match tokens {
    Nil => false
    Cons(A.SurfaceToken(T.Dollar, _, _), Cons(A.SurfaceToken(kind, _, _), rest)) => match T.metaname_spelling(kind) {
        Some(word) => match S.equal((name, word)) {
            true => true
            false => mentions_capture((rest, name))
        }
        None => mentions_capture((rest, name))
    }
    Cons(_, rest) => mentions_capture((rest, name))
}

repeated_bindings : (List<A.SurfaceToken>, List<Binding>) -> List<Binding>
repeated_bindings (body, bindings) = match bindings {
    Nil => Nil
    Cons(binding, rest) => {
        let Binding(name, _) = binding
        match mentions_capture((body, name)) {
            true => Cons(binding, repeated_bindings((body, rest)))
            false => repeated_bindings((body, rest))
        }
    }
}

repeat_row : List<Binding> -> Option<(List<Binding>, List<Binding>)>
repeat_row bindings = match bindings {
    Nil => Some((Nil, Nil))
    Cons(Binding(_, A.SyntaxArgRepeated(Nil, _)), _) => None
    Cons(Binding(name, A.SyntaxArgRepeated(Cons(arg, rest), span)), more) => match repeat_row(more) {
        None => None
        Some((row, next)) => Some((Cons(Binding(name, arg), row), Cons(Binding(name, A.SyntaxArgRepeated(rest, span)), next)))
    }
    Cons(binding, more) => match repeat_row(more) {
        None => None
        Some((row, next)) => Some((Cons(binding, row), Cons(binding, next)))
    }
}

has_repetition : List<Binding> -> Bool
has_repetition bindings = match bindings {
    Nil => false
    Cons(Binding(_, A.SyntaxArgRepeated(_, _)), _) => true
    Cons(_, rest) => has_repetition(rest)
}

has_live_repetition : List<Binding> -> Bool
has_live_repetition bindings = match bindings {
    Nil => false
    Cons(Binding(_, A.SyntaxArgRepeated(Cons(_, _), _)), _) => true
    Cons(_, rest) => has_live_repetition(rest)
}

substitute_repeat : (List<A.SurfaceToken>, List<Binding>, Option<T.TokenKind>, A.SyntaxContext, ByteSpan) -> Option<List<A.SurfaceToken>>
substitute_repeat (body, bindings, separator, context, span) = match has_repetition(bindings) {
    false => None
    true => substitute_rows((body, bindings, separator, context, span))
}

substitute_rows : (List<A.SurfaceToken>, List<Binding>, Option<T.TokenKind>, A.SyntaxContext, ByteSpan) -> Option<List<A.SurfaceToken>>
substitute_rows (body, bindings, separator, context, span) = match repeat_row(bindings) {
    None => match has_live_repetition(bindings) {
        true => None
        false => Some(Nil)
    }
    Some((row, remaining)) => append_rows((substitute((body, row, context, span)), substitute_rows((body, remaining, separator, context, span)), separator, context, span))
}

append_rows : (Option<List<A.SurfaceToken>>, Option<List<A.SurfaceToken>>, Option<T.TokenKind>, A.SyntaxContext, ByteSpan) -> Option<List<A.SurfaceToken>>
append_rows (head, tail, separator, context, span) = match (head, tail) {
    (Some(first), Some(rest)) => Some(append((first, interpose((rest, separator, context, span)))))
    _ => None
}

interpose : (List<A.SurfaceToken>, Option<T.TokenKind>, A.SyntaxContext, ByteSpan) -> List<A.SurfaceToken>
interpose (tail, separator, context, span) = match (tail, separator) {
    (Cons(_, _), Some(kind)) => Cons(A.SurfaceToken(kind, span, context), tail)
    _ => tail
}
