//! Match selected syntax over the grammar cursor using category-specific parser callbacks.
import @builtin.integer as I
import @builtin.string as S
import @std.core.option (Option, None, Some)
import @std.data.list (List, Nil, Cons)
import @stage1.lex.token as T
import @stage1.parse.cst as C
import @stage1.parse.state as PS
import @stage1.parse.state (State, nth, nth_at, depth, diagnostic_count, failed, start, finish, bump, report, enter, leave, position, either, both, not)
import @stage1.expand.syntax_env as SE
import @stage1.surface.ast as A

/// The body grammar parses each typed capture on the selected matcher's cursor.
pub type Categories = Categories((State, A.SyntaxCaptureCategory, Bool) -> State, (State, A.SyntaxCaptureCategory) -> Bool)

pub selected_head : State -> Option<(A.SyntaxStyle, List<A.SyntaxMatcherPart>)>
selected_head s = match PS.selected_matchers(s) {
    Some(env) => selected_head_in((s, env))
    None => None
}

selected_head_in : (State, SE.MatcherEnv) -> Option<(A.SyntaxStyle, List<A.SyntaxMatcherPart>)>
selected_head_in (s, env) = match PS.current_kind(s) {
    T.Identifier(name) => selected_head_named((s, env, name))
    T.With => selected_head_named((s, env, "with"))
    _ => None
}

selected_head_named : (State, SE.MatcherEnv, String) -> Option<(A.SyntaxStyle, List<A.SyntaxMatcherPart>)>
selected_head_named (s, env, name) = match SE.lookup_named_syntax_context((env, name, PS.current_context(s))) {
    Some(selected) => {
        let SE.SelectedSyntax(exp, _, _, _) = selected
        let SE.SyntaxExport(_, _, style, _, parts, _, _) = exp
        Some((style, parts))
    }
    None => None
}

pub prefix_matcher : State -> Option<List<A.SyntaxMatcherPart>>
prefix_matcher s = match selected_head(s) {
    Some((A.SyntaxPrefix, parts)) => Some(parts)
    Some((A.SyntaxOperandFirst, parts)) => Some(parts)
    _ => None
}

pub declaration_matcher : State -> Option<List<A.SyntaxMatcherPart>>
declaration_matcher s = match selected_head(s) {
    Some((A.SyntaxDeclarationStyle, parts)) => Some(parts)
    _ => None
}

pub reserved_expression_head : State -> Bool
reserved_expression_head s = match selected_head(s) {
    Some((A.SyntaxPrefix, _)) => true
    Some((A.SyntaxSuffix, _)) => true
    Some((A.SyntaxOperandFirst, _)) => true
    _ => false
}

kind_equal : (T.TokenKind, T.TokenKind) -> Bool
kind_equal (a, b) = {
    let (a_tag, a_text) = T.kind_tag_and_payload(a)
    let (b_tag, b_text) = T.kind_tag_and_payload(b)
    match S.equal((a_tag, b_tag)) {
        true => match (a_text, b_text) {
            (None, None) => true
            (Some(l), Some(r)) => S.equal((l, r))
            _ => false
        }
        false => false
    }
}

kind_in : (T.TokenKind, List<T.TokenKind>) -> Bool
kind_in (kind, kinds) = match kinds {
    Nil => false
    Cons(other, rest) => match kind_equal((kind, other)) {
        true => true
        false => kind_in((kind, rest))
    }
}

pub capture_stop : (State, T.TokenKind) -> Bool
capture_stop (s, kind) = match PS.capture_stops(s) {
    Nil => false
    stops => matches_capture_stop((depth(s), kind, stops))
}

pub at_capture_stop : State -> Bool
at_capture_stop s = match PS.capture_stops(s) {
    Nil => false
    stops => matches_capture_stop((depth(s), PS.current_kind(s), stops))
}

matches_capture_stop : (Int, T.TokenKind, List<PS.CaptureStop>) -> Bool
matches_capture_stop (d, kind, stops) = match stops {
    Nil => false
    Cons(PS.CaptureStop(at_depth, kinds), rest) => match both((I.equal((d, at_depth)), kind_in((kind, kinds)))) {
        true => true
        false => matches_capture_stop((d, kind, rest))
    }
}

/// Tokens that can end the preceding capture at the current matcher depth.
matcher_follow : (List<A.SyntaxMatcherPart>, List<T.TokenKind>) -> List<T.TokenKind>
matcher_follow (parts, outer) = match parts {
    Nil => outer
    Cons(part, rest) => match part {
        A.MatcherLiteral(kind, _) => Cons(kind, Nil)
        A.MatcherGroup(body, _) => matcher_follow((body, Nil))
        A.MatcherOptional(body, _) => matcher_follow((body, matcher_follow((rest, outer))))
        A.MatcherRepeat(body, _, required, _) => match required {
            true => matcher_follow((body, Nil))
            false => matcher_follow((body, matcher_follow((rest, outer))))
        }
        A.MatcherCapture(_, A.CaptureBlock, _) => Cons(T.LeftBrace, Nil)
        A.MatcherCapture(_, _, _) => Nil
    }
}

matches_parts : (State, List<A.SyntaxMatcherPart>, List<T.TokenKind>, Bool, Categories) -> State
matches_parts (s, parts, boundary, allow_suffix, categories) = match parts {
    Nil => s
    Cons(part, rest) => match failed(s) {
        true => s
        false => {
            let count = diagnostic_count(s)
            let s = match_part((s, part, rest, boundary, allow_suffix, categories))
            match I.equal((diagnostic_count(s), count)) {
                true => matches_parts((s, rest, boundary, allow_suffix, categories))
                false => continue_after_part_diag((s, part, rest, boundary, allow_suffix, categories))
            }
        }
    }
}

continue_after_part_diag : (State, A.SyntaxMatcherPart, List<A.SyntaxMatcherPart>, List<T.TokenKind>, Bool, Categories) -> State
continue_after_part_diag (s, part, rest, boundary, allow_suffix, categories) = match part {
    A.MatcherCapture(_, _, _) => match kind_in((PS.current_kind(s), matcher_follow((rest, boundary)))) {
        true => matches_parts((s, rest, boundary, allow_suffix, categories))
        false => s
    }
    _ => s
}

last_part : List<A.SyntaxMatcherPart> -> Bool
last_part Nil = true
last_part _ = false


match_part : (State, A.SyntaxMatcherPart, List<A.SyntaxMatcherPart>, List<T.TokenKind>, Bool, Categories) -> State
match_part (s, part, rest, boundary, allow_suffix, categories) = match part {
    A.MatcherLiteral(kind, _) => match_literal((s, kind))
    A.MatcherCapture(_, category, _) => match_capture((s, category, matcher_follow((rest, boundary)), allow_suffix, categories))
    A.MatcherGroup(body, _) => match_group((s, body, allow_suffix, categories))
    A.MatcherOptional(body, _) => match_repeat((s, body, None, false, true, matcher_follow((rest, boundary)), allow_suffix, last_part(rest), categories))
    A.MatcherRepeat(body, separator, required, _) => match_repeat((s, body, separator, required, false, matcher_follow((rest, boundary)), allow_suffix, last_part(rest), categories))
}

match_literal : (State, T.TokenKind) -> State
match_literal (s, kind) = match kind_equal((PS.current_kind(s), kind)) {
    true => bump(s)
    false => report((s, C.ExpectIdentifier))
}

match_group : (State, List<A.SyntaxMatcherPart>, Bool, Categories) -> State
match_group (s, parts, allow_suffix, categories) = {
    let s = enter((start((s, C.SyntaxMatchedGroup)), 1))
    finish(leave((matches_parts((s, parts, Nil, allow_suffix, categories)), 1)))
}

match_capture : (State, A.SyntaxCaptureCategory, List<T.TokenKind>, Bool, Categories) -> State
match_capture (s, category, boundary, allow_suffix, categories) = {
    let s = start((s, C.SyntaxCapturedArgument))
    let stops = PS.capture_stops(s)
    let s = PS.set_capture_stops((s, Cons(PS.CaptureStop(depth(s), boundary), stops)))
    let Categories(parse_capture, _) = categories
    let s = parse_capture((s, category, allow_suffix))
    finish(PS.set_capture_stops((s, stops)))
}

capture_arity : List<A.SyntaxMatcherPart> -> Int
capture_arity parts = match parts {
    Nil => 0
    Cons(part, rest) => {
        let lanes = match part {
            A.MatcherLiteral(_, _) => 0
            A.MatcherCapture(_, _, _) => 1
            A.MatcherGroup(body, _) => capture_arity(body)
            A.MatcherRepeat(body, _, _, _) => capture_arity(body)
            A.MatcherOptional(body, _) => capture_arity(body)
        }
        I.add((lanes, capture_arity(rest)))
    }
}

starts_matcher : (State, List<A.SyntaxMatcherPart>, Categories) -> Bool
starts_matcher (s, parts, categories) = match parts {
    Nil => false
    Cons(part, rest) => match part {
        A.MatcherLiteral(kind, _) => kind_equal((PS.current_kind(s), kind))
        A.MatcherGroup(body, _) => starts_matcher((s, body, categories))
        A.MatcherOptional(body, _) => either((starts_matcher((s, body, categories)), starts_matcher((s, rest, categories))))
        A.MatcherRepeat(body, _, required, _) => either((starts_matcher((s, body, categories)), both((not(required), starts_matcher((s, rest, categories))))))
        A.MatcherCapture(_, category, _) => {
            let Categories(_, starts_capture) = categories
            starts_capture((s, category))
        }
    }
}

match_repeat : (State, List<A.SyntaxMatcherPart>, Option<T.TokenKind>, Bool, Bool, List<T.TokenKind>, Bool, Bool, Categories) -> State
match_repeat (s, body, separator, required, once, boundary, allow_suffix, trailing, categories) = {
    let s = start((s, C.SyntaxMatchedRepeat))
    let s = finish(start((s, C.SyntaxCaptureArity(capture_arity(body)))))
    let at_follow = kind_in((PS.current_kind(s), boundary))
    let s = match both((not(at_follow), starts_matcher((s, body, categories)))) {
        true => match_iteration((s, body, separator, once, boundary, allow_suffix, trailing, categories))
        false => match required {
            true => report((s, C.ExpectIdentifier))
            false => s
        }
    }
    finish(s)
}

match_iteration : (State, List<A.SyntaxMatcherPart>, Option<T.TokenKind>, Bool, List<T.TokenKind>, Bool, Bool, Categories) -> State
match_iteration (s, body, separator, once, boundary, allow_suffix, trailing, categories) = {
    let before = position(s)
    let diagnostic_before = diagnostic_count(s)
    let stop = match separator {
        Some(kind) => Cons(kind, boundary)
        None => match once {
            true => boundary
            false => matcher_follow((body, boundary))
        }
    }
    let s = finish(matches_parts((start((s, C.SyntaxMatchedIteration)), body, stop, allow_suffix, categories)))
    let done = either((once, either((failed(s), either((I.equal((before, position(s))), not(I.equal((diagnostic_before, diagnostic_count(s))))))))))
    match done {
        true => s
        false => match_next_iteration((s, body, separator, boundary, allow_suffix, trailing, categories))
    }
}

match_next_iteration : (State, List<A.SyntaxMatcherPart>, Option<T.TokenKind>, List<T.TokenKind>, Bool, Bool, Categories) -> State
match_next_iteration (s, body, separator, boundary, allow_suffix, trailing, categories) = match separator {
    Some(kind) => match kind_equal((PS.current_kind(s), kind)) {
        true => match_iteration((bump(s), body, separator, false, boundary, allow_suffix, trailing, categories))
        false => s
    }
    None => {
        let start = both((not(kind_in((PS.current_kind(s), boundary))), starts_matcher((s, body, categories))))
        let prefer_suffix = both((trailing, both((selected_suffix(s), not(starts_clause((s, 0, body)))))))
        match both((start, not(prefer_suffix))) {
            true => match_iteration((s, body, None, false, boundary, allow_suffix, trailing, categories))
            false => s
        }
    }
}

selected_suffix : State -> Bool
selected_suffix s = match selected_head(s) {
    Some((A.SyntaxSuffix, _)) => true
    Some((A.SyntaxOperandFirst, _)) => true
    _ => false
}

/// A trailing repeated clause takes a shared suffix spelling only when its fixed prefix matches.
starts_clause : (State, Int, List<A.SyntaxMatcherPart>) -> Bool
starts_clause (s, distance, parts) = match parts {
    Nil => true
    Cons(part, rest) => match part {
        A.MatcherLiteral(kind, _) => match kind_equal((nth((s, distance)), kind)) {
            true => starts_clause((s, I.add((distance, 1)), rest))
            false => false
        }
        A.MatcherCapture(_, A.CaptureIdent, _) => match nth((s, distance)) {
            T.Identifier(_) => starts_clause((s, I.add((distance, 1)), rest))
            T.UpperIdentifier(_) => starts_clause((s, I.add((distance, 1)), rest))
            _ => false
        }
        A.MatcherCapture(_, A.CaptureBlock, _) => nth_at((s, distance, "LeftBrace"))
        A.MatcherOptional(Cons(A.MatcherLiteral(kind, _), _), _) => match kind_equal((nth((s, distance)), kind)) {
            true => true
            false => starts_clause((s, distance, rest))
        }
        _ => true
    }
}

pub match_invocation : (State, List<A.SyntaxMatcherPart>, C.NodeKind, Categories) -> State
match_invocation (s, parts, kind, categories) = finish(match_invocation_tail((start((s, kind)), parts, true, categories)))

pub match_invocation_tail : (State, List<A.SyntaxMatcherPart>, Bool, Categories) -> State
match_invocation_tail (s, parts, allow_suffix, categories) = {
    let stops = PS.capture_stops(s)
    let s = enter_with_stops(bump(s))
    let s = leave((matches_parts((s, parts, Nil, allow_suffix, categories)), 1))
    PS.set_capture_stops((s, stops))
}

pub enter_with_stops : State -> State
enter_with_stops s = {
    let increased = enter((s, 1))
    PS.set_capture_stops((increased, inherit_stops((PS.capture_stops(s), depth(s), depth(increased)))))
}

inherit_stops : (List<PS.CaptureStop>, Int, Int) -> List<PS.CaptureStop>
inherit_stops (stops, from, to) = match stops {
    Nil => Nil
    Cons(PS.CaptureStop(at_depth, kinds), rest) => match I.equal((at_depth, from)) {
        true => Cons(PS.CaptureStop(to, kinds), inherit_stops((rest, from, to)))
        false => Cons(PS.CaptureStop(at_depth, kinds), inherit_stops((rest, from, to)))
    }
}

pub selected_infix : State -> Bool
selected_infix s = match PS.selected_matchers(s) {
    None => false
    Some(env) => selected_infix_in((s, env))
}

selected_infix_in : (State, SE.MatcherEnv) -> Bool
selected_infix_in (s, env) = {
    let op = match PS.current_kind(s) {
        T.Plus => Some(A.OpAdd)
        T.Star => Some(A.OpMul)
        T.Slash => Some(A.OpDiv)
        T.EqualEqual => Some(A.OpEq)
        T.TripleBang => Some(A.OpTripleBang)
        T.PipeForward => Some(A.OpPipeForward)
        _ => None
    }
    match op {
        Some(op) => match SE.lookup_infix_syntax_context((env, op, PS.current_context(s))) {
            Some(_) => true
            None => false
        }
        None => false
    }
}
