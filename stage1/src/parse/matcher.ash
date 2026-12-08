//! Temporary FIRST/FOLLOW summaries for restricted syntax definition matchers.
import @builtin.bytes as B
import @builtin.integer as I
import @builtin.string as S
import @std.core.option (Option, None, Some)
import @std.data.list (List, Nil, Cons, append, length)
import @stage1.lex.token as T
import @stage1.source (ByteSpan)
import @stage1.parse.cst as C
import @stage1.parse.state (State, charge, failed, report, report_at, error_at_span, both, either, not)

pub type CaptureKind = IdentCapture
    | ExprCapture
    | TypeCapture
    | BlockCapture
    | PatternCapture
    | DeclarationCapture
pub type First = Literal(T.TokenKind)
    | Capture(CaptureKind)
pub type PendingRepeat = PendingRepeat(List<First>, Option<T.TokenKind>, Bool)
pub type Summary = Summary(Bool, Bool, Bool, List<First>, List<PendingRepeat>, Bool)

pub empty : Unit -> Summary
empty () = Summary(true, false, false, Nil, Nil, false)
pub prefix : (Bool, Bool) -> Summary
prefix (previous, present) = Summary(not(present), previous, previous, Nil, Nil, false)
pub literal : T.TokenKind -> Summary
literal token = Summary(false, false, false, Cons(Literal(token), Nil), Nil, false)
pub capture : CaptureKind -> Summary
capture kind = {
    let edge = match kind {
        BlockCapture => false
        _ => true
    }
    Summary(false, edge, edge, Cons(Capture(kind), Nil), Nil, false)
}
pub last_capture : Summary -> Bool
last_capture (Summary(_, _, last, _, _, _)) = last
pub required_repeat : Summary -> Bool
required_repeat (Summary(_, _, _, _, _, required)) = required

/// Validates sequence boundaries after the concrete part has been completed.
pub combine : (State, Summary, Summary, ByteSpan) -> (State, Summary)
combine (s, sequence, part, primary) = {
    let Summary(nullable, first_capture, previous, first, pending, _) = sequence
    let Summary(part_nullable, part_first_capture, part_last, part_first, part_pending, required) = part
    let (s, overlap) = pending_overlap((s, pending, part_first))
    let s = match overlap {
        true => error_at_span((s, "parse.matcher-repetition-ambiguous", primary))
        false => match both((previous, part_first_capture)) {
            true => report_at((s, "parse.expected-form", C.ExpectIdentifier, primary))
            false => s
        }
    }
    let s = charge((s, I.add((length(first), I.add((length(part_first), I.add((length(pending), length(part_pending)))))))))
    let next_first = match nullable {
        true => append((first, part_first))
        false => first
    }
    let next_first_capture = match nullable {
        true => either((first_capture, part_first_capture))
        false => first_capture
    }
    let next_last = match part_nullable {
        true => either((previous, part_last))
        false => part_last
    }
    let next_pending = match part_nullable {
        true => append((pending, part_pending))
        false => part_pending
    }
    (s, Summary(both((nullable, part_nullable)), next_first_capture, next_last, next_first, next_pending, required))
}

/// Validates repetition cycles and carries unresolved following boundaries outward.
pub repeat : (State, Summary, Option<T.TokenKind>, Bool, Bool, Bool, ByteSpan) -> (State, Summary)
repeat (s, body, separator, nullable, required, optional, primary) = {
    let Summary(body_nullable, first_capture, last, first, pending, _) = body
    let s = match body_nullable {
        true => report((s, C.ExpectIdentifier))
        false => s
    }
    let follow = match separator {
        Some(token) => Cons(Literal(token), Nil)
        None => first
    }
    let (s, overlap) = match optional {
        true => (s, false)
        false => pending_overlap((s, pending, follow))
    }
    let s = match overlap {
        true => error_at_span((s, "parse.matcher-repetition-ambiguous", primary))
        false => s
    }
    let s = charge((s, I.add((length(first), length(pending)))))
    (s, Summary(nullable, first_capture, last, first, append((pending, Cons(PendingRepeat(first, separator, nullable), Nil))), required))
}

pending_overlap : (State, List<PendingRepeat>, List<First>) -> (State, Bool)
pending_overlap (s, pending, follow) = match failed(s) {
    true => (s, false)
    false => match pending {
        Nil => (s, false)
        Cons(item, rest) => {
            let (s, overlap) = repeat_follow((charge((s, 1)), item, follow))
            match overlap {
                true => (s, true)
                false => pending_overlap((s, rest, follow))
            }
        }
    }
}
repeat_follow : (State, PendingRepeat, List<First>) -> (State, Bool)
repeat_follow (s, pending, follow) = match failed(s) {
    true => (s, false)
    false => repeat_follow_active((s, pending, follow))
}
repeat_follow_active : (State, PendingRepeat, List<First>) -> (State, Bool)
repeat_follow_active (s, pending, follow) = match follow {
    Nil => (s, false)
    Cons(next, rest) => {
        let PendingRepeat(first, separator, nullable) = pending
        let (s, separator_overlap) = match separator {
            Some(token) => overlaps((s, Literal(token), next))
            None => (s, false)
        }
        match separator_overlap {
            true => (s, true)
            false => repeat_first_follow((s, pending, next, rest))
        }
    }
}
repeat_first_follow : (State, PendingRepeat, First, List<First>) -> (State, Bool)
repeat_first_follow (s, pending, next, rest) = {
    let PendingRepeat(first, separator, nullable) = pending
    let unseparated = match separator {
        None => true
        Some(_) => false
    }
    let (s, overlap) = match either((unseparated, nullable)) {
        true => any_overlap((s, first, next))
        false => (s, false)
    }
    match overlap {
        true => (s, true)
        false => repeat_follow((s, pending, rest))
    }
}
any_overlap : (State, List<First>, First) -> (State, Bool)
any_overlap (s, first, next) = match first {
    Nil => (s, false)
    Cons(item, rest) => {
        let (s, overlap) = overlaps((s, item, next))
        match either((overlap, failed(s))) {
            true => (s, overlap)
            false => any_overlap((s, rest, next))
        }
    }
}
overlaps : (State, First, First) -> (State, Bool)
overlaps (s, left, right) = {
    let s = charge((s, 1))
    match left {
        Capture(a) => match right {
            Capture(b) => (s, captures_overlap((a, b)))
            Literal(token) => (s, capture_starts((a, token)))
        }
        Literal(a) => match right {
            Capture(kind) => (s, capture_starts((kind, a)))
            Literal(b) => literal_overlap((s, a, b))
        }
    }
}
literal_overlap : (State, T.TokenKind, T.TokenKind) -> (State, Bool)
literal_overlap (s, a, b) = {
    let (tag_a, value_a) = T.kind_tag_and_payload(a)
    let (tag_b, value_b) = T.kind_tag_and_payload(b)
    let s = charge((s, I.add((payload_size(value_a), payload_size(value_b)))))
    let decoded = decoded_literal(a)
    (s, both((not(decoded), both((S.equal((tag_a, tag_b)), payload_equal((value_a, value_b)))))))
}
payload_size : Option<String> -> Int
payload_size value = match value {
    None => 0
    Some(text) => B.length(S.to_utf8(text))
}
payload_equal : (Option<String>, Option<String>) -> Bool
payload_equal (None, None) = true
payload_equal (Some(a), Some(b)) = S.equal((a, b))
payload_equal _ = false
decoded_literal : T.TokenKind -> Bool
decoded_literal token = match token {
    T.Integer(_) => true
    T.FloatLiteral(_) => true
    T.StringLiteral(_) => true
    _ => false
}
captures_overlap : (CaptureKind, CaptureKind) -> Bool
captures_overlap (a, b) = not(either((both((braced(a), ordinary_capture(b))), both((braced(b), ordinary_capture(a))))))
braced : CaptureKind -> Bool
braced kind = match kind {
    BlockCapture => true
    DeclarationCapture => true
    _ => false
}
ordinary_capture : CaptureKind -> Bool
ordinary_capture kind = match kind {
    IdentCapture => true
    TypeCapture => true
    PatternCapture => true
    _ => false
}
capture_starts : (CaptureKind, T.TokenKind) -> Bool
capture_starts (kind, token) = match kind {
    IdentCapture => identifier_token(token)
    BlockCapture => brace_token(token)
    DeclarationCapture => brace_token(token)
    TypeCapture => type_token(token)
    PatternCapture => pattern_token(token)
    ExprCapture => expression_token(token)
}
identifier_token : T.TokenKind -> Bool
identifier_token token = match token {
    T.Identifier(_) => true
    T.UpperIdentifier(_) => true
    _ => false
}
brace_token : T.TokenKind -> Bool
brace_token token = match token {
    T.LeftBrace => true
    _ => false
}
type_token : T.TokenKind -> Bool
type_token token = match token {
    T.UpperIdentifier(_) => true
    T.IntType => true
    T.BytesType => true
    T.StringType => true
    T.BoolType => true
    T.UnitType => true
    T.LeftParen => true
    _ => false
}
pattern_token : T.TokenKind -> Bool
pattern_token token = match token {
    T.Identifier(_) => true
    T.UpperIdentifier(_) => true
    T.Wildcard => true
    T.True => true
    T.False => true
    T.LeftParen => true
    _ => false
}
expression_token : T.TokenKind -> Bool
expression_token token = match token {
    T.Identifier(_) => true
    T.UpperIdentifier(_) => true
    T.Integer(_) => true
    T.FloatLiteral(_) => true
    T.StringLiteral(_) => true
    T.True => true
    T.False => true
    T.LeftParen => true
    T.LeftBrace => true
    T.Fn => true
    T.Match => true
    T.SyntaxKeyword => true
    _ => false
}
