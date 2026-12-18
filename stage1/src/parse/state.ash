//! Pure parser cursor, bounded event retention, and concrete tree construction.
import @builtin.bytes as B
import @builtin.integer as I
import @builtin.string as S
import @std.core.ord (Ordering, Lt, Gt, compare_int, sub_int)
import @std.core.option (Option, None, Some)
import @std.data.list (List, Nil, Cons, reverse, length)
import @stage1.source (ByteSpan)
import @stage1.lex.token as T
import @stage1.parse.cst as C
import @stage1.expand.syntax_env as SE

type PendingDiagnostic = PendingDiagnostic(C.ParseDiagnostic, Bool)

type MatcherInfo = MatcherInfo(List<String>, Bool, Bool, Bool)

pub type CaptureStop = CaptureStop(Int, List<T.TokenKind>)

type ParseMode = ParseMode(Int, Int)
    | ImportedParseMode(Int, Int, SE.MatcherEnv, List<CaptureStop>, State -> State)

pub type State = State(List<T.Token>, Int, ByteSpan, List<C.Event>, Int, List<PendingDiagnostic>, Int, Option<C.ResourceFailure>, ParseMode, Bool, MatcherInfo, Int)

pub initial : List<T.Token> -> State
initial tokens = State(tokens, 0, ByteSpan(0, 0), Nil, 0, Nil, 0, None, ParseMode(0, 0), false, MatcherInfo(Nil, false, false, false), 0)

pub initial_with_matchers : (List<T.Token>, SE.MatcherEnv, State -> State) -> State
initial_with_matchers (tokens, env, parse_expression) = initial_mode((tokens, ImportedParseMode(0, 0, env, Nil, parse_expression)))

initial_mode : (List<T.Token>, ParseMode) -> State
initial_mode (tokens, parser_mode) = State(tokens, 0, ByteSpan(0, 0), Nil, 0, Nil, 0, None, parser_mode, false, MatcherInfo(Nil, false, false, false), 0)

pub position : State -> Int
position (State(_, p, _, _, _, _, _, _, _, _, _, work)) = p
pub mark : State -> Int
mark (State(_, _, _, _, n, _, _, _, _, _, _, work)) = n
pub depth : State -> Int
depth (State(_, _, _, _, _, _, d, _, _, _, _, work)) = d
pub mode : State -> Int
mode (State(_, _, _, _, _, _, _, _, parser_mode, _, _, _)) = match parser_mode {
    ParseMode(m, _) => m
    ImportedParseMode(m, _, _, _, _) => m
}
pub set_mode : (State, Int) -> State
set_mode (State(ts, p, last, es, n, ds, d, f, parser_mode, group, matcher, work), m) = {
    let next = match parser_mode {
        ParseMode(_, sd) => ParseMode(m, sd)
        ImportedParseMode(_, sd, imported, stops, parse_expression) => ImportedParseMode(m, sd, imported, stops, parse_expression)
    }
    State(ts, p, last, es, n, ds, d, f, next, group, matcher, work)
}
pub stop_depth : State -> Int
stop_depth (State(_, _, _, _, _, _, _, _, parser_mode, _, _, _)) = match parser_mode {
    ParseMode(_, sd) => sd
    ImportedParseMode(_, sd, _, _, _) => sd
}
pub set_stop_depth : (State, Int) -> State
set_stop_depth (State(ts, p, last, es, n, ds, d, f, parser_mode, group, matcher, work), sd) = {
    let next = match parser_mode {
        ParseMode(m, _) => ParseMode(m, sd)
        ImportedParseMode(m, _, imported, stops, parse_expression) => ImportedParseMode(m, sd, imported, stops, parse_expression)
    }
    State(ts, p, last, es, n, ds, d, f, next, group, matcher, work)
}
pub selected_matchers : State -> Option<SE.MatcherEnv>
selected_matchers (State(_, _, _, _, _, _, _, _, parser_mode, _, _, _)) = match parser_mode {
    ParseMode(_, _) => None
    ImportedParseMode(_, _, env, _, _) => Some(env)
}

pub selected_expression : State -> Option<State -> State>
selected_expression (State(_, _, _, _, _, _, _, _, parser_mode, _, _, _)) = match parser_mode {
    ParseMode(_, _) => None
    ImportedParseMode(_, _, _, _, parse_expression) => Some(parse_expression)
}

pub capture_stops : State -> List<CaptureStop>
capture_stops (State(_, _, _, _, _, _, _, _, parser_mode, _, _, _)) = match parser_mode {
    ParseMode(_, _) => Nil
    ImportedParseMode(_, _, _, stops, _) => stops
}

pub set_capture_stops : (State, List<CaptureStop>) -> State
set_capture_stops (s, stops) = {
    let State(ts, p, last, es, n, ds, d, f, parser_mode, group, matcher, work) = s
    match parser_mode {
        ParseMode(_, _) => s
        ImportedParseMode(m, sd, env, _, parse_expression) => State(ts, p, last, es, n, ds, d, f, ImportedParseMode(m, sd, env, stops, parse_expression), group, matcher, work)
    }
}

pub failed : State -> Bool
failed (State(_, _, _, _, _, _, _, f, _, group, matcher, work)) = match f {
    Some(_) => true
    None => false
}

kind_of_token : T.Token -> T.TokenKind
kind_of_token token = match token {
    T.Token(kind, _, _) => kind
}

pub current_kind : State -> T.TokenKind
current_kind (State(tokens, _, _, _, _, _, _, _, _, _, _, _)) = head_kind(tokens)

head_kind : List<T.Token> -> T.TokenKind
head_kind tokens = match tokens {
    Nil => T.EndOfFile
    Cons(token, _) => kind_of_token(token)
}

nth_kind : (List<T.Token>, Int) -> T.TokenKind
nth_kind (ts, n) = match ts {
    Nil => T.EndOfFile
    Cons(token, rest) => match I.equal((n, 0)) {
        true => kind_of_token(token)
        false => nth_kind((rest, sub_int((n, 1))))
    }
}
pub nth : (State, Int) -> T.TokenKind
nth (State(ts, _, _, _, _, _, _, _, _, _, _, _), n) = nth_kind((ts, n))

pub current_context : State -> T.TokenContext
current_context (State(ts, _, _, _, _, _, _, _, _, _, _, _)) = match ts {
    Nil => T.PlainContext
    Cons(token, _) => T.token_context(token)
}

pub span : State -> ByteSpan
span (State(ts, _, last, _, _, _, _, _, _, _, _, _)) = match ts {
    Nil => last
    Cons(token, _) => match token {
        T.Token(_, sp, _) => sp
    }
}
pub at : (State, String) -> Bool
at (State(tokens, _, _, _, _, _, _, _, _, _, _, _), tag) = S.equal((T.kind_tag(head_kind(tokens)), tag))
pub nth_at : (State, Int, String) -> Bool
nth_at (State(tokens, _, _, _, _, _, _, _, _, _, _, _), n, tag) = S.equal((T.kind_tag(nth_kind((tokens, n))), tag))
pub word : (State, String) -> Bool
word (State(tokens, _, _, _, _, _, _, _, _, _, _, _), text) = match head_kind(tokens) {
    T.Identifier(found) => S.equal((found, text))
    _ => false
}
pub nth_word : (State, Int, String) -> Bool
nth_word (State(tokens, _, _, _, _, _, _, _, _, _, _, _), n, text) = match nth_kind((tokens, n)) {
    T.Identifier(found) => S.equal((found, text))
    _ => false
}
pub name : State -> String
name (State(tokens, _, _, _, _, _, _, _, _, _, _, _)) = match head_kind(tokens) {
    T.Identifier(text) => text
    T.UpperIdentifier(text) => text
    _ => ""
}
pub either : (Bool, Bool) -> Bool
either (true, _) = true
either (false, b) = b
pub both : (Bool, Bool) -> Bool
both (true, b) = b
both (false, _) = false
pub not : Bool -> Bool
not true = false
not false = true

pub emit : (State, C.Event) -> State
emit (State(ts, p, last, es, n, ds, d, f, m, group, matcher, work), e) = match I.equal((work, 1500000)) {
    true => State(ts, p, last, es, n, ds, d, Some(C.SyntaxWork(1500000)), m, group, matcher, work)
    false => State(ts, p, last, Cons(e, es), I.add((n, 1)), ds, d, f, m, group, matcher, I.add((work, 1)))
}
pub start : (State, C.NodeKind) -> State
start (s, k) = emit((s, C.Start(k)))
pub finish : State -> State
finish s = emit((s, C.Finish))
pub bump : State -> State
bump s = {
    let State(ts, p, last, es, n, ds, d, f, m, group, matcher, work) = s
    match ts {
        Nil => s
        Cons(t, rest) => {
            let sp = match t {
                T.Token(_, sp, _) => sp
            }
            emit((State(rest, I.add((p, 1)), sp, es, n, ds, d, f, m, group, matcher, work), C.Retain(p)))
        }
    }
}
pub optional : (State, String) -> State
optional (s, tag) = match at((s, tag)) {
    true => bump(s)
    false => s
}
pub diagnostic : (State, String, ByteSpan) -> State
diagnostic (s, reason, primary) = diagnostic_expected((s, reason, primary, None))
diagnostic_expected : (State, String, ByteSpan, Option<C.ExpectedForm>) -> State
diagnostic_expected (s, reason, primary, expected) = match failed(s) {
    true => s
    false => retain_diagnostic((s, reason, primary, expected))
}
retain_diagnostic : (State, String, ByteSpan, Option<C.ExpectedForm>) -> State
retain_diagnostic (State(ts, p, last, es, n, ds, d, f, m, group, matcher, work), reason, primary, expected) = {
    let found = match ts {
        Nil => None
        Cons(token, _) => {
            let (kind, _) = T.token_parts(token)
            Some(kind)
        }
    }
    let diag = C.ParseDiagnostic(reason, primary, expected, found, Nil, Nil)
    State(ts, p, last, es, n, Cons(PendingDiagnostic(diag, false), ds), d, f, m, group, matcher, work)
}

pub error : (State, String) -> State
error (s, reason) = match failed(s) {
    true => s
    false => diagnostic((emit((s, C.Failed(reason))), reason, span(s)))
}
pub report_at : (State, String, C.ExpectedForm, ByteSpan) -> State
report_at (s, reason, expected, primary) = match failed(s) {
    true => s
    false => {
        let current = span(s)
        let s = emit((emit((s, C.Failed(reason))), C.Absent(expected, current)))
        diagnostic_expected((s, reason, primary, Some(expected)))
    }
}
pub report : (State, C.ExpectedForm) -> State
report (s, expected) = report_at((s, "parse.expected-form", expected, span(s)))
pub expect : (State, String, C.ExpectedForm) -> State
expect (s, tag, expected) = match failed(s) {
    true => s
    false => match at((s, tag)) {
        true => bump(s)
        false => report((s, expected))
    }
}
pub lower : State -> State
lower s = expect((s, "Identifier", C.ExpectIdentifier))
pub upper : State -> State
upper s = expect((s, "UpperIdentifier", C.ExpectIdentifier))
pub expect_word : (State, String) -> State
expect_word (s, text) = match word((s, text)) {
    true => bump(s)
    false => report((s, C.ExpectIdentifier))
}
pub line_boundary : State -> Bool
line_boundary s = match current_kind(s) {
    T.LineEnd => true
    T.RightBrace => true
    T.EndOfFile => true
    T.ProtectedEnd => true
    _ => false
}
pub consume_line : State -> State
consume_line s = consume_balanced_line((s, 0))
consume_balanced_line : (State, Int) -> State
consume_balanced_line (s, nesting) = match current_kind(s) {
    T.LeftBrace => consume_balanced_line((bump(s), I.add((nesting, 1))))
    T.RightBrace => match I.equal((nesting, 0)) {
        true => s
        false => consume_balanced_line((bump(s), sub_int((nesting, 1))))
    }
    T.LineEnd => match I.equal((nesting, 0)) {
        true => s
        false => consume_balanced_line((bump(s), nesting))
    }
    T.EndOfFile => s
    _ => consume_balanced_line((bump(s), nesting))
}

pub consume_all : State -> State
consume_all s = {
    let State(ts, _, _, _, _, _, _, _, _, _, _, work) = s
    match ts {
        Nil => s
        Cons(_, _) => consume_all(bump(s))
    }
}
pub rest_error : State -> State
rest_error s = {
    let State(tokens, _, _, _, _, _, _, _, _, _, _, work) = s
    match tokens {
        Nil => s
        Cons(_, _) => finish(consume_all(start((s, C.Error))))
    }
}
pub enter : (State, Int) -> State
enter (State(ts, p, last, es, n, ds, d, f, m, group, matcher, work), weight) = {
    let next = I.add((d, weight))
    match compare_int((next, 128)) {
        Gt => rest_error(State(ts, p, last, es, n, ds, d, Some(C.StructuralDepth(128)), m, group, matcher, work))
        _ => State(ts, p, last, es, n, ds, next, f, m, group, matcher, work)
    }
}
pub leave : (State, Int) -> State
leave (State(ts, p, last, es, n, ds, d, f, m, group, matcher, work), weight) = State(ts, p, last, es, n, ds, sub_int((d, weight)), f, m, group, matcher, work)

insert_event : (List<C.Event>, Int, C.Event) -> List<C.Event>
insert_event (es, n, e) = match I.equal((n, 0)) {
    true => Cons(e, es)
    false => match es {
        Nil => Cons(e, Nil)
        Cons(first, rest) => Cons(first, insert_event((rest, sub_int((n, 1)), e)))
    }
}
pub wrap : (State, Int, C.NodeKind) -> State
wrap (State(ts, p, last, es, n, ds, d, f, m, group, matcher, work), before, kind) = match I.equal((work, 1500000)) {
    true => State(ts, p, last, es, n, ds, d, Some(C.SyntaxWork(1500000)), m, group, matcher, work)
    false => State(ts, p, last, insert_event((es, sub_int((n, before)), C.Start(kind))), I.add((n, 1)), ds, d, f, m, group, matcher, I.add((work, 1)))
}

pub type Frame = Frame(C.NodeKind, List<C.ConcreteElement>)
add_child : (List<Frame>, C.ConcreteElement) -> List<Frame>
add_child (frames, child) = match frames {
    Nil => Nil
    Cons(Frame(k, children), rest) => Cons(Frame(k, Cons(child, children)), rest)
}
build : (List<C.Event>, List<Frame>) -> Option<C.ConcreteNode>
build (events, stack) = match events {
    Nil => None
    Cons(event, rest) => build_event((event, rest, stack))
}
build_event : (C.Event, List<C.Event>, List<Frame>) -> Option<C.ConcreteNode>
build_event (event, rest, stack) = match event {
    C.Start(k) => build((rest, Cons(Frame(k, Nil), stack)))
    C.Retain(n) => build((rest, add_child((stack, C.TokenIndex(n)))))
    C.Absent(e, sp) => build((rest, add_child((stack, C.Missing(e, sp)))))
    C.Failed(reason) => build((rest, add_child((stack, C.ErrorElement(reason)))))
    C.Finish => close_frame((rest, stack))
}
close_frame : (List<C.Event>, List<Frame>) -> Option<C.ConcreteNode>
close_frame (events, stack) = match stack {
    Nil => None
    Cons(Frame(k, children), rest) => {
        let node = C.ConcreteNode(k, reverse(children))
        match rest {
            Nil => Some(node)
            Cons(_, _) => build((events, add_child((rest, C.Node(node)))))
        }
    }
}
pub result : (State, List<T.Token>, List<T.LexDiagnostic>) -> C.Parsed
result (State(_, _, _, es, _, ds, _, failure, _, _, _, work), tokens, lex_diags) = C.Parsed(tokens, lex_diags, strip_diagnostics((reverse(ds), Nil)), failure, build_result((failure, es)))
build_result : (Option<C.ResourceFailure>, List<C.Event>) -> Option<C.ConcreteNode>
build_result (failure, events) = match failure {
    Some(C.SyntaxWork(_)) => None
    _ => build((reverse(events), Nil))
}

pub recovered_group : State -> Bool
recovered_group (State(_, _, _, _, _, _, _, _, _, recovered, _, work)) = recovered
pub set_recovered_group : State -> State
set_recovered_group (State(ts, p, last, es, n, ds, d, f, m, _, matcher, work)) = State(ts, p, last, es, n, ds, d, f, m, true, matcher, work)

pub fail_depth : State -> State
fail_depth (State(ts, p, last, es, n, ds, d, f, m, group, matcher, work)) = rest_error(State(ts, p, last, es, n, ds, d, Some(C.StructuralDepth(128)), m, group, matcher, work))

strip_diagnostics : (List<PendingDiagnostic>, List<C.ParseDiagnostic>) -> List<C.ParseDiagnostic>
strip_diagnostics (diags, acc) = match diags {
    Nil => reverse(acc)
    Cons(PendingDiagnostic(diag, _), rest) => strip_diagnostics((rest, Cons(diag, acc)))
}
pub diagnostic_count : State -> Int
diagnostic_count (State(_, _, _, _, _, ds, _, _, _, _, _, work)) = length(ds)
pub pending : State -> State
pending (State(ts, p, last, es, n, ds, d, f, m, group, matcher, work)) = {
    let ds = match ds {
        Nil => Nil
        Cons(PendingDiagnostic(diag, _), rest) => Cons(PendingDiagnostic(diag, true), rest)
    }
    State(ts, p, last, es, n, ds, d, f, m, group, matcher, work)
}
pub related_current : State -> State
related_current s = {
    let sp = span(s)
    let State(ts, p, last, es, n, ds, d, f, m, group, matcher, work) = s
    let ds = match ds {
        Nil => Nil
        Cons(PendingDiagnostic(diag, waiting), rest) => Cons(PendingDiagnostic(add_related((diag, sp)), waiting), rest)
    }
    State(ts, p, last, es, n, ds, d, f, m, group, matcher, work)
}
add_related : (C.ParseDiagnostic, ByteSpan) -> C.ParseDiagnostic
add_related (C.ParseDiagnostic(reason, primary, expected, found, related, context), sp) = C.ParseDiagnostic(reason, primary, expected, found, Cons(sp, related), context)
pub resolve_pending : (State, Int, String) -> State
resolve_pending (s, since, boundary) = {
    let sp = span(s)
    let State(ts, p, last, es, n, ds, d, f, m, group, matcher, work) = s
    let count = sub_int((length(ds), since))
    State(ts, p, last, es, n, resolve_diags((ds, count, boundary, sp)), d, f, m, group, matcher, work)
}
resolve_diags : (List<PendingDiagnostic>, Int, String, ByteSpan) -> List<PendingDiagnostic>
resolve_diags (diags, count, boundary, sp) = match I.equal((count, 0)) {
    true => diags
    false => match diags {
        Nil => Nil
        Cons(PendingDiagnostic(diag, waiting), rest) => {
            let diag = match waiting {
                true => synchronized((diag, boundary, sp))
                false => diag
            }
            Cons(PendingDiagnostic(diag, false), resolve_diags((rest, sub_int((count, 1)), boundary, sp)))
        }
    }
}
synchronized : (C.ParseDiagnostic, String, ByteSpan) -> C.ParseDiagnostic
synchronized (C.ParseDiagnostic(reason, primary, expected, found, related, context), boundary, sp) = C.ParseDiagnostic(reason, primary, expected, found, Cons(sp, related), Cons(C.Synchronization(boundary, sp), context))

pub reset_matcher : State -> State
reset_matcher (State(ts, p, last, es, n, ds, d, f, m, group, _, work)) = State(ts, p, last, es, n, ds, d, f, m, group, MatcherInfo(Nil, false, false, false), work)

pub remember_capture : (State, String) -> State
remember_capture (State(ts, p, last, es, n, ds, d, f, m, group, MatcherInfo(names, previous, final_expr, required), work), name) = State(ts, p, last, es, n, ds, d, f, m, group, MatcherInfo(Cons(name, names), previous, final_expr, required), work)
pub matcher_summary : State -> (Bool, Bool, Bool)
matcher_summary (State(_, _, _, _, _, _, _, _, _, _, MatcherInfo(_, previous, final_expr, required), work)) = (previous, final_expr, required)
pub set_summary : (State, Bool, Bool, Bool) -> State
set_summary (State(ts, p, last, es, n, ds, d, f, m, group, MatcherInfo(names, _, _, _), work), previous, final_expr, required) = State(ts, p, last, es, n, ds, d, f, m, group, MatcherInfo(names, previous, final_expr, required), work)

pub remaining_tokens : State -> List<T.Token>
remaining_tokens (State(tokens, _, _, _, _, _, _, _, _, _, _, work)) = tokens

pub clear_recovered_group : State -> State
clear_recovered_group (State(ts, p, last, es, n, ds, d, f, m, _, matcher, work)) = State(ts, p, last, es, n, ds, d, f, m, false, matcher, work)

/// Charges temporary grammar work independently of event positions.
pub charge : (State, Int) -> State
charge (State(ts, p, last, es, n, ds, d, f, m, group, matcher, work), amount) = {
    let next = I.add((work, amount))
    match compare_int((next, 1500000)) {
        Gt => State(ts, p, last, es, n, ds, d, Some(C.SyntaxWork(1500000)), m, group, matcher, 1500000)
        _ => State(ts, p, last, es, n, ds, d, f, m, group, matcher, next)
    }
}
pub error_at_span : (State, String, ByteSpan) -> State
error_at_span (s, reason, sp) = match failed(s) {
    true => s
    false => diagnostic((emit((s, C.Failed(reason))), reason, sp))
}
pub has_captures : State -> Bool
has_captures (State(_, _, _, _, _, _, _, _, _, _, MatcherInfo(names, _, _, _), _)) = match names {
    Nil => false
    Cons(_, _) => true
}

pub register_capture : (State, String) -> State
register_capture (s, name) = {
    let State(_, _, _, _, _, _, _, _, _, _, MatcherInfo(names, _, _, _), _) = s
    register_name((s, names, name))
}
register_name : (State, List<String>, String) -> State
register_name (s, names, name) = match names {
    Nil => remember_capture((charge((s, I.add((1, B.length(S.to_utf8(name)))))), name))
    Cons(existing, rest) => {
        let a = B.length(S.to_utf8(existing))
        let b = B.length(S.to_utf8(name))
        let bytes = match compare_int((a, b)) {
            Lt => a
            _ => b
        }
        let s = charge((s, I.add((bytes, 1))))
        match failed(s) {
            true => s
            false => match S.equal((existing, name)) {
                true => report((s, C.ExpectIdentifier))
                false => register_name((s, rest, name))
            }
        }
    }
}
