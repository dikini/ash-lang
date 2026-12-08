//! Surface `with ... using ...` syntax macro expanding to checked `handle` expressions.

import @builtin.compiler.syntax as Syntax
import @builtin.string as Text
import effect_syntax as Form

/// Surface `with ... using ...` syntax macro expanding to a checked `handle` expression.
pub syntax operand_first (with) $( $keys:type )? $( matching ( $( $owner:type . $member:ident $( . $method:ident )? $( : $payload:type )? ),+ ) )? using $runner:expr $body:block => using expand_with

expand_with : Syntax.Input -> Syntax.MacroResult ! {Syntax.Ops}
expand_with input = {
    let origin = Syntax.invocation_origin input
    match (Syntax.capture(input, 0), Syntax.capture(input, 1), Syntax.capture(input, 2), Syntax.capture(input, 3), Syntax.capture(input, 4), Syntax.capture(input, 5), Syntax.capture(input, 6)) {
        (Syntax.Captured(Syntax.RepeatedCapture(keys)), Syntax.Captured(Syntax.RepeatedCapture(owners)), Syntax.Captured(Syntax.RepeatedCapture(members)), Syntax.Captured(Syntax.RepeatedCapture(methods)), Syntax.Captured(Syntax.RepeatedCapture(payloads)), Syntax.Captured(Syntax.ExpressionCapture(runner)), Syntax.Captured(Syntax.ExpressionCapture(body))) => {
            let (mode, runner_form) = runner_parts (origin, runner)
            let predicates = matching(owners, members, methods, payloads, origin)
            Form.expand(input, Form.handle(Form.key_list(keys, origin), predicates, mode, runner_form, Form.Kept(Syntax.ExpressionNode(body, origin))))
        }
        _ => Syntax.Rejected(Syntax.MacroDiagnostic("malformed with expression", origin, Syntax.NoOrigins))
    }
}

matching : (Syntax.Captures, Syntax.Captures, Syntax.Captures, Syntax.Captures, Syntax.Origin) -> Form.Fragment ! {Syntax.Ops}
matching (Syntax.MoreCaptures(Syntax.RepeatedCapture(owners), Syntax.NoCaptures), Syntax.MoreCaptures(Syntax.RepeatedCapture(members), Syntax.NoCaptures), Syntax.MoreCaptures(Syntax.RepeatedCapture(methods), Syntax.NoCaptures), Syntax.MoreCaptures(Syntax.RepeatedCapture(payloads), Syntax.NoCaptures), origin) = Form.Join(Form.Name "matching", Form.parentheses (predicates(owners, members, methods, payloads, origin)))
matching (_, _, _, _, _) = Form.Empty

predicates : (Syntax.Captures, Syntax.Captures, Syntax.Captures, Syntax.Captures, Syntax.Origin) -> Form.Fragment ! {Syntax.Ops}
predicates (Syntax.MoreCaptures(Syntax.TypeCapture(owner), owners), Syntax.MoreCaptures(Syntax.IdentifierCapture(member, location), members), Syntax.MoreCaptures(Syntax.RepeatedCapture(method), methods), Syntax.MoreCaptures(Syntax.RepeatedCapture(payload), payloads), origin) = {
    let Syntax.Syntax(owner_nodes) = Syntax.type_syntax owner
    let dot = Form.Punctuation(Syntax.Dot, ".")
    let reference = Form.Join(Form.Written owner_nodes, Form.Join(dot, Form.Kept(Syntax.IdentifierNode(member, location))))
    let operation = match method {
        Syntax.MoreCaptures(Syntax.IdentifierCapture(name, at), Syntax.NoCaptures) => Form.Join(reference, Form.Join(dot, Form.Kept(Syntax.IdentifierNode(name, at))))
        _ => reference
    }
    let first = Form.Join(operation, Form.annotation(payload, origin))
    match owners {
        Syntax.NoCaptures => first
        _ => Form.Join(first, Form.Join(Form.Punctuation(Syntax.Comma, ","), predicates(owners, members, methods, payloads, origin)))
    }
}
predicates (_, _, _, _, _) = Form.Empty

runner_parts : (Syntax.Origin, Syntax.ExpressionFragment) -> (Form.Fragment, Form.Fragment) ! {Syntax.Ops}
runner_parts (origin, runner) = match Syntax.expression_syntax runner {
    Syntax.Syntax(Syntax.MoreNodes(Syntax.IdentifierNode(word, location), rest)) => match Text.equal(Syntax.identifier_spelling word, "continuation") {
        true => (Form.Kept(Syntax.IdentifierNode(word, location)), Form.Written rest)
        false => (Form.Empty, Form.Kept(Syntax.ExpressionNode(runner, origin)))
    }
    _ => (Form.Empty, Form.Kept(Syntax.ExpressionNode(runner, origin)))
}
