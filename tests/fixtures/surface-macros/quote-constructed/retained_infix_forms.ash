import @builtin.compiler.syntax as Syntax
import chooser (syntax choose_right)

pub syntax declaration: (make_quote) $name:ident yields $value:expr => using build
pub syntax declaration: (make_issued_quote) $name:ident => using build_issued

build : Syntax.Input -> Syntax.MacroResult ! {Syntax.Ops}
build input = match (Syntax.capture(input, 0), Syntax.capture(input, 1)) {
    (Syntax.Captured(Syntax.IdentifierCapture(name, name_origin)), Syntax.Captured(Syntax.ExpressionCapture(value))) => match Syntax.expression_syntax(value) {
        Syntax.Syntax(Syntax.MoreNodes(Syntax.IdentifierNode(discarded, discarded_origin), rest)) => names(input, name, name_origin, rest)
        _ => reject(Syntax.invocation_origin(input))
    }
    _ => reject(Syntax.invocation_origin(input))
}

build_issued : Syntax.Input -> Syntax.MacroResult ! {Syntax.Ops}
build_issued input = {
    let origin = Syntax.invocation_origin(input)
    match (Syntax.capture(input, 0), Syntax.make_token(Syntax.IntegerLiteral, "21"), Syntax.make_token(Syntax.TripleBang, "!!!"), Syntax.make_token(Syntax.IntegerLiteral, "42")) {
        (Syntax.Captured(Syntax.IdentifierCapture(name, name_origin)), Syntax.MadeToken(left), Syntax.MadeToken(op), Syntax.MadeToken(right)) => {
            let rest = Syntax.MoreNodes(Syntax.TokenNode(right, origin), Syntax.NoNodes)
            let rest = Syntax.MoreNodes(Syntax.TokenNode(op, origin), rest)
            let rest = Syntax.MoreNodes(Syntax.TokenNode(left, origin), rest)
            names(input, name, name_origin, rest)
        }
        _ => reject(origin)
    }
}

names : (Syntax.Input, Syntax.Identifier, Syntax.Origin, Syntax.Nodes) -> Syntax.MacroResult ! {Syntax.Ops}
names (input, name, name_origin, rest) = {
    let origin = Syntax.invocation_origin(input)
    match (Syntax.definition_identifier(input, "Syntax", origin), Syntax.definition_identifier(input, "ExpressionFragment", origin), Syntax.definition_identifier(input, "Ops", origin), Syntax.fresh_identifier(input, "fragment", origin)) {
        (Syntax.MadeIdentifier(qualifier), Syntax.MadeIdentifier(fragment_type), Syntax.MadeIdentifier(ops), Syntax.MadeIdentifier(binder)) => tokens(name, name_origin, qualifier, fragment_type, ops, binder, origin, rest)
        _ => reject(origin)
    }
}

tokens : (Syntax.Identifier, Syntax.Origin, Syntax.Identifier, Syntax.Identifier, Syntax.Identifier, Syntax.Identifier, Syntax.Origin, Syntax.Nodes) -> Syntax.MacroResult ! {Syntax.Ops}
tokens (name, name_origin, qualifier, fragment_type, ops, binder, origin, rest) = match (Syntax.make_token(Syntax.Pub, "pub"), Syntax.make_token(Syntax.Colon, ":"), Syntax.make_token(Syntax.Dot, "."), Syntax.make_token(Syntax.Arrow, "->"), Syntax.make_token(Syntax.Bang, "!"), Syntax.make_token(Syntax.LineEnd, "\n"), Syntax.make_token(Syntax.Equal, "="), Syntax.make_token(Syntax.SyntaxKeyword, "syntax")) {
    (Syntax.MadeToken(public), Syntax.MadeToken(colon), Syntax.MadeToken(dot), Syntax.MadeToken(arrow), Syntax.MadeToken(bang), Syntax.MadeToken(line), Syntax.MadeToken(equal), Syntax.MadeToken(keyword)) => {
        let body = Syntax.MoreNodes(Syntax.GroupNode(Syntax.Braces, Syntax.Syntax(rest), origin), Syntax.NoNodes)
        let body = Syntax.MoreNodes(Syntax.TokenNode(keyword, origin), body)
        let equation = Syntax.MoreNodes(Syntax.TokenNode(equal, origin), body)
        let equation = Syntax.MoreNodes(Syntax.IdentifierNode(binder, origin), equation)
        let equation = Syntax.MoreNodes(Syntax.IdentifierNode(name, name_origin), equation)
        let equation = Syntax.MoreNodes(Syntax.TokenNode(line, origin), equation)
        let effects = Syntax.MoreNodes(Syntax.IdentifierNode(ops, origin), Syntax.NoNodes)
        let effects = Syntax.MoreNodes(Syntax.TokenNode(dot, origin), effects)
        let effects = Syntax.MoreNodes(Syntax.IdentifierNode(qualifier, origin), effects)
        let signature = Syntax.MoreNodes(Syntax.GroupNode(Syntax.Braces, Syntax.Syntax(effects), origin), equation)
        let signature = Syntax.MoreNodes(Syntax.TokenNode(bang, origin), signature)
        let signature = Syntax.MoreNodes(Syntax.IdentifierNode(fragment_type, origin), signature)
        let signature = Syntax.MoreNodes(Syntax.TokenNode(dot, origin), signature)
        let signature = Syntax.MoreNodes(Syntax.IdentifierNode(qualifier, origin), signature)
        let signature = Syntax.MoreNodes(Syntax.TokenNode(arrow, origin), signature)
        let signature = Syntax.MoreNodes(Syntax.IdentifierNode(fragment_type, origin), signature)
        let signature = Syntax.MoreNodes(Syntax.TokenNode(dot, origin), signature)
        let signature = Syntax.MoreNodes(Syntax.IdentifierNode(qualifier, origin), signature)
        let signature = Syntax.MoreNodes(Syntax.TokenNode(colon, origin), signature)
        let signature = Syntax.MoreNodes(Syntax.IdentifierNode(name, name_origin), signature)
        let signature = Syntax.MoreNodes(Syntax.TokenNode(public, origin), signature)
        Syntax.Expanded(Syntax.Syntax(signature))
    }
    _ => reject(origin)
}

reject : Syntax.Origin -> Syntax.MacroResult
reject origin = Syntax.Rejected(Syntax.MacroDiagnostic("could not construct quoted declaration", origin, Syntax.NoOrigins))
