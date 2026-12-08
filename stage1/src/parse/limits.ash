//! Validate quotation depth after its surrounding operator tree is complete.
import @builtin.integer as I
import @builtin.string as S
import @std.core.option (Option, None, Some)
import @std.core.ord (Ordering, Gt, compare_int)
import @std.data.list (List, Nil, Cons)
import @stage1.parse.cst as C

/// Primary expressions hide their internal precedence depth during Pratt parsing.
/// Quotes therefore need one composed check before exposing the retained tree.
pub check_quotes : C.Parsed -> C.Parsed
check_quotes parsed = {
    let C.Parsed(tokens, lexical, diags, failure, root) = parsed
    match (lexical, diags, failure, root) {
        (Nil, Nil, None, Some(node)) => {
            let (quote, excessive) = walk((Cons(Visit(node, 0), Nil), false, false))
            match (quote, excessive) {
                (true, true) => C.Parsed(tokens, lexical, diags, Some(C.StructuralDepth(128)), None)
                _ => parsed
            }
        }
        _ => parsed
    }
}

type Visit = Visit(C.ConcreteNode, Int)
walk : (List<Visit>, Bool, Bool) -> (Bool, Bool)
walk (Nil, quote, excessive) = (quote, excessive)
walk (Cons(Visit(C.ConcreteNode(kind, children), depth), rest), quote, excessive) = {
    let next = I.add((depth, weight((kind, children))))
    let quote = match kind {
        C.SyntaxQuote => true
        C.SyntaxEscape => true
        _ => quote
    }
    let excessive = match compare_int((next, 128)) {
        Gt => true
        _ => excessive
    }
    walk((push_nodes((children, next, rest)), quote, excessive))
}
push_nodes : (List<C.ConcreteElement>, Int, List<Visit>) -> List<Visit>
push_nodes (Nil, _, rest) = rest
push_nodes (Cons(child, children), depth, rest) = match child {
    C.Node(node) => push_nodes((children, depth, Cons(Visit(node, depth), rest)))
    _ => push_nodes((children, depth, rest))
}
weight : (C.NodeKind, List<C.ConcreteElement>) -> Int
weight (kind, children) = match kind {
    C.Block => 1
    C.ScopeExpression => 1
    C.QualifiedType => 1
    C.FunctionExpression => 1
    C.UnresolvedInfixExpression => 1
    C.EqualityExpression => 1
    C.AdditiveExpression => 1
    C.MultiplicativeExpression => 1
    C.ApplicationExpression => 1
    C.SyntaxQuote => 1
    C.SyntaxMatcherGroup => 1
    C.SyntaxMatcherRepeat => 1
    C.TemplateGeneratorClause => 1
    C.ParenthesizedExpression => 1
    C.ParenthesizedType => 1
    C.ParenthesizedKind => 1
    C.MatchExpression => 32
    C.SyntaxEscape => escape_weight(children)
    C.Pattern => pattern_weight(children)
    C.Type => child_weight((children, C.Type))
    C.Kind => child_weight((children, C.Kind))
    C.AtomicType => child_weight((children, C.EffectRow))
    C.EffectInstance => child_weight((children, C.EffectRow))
    C.InterfaceApplication => child_weight((children, C.EffectRow))
    _ => 0
}
child_weight : (List<C.ConcreteElement>, C.NodeKind) -> Int
child_weight (children, expected) = match children {
    Nil => 0
    Cons(child, rest) => match child {
        C.Node(C.ConcreteNode(kind, _)) => match equal_kind((kind, expected)) {
            true => 1
            false => child_weight((rest, expected))
        }
        _ => child_weight((rest, expected))
    }
}
equal_kind : (C.NodeKind, C.NodeKind) -> Bool
equal_kind (kind, expected) = S.equal((C.node_kind_name(kind), C.node_kind_name(expected)))
pattern_weight : List<C.ConcreteElement> -> Int
pattern_weight children = match children {
    Nil => 0
    Cons(child, rest) => match child {
        C.Node(C.ConcreteNode(kind, _)) => match structural_pattern(kind) {
            true => 8
            false => pattern_weight(rest)
        }
        _ => pattern_weight(rest)
    }
}
structural_pattern : C.NodeKind -> Bool
structural_pattern kind = match kind {
    C.Pattern => true
    C.ConstructorPattern => true
    C.TuplePattern => true
    _ => false
}
escape_weight : List<C.ConcreteElement> -> Int
escape_weight children = match children {
    Cons(C.TokenIndex(_), Cons(C.Node(C.ConcreteNode(C.Block, _)), Nil)) => 0
    _ => 1
}
