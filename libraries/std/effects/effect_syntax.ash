//! Shared surface-syntax fragment helpers used by `@std.effects.handler` and `@std.effects.exception`.

import @builtin.compiler.syntax as Syntax

/// Composable syntax fragment tree rendered into `Syntax.Nodes` during macro expansion.
pub type Fragment = Empty
    | Kept(Syntax.Node)
    | Written(Syntax.Nodes)
    | Name(String)
    | Punctuation(Syntax.TokenKind, String)
    | Group(Syntax.Delimiter, Fragment)
    | Join(Fragment, Fragment)

type Rendered = Invalid
    | Rendered(Syntax.Nodes)

/// Wraps `fragment` in parentheses `(...)`.
pub parentheses : Fragment -> Fragment
parentheses fragment = Group(Syntax.Parentheses, fragment)

/// Wraps `fragment` in braces `{...}`.
pub braces : Fragment -> Fragment
braces fragment = Group(Syntax.Braces, fragment)

/// Produces a logical line-end token fragment (`\n`).
pub line : Unit -> Fragment
line () = Punctuation(Syntax.LineEnd, "\n")

/// Formats an optional captured effect-key type list as `(keys)` or `Empty`.
pub key_list : (Syntax.Captures, Syntax.Origin) -> Fragment
key_list (Syntax.MoreCaptures(Syntax.TypeCapture(keys), Syntax.NoCaptures), origin) = parentheses (Kept (Syntax.TypeNode(keys, origin)))
key_list (_, _) = Empty

/// Formats an optional captured payload type annotation as `: Type` or `Empty`.
pub annotation : (Syntax.Captures, Syntax.Origin) -> Fragment
annotation (Syntax.MoreCaptures(Syntax.TypeCapture(payload), Syntax.NoCaptures), origin) = Join(Punctuation(Syntax.Colon, ":"), Kept(Syntax.TypeNode(payload, origin)))
annotation (_, _) = Empty

/// Assembles a `handle <keys> <predicates> using <mode>(<runner>) { <body> }` fragment.
pub handle : (Fragment, Fragment, Fragment, Fragment, Fragment) -> Fragment
handle (keys, predicates, mode, runner, body) = {
    let selection = Join(keys, predicates)
    let setup = Join(Punctuation(Syntax.Using, "using"), Join(mode, parentheses runner))
    let contents = braces (Join(line (), Join(body, line ())))
    Join(Name "handle", Join(selection, Join(setup, contents)))
}

/// Renders `fragment` into a `Syntax.MacroResult` (`Expanded` or `Rejected`).
pub expand : (Syntax.Input, Fragment) -> Syntax.MacroResult ! {Syntax.Ops}
expand (input, fragment) = {
    let origin = Syntax.invocation_origin input
    match render (input, origin, fragment, Syntax.NoNodes) {
        Rendered(nodes) => Syntax.Expanded (Syntax.Syntax nodes)
        Invalid => Syntax.Rejected (Syntax.MacroDiagnostic("invalid generated handler syntax", origin, Syntax.NoOrigins))
    }
}

render : (Syntax.Input, Syntax.Origin, Fragment, Syntax.Nodes) -> Rendered ! {Syntax.Ops}
render (_, _, Empty, rest) = Rendered rest
render (_, _, Kept(node), rest) = Rendered (Syntax.MoreNodes(node, rest))
render (_, _, Written(nodes), rest) = Rendered (append (nodes, rest))
render (input, origin, Name(spelling), rest) = match Syntax.definition_identifier(input, spelling, origin) {
    Syntax.MadeIdentifier(name) => Rendered (Syntax.MoreNodes(Syntax.IdentifierNode(name, origin), rest))
    Syntax.InvalidIdentifier => Invalid
}
render (_, origin, Punctuation(kind, spelling), rest) = match Syntax.make_token(kind, spelling) {
    Syntax.MadeToken(token) => Rendered (Syntax.MoreNodes(Syntax.TokenNode(token, origin), rest))
    Syntax.InvalidToken => Invalid
}
render (input, origin, Group(delimiter, fragment), rest) = match render(input, origin, fragment, Syntax.NoNodes) {
    Rendered(nodes) => Rendered (Syntax.MoreNodes(Syntax.GroupNode(delimiter, Syntax.Syntax nodes, origin), rest))
    Invalid => Invalid
}
render (input, origin, Join(left, right), rest) = match render(input, origin, right, rest) {
    Rendered(nodes) => render(input, origin, left, nodes)
    Invalid => Invalid
}

append : (Syntax.Nodes, Syntax.Nodes) -> Syntax.Nodes
append (Syntax.NoNodes, rest) = rest
append (Syntax.MoreNodes(node, nodes), rest) = Syntax.MoreNodes(node, append(nodes, rest))
