//! CST projection for expressions, blocks, equations, propositions, and contracts.
import @builtin.string as S
import @builtin.integer as I
import @std.core.ord (sub_int)
import @std.core.option (Option, None, Some)
import @std.data.list (List, Nil, Cons, reverse, append)
import @stage1.source (ByteSpan)
import @stage1.lex.token as T
import @stage1.parse.cst as C
import @stage1.surface.ast as A
import @stage1.surface.cst_util as U
import @stage1.surface.project_type as PT

pub is_expr_node_kind : C.NodeKind -> Bool
is_expr_node_kind kind = is_expr_kind_name(C.node_kind_name(kind))

is_expr_kind_name : String -> Bool
is_expr_kind_name k = match S.equal((k, "PrimaryExpression")) {
    true => true
    false => match S.equal((k, "ParenthesizedExpression")) {
        true => true
        false => is_expr_kind_name_1(k)
    }
}

is_expr_kind_name_1 : String -> Bool
is_expr_kind_name_1 k = match S.equal((k, "TupleExpression")) {
    true => true
    false => match S.equal((k, "ApplicationExpression")) {
        true => true
        false => is_expr_kind_name_2(k)
    }
}

is_expr_kind_name_2 : String -> Bool
is_expr_kind_name_2 k = match S.equal((k, "MultiplicativeExpression")) {
    true => true
    false => match S.equal((k, "AdditiveExpression")) {
        true => true
        false => is_expr_kind_name_3(k)
    }
}

is_expr_kind_name_3 : String -> Bool
is_expr_kind_name_3 k = match S.equal((k, "EqualityExpression")) {
    true => true
    false => match S.equal((k, "UnresolvedInfixExpression")) {
        true => true
        false => is_expr_kind_name_4(k)
    }
}

is_expr_kind_name_4 : String -> Bool
is_expr_kind_name_4 k = match S.equal((k, "FunctionExpression")) {
    true => true
    false => match S.equal((k, "Block")) {
        true => true
        false => is_expr_kind_name_5(k)
    }
}

is_expr_kind_name_5 : String -> Bool
is_expr_kind_name_5 k = match S.equal((k, "MatchExpression")) {
    true => true
    false => match S.equal((k, "ScopeExpression")) {
        true => true
        false => is_expr_kind_name_6(k)
    }
}

is_expr_kind_name_6 : String -> Bool
is_expr_kind_name_6 k = match S.equal((k, "EffectRequest")) {
    true => true
    false => match S.equal((k, "EffectHandler")) {
        true => true
        false => is_expr_kind_name_7(k)
    }
}

is_expr_kind_name_7 : String -> Bool
is_expr_kind_name_7 k = match S.equal((k, "SyntaxQuote")) {
    true => true
    false => match S.equal((k, "SyntaxInvocation")) {
        true => true
        false => S.equal((k, "SyntaxInfixInvocation"))
    }
}

pub find_first_expr_node : List<C.ConcreteNode> -> Option<C.ConcreteNode>
find_first_expr_node nodes = match nodes {
    Nil => None
    Cons(n, rest) => {
        let C.ConcreteNode(kind, _) = n
        match is_expr_node_kind(kind) {
            true => Some(n)
            false => find_first_expr_node(rest)
        }
    }
}

pub filter_expr_nodes : List<C.ConcreteNode> -> List<C.ConcreteNode>
filter_expr_nodes nodes = reverse(filter_expr_nodes_acc((nodes, Nil)))

filter_expr_nodes_acc : (List<C.ConcreteNode>, List<C.ConcreteNode>) -> List<C.ConcreteNode>
filter_expr_nodes_acc (nodes, acc) = match nodes {
    Nil => acc
    Cons(n, rest) => {
        let C.ConcreteNode(kind, _) = n
        match is_expr_node_kind(kind) {
            true => filter_expr_nodes_acc((rest, Cons(n, acc)))
            false => filter_expr_nodes_acc((rest, acc))
        }
    }
}

pub project_first_expr : (U.TokenTable, List<C.ConcreteNode>, ByteSpan) -> A.Expr
project_first_expr (tokens, nodes, sp) = match find_first_expr_node(nodes) {
    Some(en) => project_expr((tokens, en))
    None => A.ExprUnit(sp)
}

pub project_exprs : (U.TokenTable, List<C.ConcreteNode>) -> List<A.Expr>
project_exprs (tokens, nodes) = reverse(project_exprs_acc((tokens, nodes, Nil)))

project_exprs_acc : (U.TokenTable, List<C.ConcreteNode>, List<A.Expr>) -> List<A.Expr>
project_exprs_acc (tokens, nodes, acc) = match nodes {
    Nil => acc
    Cons(n, rest) => project_exprs_acc((tokens, rest, Cons(project_expr((tokens, n)), acc)))
}

pub project_expr : (U.TokenTable, C.ConcreteNode) -> A.Expr
project_expr (tokens, node) = {
    let C.ConcreteNode(kind, _) = node
    let k = C.node_kind_name(kind)
    match S.equal((k, "PrimaryExpression")) {
        true => project_primary_expr((tokens, node))
        false => project_expr_1((tokens, node, k))
    }
}

project_expr_1 : (U.TokenTable, C.ConcreteNode, String) -> A.Expr
project_expr_1 (tokens, node, k) = match S.equal((k, "ParenthesizedExpression")) {
    true => project_paren_expr((tokens, node))
    false => match S.equal((k, "TupleExpression")) {
        true => project_tuple_expr((tokens, node))
        false => project_expr_2((tokens, node, k))
    }
}

project_expr_2 : (U.TokenTable, C.ConcreteNode, String) -> A.Expr
project_expr_2 (tokens, node, k) = match S.equal((k, "ApplicationExpression")) {
    true => project_app_expr((tokens, node))
    false => match S.equal((k, "UnresolvedInfixExpression")) {
        true => project_unresolved_infix((tokens, node))
        false => project_expr_3((tokens, node, k))
    }
}

project_expr_3 : (U.TokenTable, C.ConcreteNode, String) -> A.Expr
project_expr_3 (tokens, node, k) = match S.equal((k, "MultiplicativeExpression")) {
    true => project_infix_expr((tokens, node))
    false => match S.equal((k, "AdditiveExpression")) {
        true => project_infix_expr((tokens, node))
        false => project_expr_4((tokens, node, k))
    }
}

project_expr_4 : (U.TokenTable, C.ConcreteNode, String) -> A.Expr
project_expr_4 (tokens, node, k) = match S.equal((k, "EqualityExpression")) {
    true => project_infix_expr((tokens, node))
    false => match S.equal((k, "FunctionExpression")) {
        true => project_fn_expr((tokens, node))
        false => project_expr_5((tokens, node, k))
    }
}

project_expr_5 : (U.TokenTable, C.ConcreteNode, String) -> A.Expr
project_expr_5 (tokens, node, k) = match S.equal((k, "Block")) {
    true => project_block((tokens, node))
    false => match S.equal((k, "MatchExpression")) {
        true => project_match_expr((tokens, node))
        false => project_expr_6((tokens, node, k))
    }
}

project_expr_6 : (U.TokenTable, C.ConcreteNode, String) -> A.Expr
project_expr_6 (tokens, node, k) = match S.equal((k, "ScopeExpression")) {
    true => project_scope_expr((tokens, node))
    false => match S.equal((k, "EffectRequest")) {
        true => project_effect_request((tokens, node))
        false => project_expr_7((tokens, node, k))
    }
}

project_expr_7 : (U.TokenTable, C.ConcreteNode, String) -> A.Expr
project_expr_7 (tokens, node, k) = match S.equal((k, "EffectHandler")) {
    true => project_effect_handler((tokens, node))
    false => match S.equal((k, "SyntaxQuote")) {
        true => project_quote((tokens, node))
        false => project_expr_syntax_kind((tokens, node, k))
    }
}

project_expr_syntax_kind : (U.TokenTable, C.ConcreteNode, String) -> A.Expr
project_expr_syntax_kind (tokens, node, k) = match S.equal((k, "SyntaxInvocation")) {
    true => project_expr_syntax_invocation((tokens, node))
    false => match S.equal((k, "SyntaxInfixInvocation")) {
        true => project_syntax_infix((tokens, node))
        false => A.ExprUnit(U.node_span((tokens, node)))
    }
}

project_quote : (U.TokenTable, C.ConcreteNode) -> A.Expr
project_quote (tokens, node) = {
    let C.ConcreteNode(_, elems) = node
    let body = quote_body((tokens, elems))
    let parts = reverse(project_quote_elements((tokens, body, Nil, Nil)))
    A.ExprSyntaxQuote(parts, U.node_span((tokens, node)))
}

quote_body : (U.TokenTable, List<C.ConcreteElement>) -> List<C.ConcreteElement>
quote_body (tokens, elems) = match elems {
    Cons(_, Cons(_, rest)) => match reverse(rest) {
        Cons(_, body) => {
            let body = reverse(drop_quote_line_end((tokens, body)))
            drop_quote_line_end((tokens, body))
        }
        Nil => Nil
    }
    _ => Nil
}

drop_quote_line_end : (U.TokenTable, List<C.ConcreteElement>) -> List<C.ConcreteElement>
drop_quote_line_end (tokens, elems) = match elems {
    Cons(C.TokenIndex(i), rest) => match U.token_is_tag((tokens, i, "LineEnd")) {
        true => rest
        false => elems
    }
    _ => elems
}

push_quote_literal : (List<A.SurfaceToken>, List<A.QuotePart>) -> List<A.QuotePart>
push_quote_literal (literal, parts) = match literal {
    Nil => parts
    Cons(_, _) => Cons(A.QuoteLiteral(reverse(literal)), parts)
}

project_quote_elements : (U.TokenTable, List<C.ConcreteElement>, List<A.SurfaceToken>, List<A.QuotePart>) -> List<A.QuotePart>
project_quote_elements (tokens, elems, literal, parts) = match elems {
    Nil => push_quote_literal((literal, parts))
    Cons(elem, rest) => match elem {
        C.TokenIndex(i) => {
            let (kind, span, context) = U.token_view_at((tokens, i))
            let token = A.SurfaceToken(kind, span, context)
            project_quote_elements((tokens, rest, Cons(token, literal), parts))
        }
        C.Node(node) => project_quote_node((tokens, node, rest, literal, parts))
        _ => project_quote_elements((tokens, rest, literal, parts))
    }
}

project_quote_node : (U.TokenTable, C.ConcreteNode, List<C.ConcreteElement>, List<A.SurfaceToken>, List<A.QuotePart>) -> List<A.QuotePart>
project_quote_node (tokens, node, rest, literal, parts) = {
    let C.ConcreteNode(kind, children) = node
    match kind {
        C.SyntaxQuote => {
            let nested = reverse(U.collect_all_surface_tokens((tokens, node)))
            project_quote_elements((tokens, rest, append((nested, literal)), parts))
        }
        C.QuoteHole => {
            let sp = U.node_span((tokens, node))
            let name = U.first_spanned((U.collect_name_tokens((tokens, U.child_tokens(children))), sp))
            let expr = A.ExprVar(A.Unqualified(name))
            project_quote_elements((tokens, rest, Nil, Cons(A.QuoteSplice(expr), push_quote_literal((literal, parts)))))
        }
        C.SyntaxEscape => {
            let expr = project_first_expr((tokens, U.child_nodes(children), U.node_span((tokens, node))))
            project_quote_elements((tokens, rest, Nil, Cons(A.QuoteSplice(expr), push_quote_literal((literal, parts)))))
        }
        _ => project_quote_elements((tokens, append((children, rest)), literal, parts))
    }
}

project_primary_expr : (U.TokenTable, C.ConcreteNode) -> A.Expr
project_primary_expr (tokens, node) = {
    let C.ConcreteNode(_, elems) = node
    let nodes = U.child_nodes(elems)
    let idxs = U.child_tokens(elems)
    let sp = U.node_span((tokens, node))
    match U.find_child_kind((nodes, "QualifiedName")) {
        Some(qn) => A.ExprVar(U.project_qualified_name((tokens, qn)))
        None => match find_first_expr_node(nodes) {
            Some(inner) => project_expr((tokens, inner))
            None => project_primary_tokens((tokens, idxs, sp))
        }
    }
}

project_primary_tokens : (U.TokenTable, List<Int>, ByteSpan) -> A.Expr
project_primary_tokens (tokens, idxs, sp) = match idxs {
    Nil => A.ExprUnit(sp)
    Cons(i, rest) => {
        let (tag, payload) = T.kind_tag_and_payload(U.token_kind_at((tokens, i)))
        project_primary_tag((tokens, i, rest, tag, payload, sp))
    }
}

project_primary_tag : (U.TokenTable, Int, List<Int>, String, Option<String>, ByteSpan) -> A.Expr
project_primary_tag (tokens, i, rest, tag, payload, sp) = match S.equal((tag, "Integer")) {
    true => A.ExprInt(U.opt_str(payload), sp)
    false => match S.equal((tag, "FloatLiteral")) {
        true => A.ExprFloat(U.opt_str(payload), sp)
        false => project_primary_tag_1((tokens, i, rest, tag, payload, sp))
    }
}

project_primary_tag_1 : (U.TokenTable, Int, List<Int>, String, Option<String>, ByteSpan) -> A.Expr
project_primary_tag_1 (tokens, i, rest, tag, payload, sp) = match S.equal((tag, "StringLiteral")) {
    true => A.ExprString(U.opt_str(payload), sp)
    false => match S.equal((tag, "True")) {
        true => A.ExprBool(true, sp)
        false => project_primary_tag_2((tokens, i, rest, tag, payload, sp))
    }
}

project_primary_tag_2 : (U.TokenTable, Int, List<Int>, String, Option<String>, ByteSpan) -> A.Expr
project_primary_tag_2 (tokens, i, rest, tag, payload, sp) = match S.equal((tag, "False")) {
    true => A.ExprBool(false, sp)
    false => match S.equal((tag, "Question")) {
        true => A.ExprHole(U.first_spanned((U.collect_name_tokens((tokens, rest)), sp)), sp)
        false => project_primary_tag_3((tokens, i, tag, payload, sp))
    }
}

project_primary_tag_3 : (U.TokenTable, Int, String, Option<String>, ByteSpan) -> A.Expr
project_primary_tag_3 (tokens, i, tag, payload, sp) = match S.equal((tag, "Identifier")) {
    true => A.ExprVar(A.Unqualified(U.token_name((tokens, i, U.opt_str(payload)))))
    false => match S.equal((tag, "UpperIdentifier")) {
        true => A.ExprVar(A.Unqualified(U.token_name((tokens, i, U.opt_str(payload)))))
        false => A.ExprUnit(sp)
    }
}

project_paren_expr : (U.TokenTable, C.ConcreteNode) -> A.Expr
project_paren_expr (tokens, node) = {
    let C.ConcreteNode(_, elems) = node
    let sp = U.node_span((tokens, node))
    A.ExprParen(project_first_expr((tokens, U.child_nodes(elems), sp)), sp)
}

project_tuple_expr : (U.TokenTable, C.ConcreteNode) -> A.Expr
project_tuple_expr (tokens, node) = {
    let C.ConcreteNode(_, elems) = node
    let sp = U.node_span((tokens, node))
    A.ExprTuple(project_exprs((tokens, filter_expr_nodes(U.child_nodes(elems)))), sp)
}

project_app_expr : (U.TokenTable, C.ConcreteNode) -> A.Expr
project_app_expr (tokens, node) = {
    let C.ConcreteNode(_, elems) = node
    let sp = U.node_span((tokens, node))
    let exprs = project_exprs((tokens, filter_expr_nodes(U.child_nodes(elems))))
    match exprs {
        Nil => A.ExprUnit(sp)
        Cons(f, rest) => match rest {
            Cons(a, _) => A.ExprApp(f, a, sp)
            Nil => f
        }
    }
}

project_infix_expr : (U.TokenTable, C.ConcreteNode) -> A.Expr
project_infix_expr (tokens, node) = {
    let C.ConcreteNode(_, elems) = node
    let sp = U.node_span((tokens, node))
    let idxs = U.child_tokens(elems)
    let op = U.find_infix_op((tokens, idxs))
    let exprs = project_exprs((tokens, filter_expr_nodes(U.child_nodes(elems))))
    build_infix_expr((op, exprs, sp, U.infix_context((tokens, idxs))))
}

project_unresolved_infix : (U.TokenTable, C.ConcreteNode) -> A.Expr
project_unresolved_infix (tokens, node) = {
    let C.ConcreteNode(_, elems) = node
    let sp = U.node_span((tokens, node))
    let idxs = U.child_tokens(elems)
    let op = U.find_infix_op((tokens, idxs))
    let arg_nodes = U.filter_child_kind((U.child_nodes(elems), "SyntaxArgument"))
    let exprs = project_syntax_arg_exprs((tokens, arg_nodes, sp))
    build_infix_expr((op, exprs, sp, U.infix_context((tokens, idxs))))
}

build_infix_expr : (A.InfixOp, List<A.Expr>, ByteSpan, A.SyntaxContext) -> A.Expr
build_infix_expr (op, exprs, sp, context) = match exprs {
    Nil => A.ExprUnit(sp)
    Cons(l, rest) => match rest {
        Cons(r, _) => A.ExprInfix(op, l, r, sp, context)
        Nil => l
    }
}

project_syntax_arg_exprs : (U.TokenTable, List<C.ConcreteNode>, ByteSpan) -> List<A.Expr>
project_syntax_arg_exprs (tokens, nodes, sp) = reverse(project_syntax_arg_exprs_acc((tokens, nodes, sp, Nil)))

project_syntax_arg_exprs_acc : (U.TokenTable, List<C.ConcreteNode>, ByteSpan, List<A.Expr>) -> List<A.Expr>
project_syntax_arg_exprs_acc (tokens, nodes, sp, acc) = match nodes {
    Nil => acc
    Cons(n, rest) => {
        let C.ConcreteNode(_, elems) = n
        project_syntax_arg_exprs_acc((tokens, rest, sp, Cons(project_first_expr((tokens, U.child_nodes(elems), sp)), acc)))
    }
}

project_fn_expr : (U.TokenTable, C.ConcreteNode) -> A.Expr
project_fn_expr (tokens, node) = {
    let C.ConcreteNode(_, elems) = node
    let nodes = U.child_nodes(elems)
    let sp = U.node_span((tokens, node))
    let pats = project_fn_params((tokens, nodes))
    let ret = match U.find_child_kind((nodes, "Type")) {
        Some(tn) => Some(PT.project_type((tokens, tn)))
        None => None
    }
    let body = project_first_expr((tokens, nodes, sp))
    A.ExprLambda(pats, ret, body, sp)
}

project_fn_params : (U.TokenTable, List<C.ConcreteNode>) -> List<A.Pattern>
project_fn_params (tokens, nodes) = reverse(project_fn_params_acc((tokens, nodes, Nil)))

project_fn_params_acc : (U.TokenTable, List<C.ConcreteNode>, List<A.Pattern>) -> List<A.Pattern>
project_fn_params_acc (tokens, nodes, acc) = match nodes {
    Nil => acc
    Cons(n, rest) => match U.node_kind_is((n, "Pattern")) {
        true => project_fn_params_acc((tokens, rest, Cons(PT.project_pattern((tokens, n)), acc)))
        false => match U.node_kind_is((n, "TypedPattern")) {
            true => project_fn_params_acc((tokens, rest, Cons(PT.project_pattern((tokens, n)), acc)))
            false => project_fn_params_acc((tokens, rest, acc))
        }
    }
}

pub project_block : (U.TokenTable, C.ConcreteNode) -> A.Expr
project_block (tokens, node) = {
    let C.ConcreteNode(_, elems) = node
    let nodes = U.child_nodes(elems)
    let sp = U.node_span((tokens, node))
    let items = project_block_items((tokens, nodes))
    let result_expr = project_last_expr((tokens, filter_expr_nodes(nodes), sp))
    A.ExprBlock(items, result_expr, sp)
}

project_last_expr : (U.TokenTable, List<C.ConcreteNode>, ByteSpan) -> A.Expr
project_last_expr (tokens, nodes, sp) = match reverse(nodes) {
    Cons(last, _) => project_expr((tokens, last))
    Nil => A.ExprUnit(sp)
}

project_block_items : (U.TokenTable, List<C.ConcreteNode>) -> List<A.BlockItem>
project_block_items (tokens, nodes) = reverse(project_block_items_acc((tokens, nodes, Nil)))

project_block_items_acc : (U.TokenTable, List<C.ConcreteNode>, List<A.BlockItem>) -> List<A.BlockItem>
project_block_items_acc (tokens, nodes, acc) = match nodes {
    Nil => acc
    Cons(n, rest) => match project_block_item_opt((tokens, n)) {
        Some(item) => project_block_items_acc((tokens, rest, Cons(item, acc)))
        None => project_block_items_acc((tokens, rest, acc))
    }
}

project_block_item_opt : (U.TokenTable, C.ConcreteNode) -> Option<A.BlockItem>
project_block_item_opt (tokens, node) = {
    let C.ConcreteNode(kind, _) = node
    let k = C.node_kind_name(kind)
    match S.equal((k, "LocalBinding")) {
        true => Some(project_local_binding((tokens, node)))
        false => project_block_item_opt_1((tokens, node, k))
    }
}

project_block_item_opt_1 : (U.TokenTable, C.ConcreteNode, String) -> Option<A.BlockItem>
project_block_item_opt_1 (tokens, node, k) = match S.equal((k, "RecursiveBindingGroup")) {
    true => Some(project_rec_group((tokens, node)))
    false => match S.equal((k, "NewtypeDeclaration")) {
        true => Some(project_local_newtype((tokens, node)))
        false => project_block_item_opt_2((tokens, node, k))
    }
}

project_block_item_opt_2 : (U.TokenTable, C.ConcreteNode, String) -> Option<A.BlockItem>
project_block_item_opt_2 (tokens, node, k) = match S.equal((k, "LexicalEvidenceDeclaration")) {
    true => Some(project_lexical_evidence((tokens, node)))
    false => match S.equal((k, "BlockAssumption")) {
        true => Some(project_block_assumption((tokens, node)))
        false => None
    }
}

project_local_binding : (U.TokenTable, C.ConcreteNode) -> A.BlockItem
project_local_binding (tokens, node) = {
    let C.ConcreteNode(_, elems) = node
    let nodes = U.child_nodes(elems)
    let sp = U.node_span((tokens, node))
    let pat = match U.find_child_kind((nodes, "Pattern")) {
        Some(pn) => PT.project_pattern((tokens, pn))
        None => A.PatWildcard(sp)
    }
    let ann = match U.find_child_kind((nodes, "Type")) {
        Some(tn) => Some(PT.project_type((tokens, tn)))
        None => None
    }
    let rhs = project_first_expr((tokens, nodes, sp))
    A.BlockLet(pat, ann, rhs, sp)
}

project_rec_group : (U.TokenTable, C.ConcreteNode) -> A.BlockItem
project_rec_group (tokens, node) = {
    let C.ConcreteNode(_, elems) = node
    let sp = U.node_span((tokens, node))
    let members = project_rec_members((tokens, U.filter_child_kind((U.child_nodes(elems), "RecursiveBindingMember"))))
    A.BlockLetRec(members, sp)
}

project_rec_members : (U.TokenTable, List<C.ConcreteNode>) -> List<A.RecBinding>
project_rec_members (tokens, nodes) = reverse(project_rec_members_acc((tokens, nodes, Nil)))

project_rec_members_acc : (U.TokenTable, List<C.ConcreteNode>, List<A.RecBinding>) -> List<A.RecBinding>
project_rec_members_acc (tokens, nodes, acc) = match nodes {
    Nil => acc
    Cons(n, rest) => {
        let C.ConcreteNode(_, elems) = n
        let children = U.child_nodes(elems)
        let sp = U.node_span((tokens, n))
        let name = U.project_binder_child((tokens, children, sp))
        let ann = match U.find_child_kind((children, "Type")) {
            Some(tn) => Some(PT.project_type((tokens, tn)))
            None => None
        }
        let rhs = project_first_expr((tokens, children, sp))
        project_rec_members_acc((tokens, rest, Cons(A.RecBinding(name, ann, rhs, sp), acc)))
    }
}

project_local_newtype : (U.TokenTable, C.ConcreteNode) -> A.BlockItem
project_local_newtype (tokens, node) = {
    let C.ConcreteNode(_, elems) = node
    let idxs = U.child_tokens(elems)
    let nodes = U.child_nodes(elems)
    let sp = U.node_span((tokens, node))
    let name = U.first_spanned((U.collect_upper_tokens((tokens, idxs)), sp))
    let (params, _) = PT.project_type_params_opt((tokens, nodes))
    let (ctor_name, repr) = match U.find_child_kind((nodes, "ConstructorDeclaration")) {
        Some(cn) => PT.project_newtype_ctor((tokens, cn))
        None => (name, A.TypePrimitive(A.PrimUnit, sp))
    }
    A.BlockNewtype(name, params, ctor_name, repr, sp)
}

project_lexical_evidence : (U.TokenTable, C.ConcreteNode) -> A.BlockItem
project_lexical_evidence (tokens, node) = {
    let C.ConcreteNode(_, elems) = node
    let nodes = U.child_nodes(elems)
    let sp = U.node_span((tokens, node))
    let head = match U.find_child_kind((nodes, "InterfaceApplication")) {
        Some(ia) => PT.project_interface_app((tokens, ia))
        None => A.InterfaceApp(A.Unqualified(A.SpannedName("", sp, A.SourceContext)), Nil, sp)
    }
    let eqs = project_equations((tokens, U.filter_child_kind((nodes, "Equation"))))
    A.BlockLexicalEvidence(head, eqs, sp)
}

project_block_assumption : (U.TokenTable, C.ConcreteNode) -> A.BlockItem
project_block_assumption (tokens, node) = {
    let C.ConcreteNode(_, elems) = node
    let sp = U.node_span((tokens, node))
    A.BlockAssume(project_first_prop((tokens, U.child_nodes(elems), sp)), sp)
}

project_match_expr : (U.TokenTable, C.ConcreteNode) -> A.Expr
project_match_expr (tokens, node) = {
    let C.ConcreteNode(_, elems) = node
    let nodes = U.child_nodes(elems)
    let sp = U.node_span((tokens, node))
    let scrutinee = project_first_expr((tokens, nodes, sp))
    let arms = project_match_arms((tokens, U.filter_child_kind((nodes, "MatchArm"))))
    A.ExprMatch(scrutinee, arms, sp)
}

project_match_arms : (U.TokenTable, List<C.ConcreteNode>) -> List<A.MatchArm>
project_match_arms (tokens, nodes) = reverse(project_match_arms_acc((tokens, nodes, Nil)))

project_match_arms_acc : (U.TokenTable, List<C.ConcreteNode>, List<A.MatchArm>) -> List<A.MatchArm>
project_match_arms_acc (tokens, nodes, acc) = match nodes {
    Nil => acc
    Cons(n, rest) => {
        let C.ConcreteNode(_, elems) = n
        let children = U.child_nodes(elems)
        let sp = U.node_span((tokens, n))
        let pat = match U.find_child_kind((children, "Pattern")) {
            Some(pn) => PT.project_pattern((tokens, pn))
            None => A.PatWildcard(sp)
        }
        let body = project_first_expr((tokens, children, sp))
        project_match_arms_acc((tokens, rest, Cons(A.MatchArm(pat, body, sp), acc)))
    }
}

project_scope_expr : (U.TokenTable, C.ConcreteNode) -> A.Expr
project_scope_expr (tokens, node) = {
    let C.ConcreteNode(_, elems) = node
    let nodes = U.child_nodes(elems)
    let sp = U.node_span((tokens, node))
    let scope_name = U.first_spanned((U.collect_upper_tokens((tokens, U.child_tokens(elems))), sp))
    let body = project_first_expr((tokens, nodes, sp))
    A.ExprScope(scope_name, body, sp)
}

project_effect_request : (U.TokenTable, C.ConcreteNode) -> A.Expr
project_effect_request (tokens, node) = {
    let C.ConcreteNode(_, elems) = node
    let nodes = U.child_nodes(elems)
    let idxs = U.child_tokens(elems)
    let sp = U.node_span((tokens, node))
    let inst = match U.find_child_kind((nodes, "EffectInstance")) {
        Some(ei) => PT.project_effect_instance((tokens, ei))
        None => A.EffectInstance(A.Unqualified(A.SpannedName("", sp, A.SourceContext)), Nil, sp)
    }
    let op = U.last_lower_spanned((tokens, idxs, sp))
    let arg = match find_first_expr_node(nodes) {
        Some(en) => Some(project_expr((tokens, en)))
        None => None
    }
    A.ExprEffectRequest(inst, op, arg, sp)
}

project_effect_handler : (U.TokenTable, C.ConcreteNode) -> A.Expr
project_effect_handler (tokens, node) = {
    let C.ConcreteNode(_, elems) = node
    let nodes = U.child_nodes(elems)
    let idxs = U.child_tokens(elems)
    let sp = U.node_span((tokens, node))
    let selectors = project_handler_effect_instances((tokens, U.filter_child_kind((nodes, "EffectInstance"))))
    let preds = project_handler_matches((tokens, U.filter_child_kind((nodes, "EffectMatch"))))
    let is_cont = has_word_in_tokens((tokens, idxs, "continuation"))
    let runner = match U.find_child_kind((nodes, "ParenthesizedExpression")) {
        Some(pn) => project_expr((tokens, pn))
        None => A.ExprUnit(sp)
    }
    let body = match U.find_child_kind((nodes, "Block")) {
        Some(bn) => project_expr((tokens, bn))
        None => A.ExprUnit(sp)
    }
    A.ExprEffectHandler(selectors, preds, is_cont, runner, body, sp)
}

has_word_in_tokens : (U.TokenTable, List<Int>, String) -> Bool
has_word_in_tokens (tokens, idxs, word) = match idxs {
    Nil => false
    Cons(i, rest) => match U.token_is_word((tokens, i, word)) {
        true => true
        false => has_word_in_tokens((tokens, rest, word))
    }
}

project_handler_effect_instances : (U.TokenTable, List<C.ConcreteNode>) -> List<A.EffectInstance>
project_handler_effect_instances (tokens, nodes) = reverse(project_handler_effect_instances_acc((tokens, nodes, Nil)))

project_handler_effect_instances_acc : (U.TokenTable, List<C.ConcreteNode>, List<A.EffectInstance>) -> List<A.EffectInstance>
project_handler_effect_instances_acc (tokens, nodes, acc) = match nodes {
    Nil => acc
    Cons(n, rest) => project_handler_effect_instances_acc((tokens, rest, Cons(PT.project_effect_instance((tokens, n)), acc)))
}

project_handler_matches : (U.TokenTable, List<C.ConcreteNode>) -> List<A.EffectMatchPred>
project_handler_matches (tokens, nodes) = reverse(project_handler_matches_acc((tokens, nodes, Nil)))

project_handler_matches_acc : (U.TokenTable, List<C.ConcreteNode>, List<A.EffectMatchPred>) -> List<A.EffectMatchPred>
project_handler_matches_acc (tokens, nodes, acc) = match nodes {
    Nil => acc
    Cons(n, rest) => {
        let C.ConcreteNode(_, elems) = n
        let children = U.child_nodes(elems)
        let idxs = U.child_tokens(elems)
        let sp = U.node_span((tokens, n))
        let eff = U.project_upper_ref((tokens, children, idxs, sp))
        let op = U.last_lower_spanned((tokens, idxs, sp))
        let ty_opt = match U.find_child_kind((children, "Type")) {
            Some(tn) => Some(PT.project_type((tokens, tn)))
            None => None
        }
        project_handler_matches_acc((tokens, rest, Cons(A.EffectMatchPred(eff, op, ty_opt, sp), acc)))
    }
}

project_syntax_infix : (U.TokenTable, C.ConcreteNode) -> A.Expr
project_syntax_infix (tokens, node) = {
    let C.ConcreteNode(_, elems) = node
    let idxs = U.child_tokens(elems)
    let sp = U.node_span((tokens, node))
    let operands = project_matched_arguments((tokens, U.child_nodes(elems)))
    match operands {
        Cons(lhs, Cons(rhs, Nil)) => A.ExprSyntaxInfix(U.find_infix_op((tokens, idxs)), lhs, rhs, sp, U.infix_context((tokens, idxs)))
        _ => A.ExprUnit(sp)
    }
}

project_expr_syntax_invocation : (U.TokenTable, C.ConcreteNode) -> A.Expr
project_expr_syntax_invocation (tokens, node) = {
    let C.ConcreteNode(_, elems) = node
    let sp = U.node_span((tokens, node))
    let head = U.first_spanned((U.collect_name_tokens((tokens, U.child_tokens(elems))), sp))
    let nodes = U.child_nodes(elems)
    let args = project_matched_arguments((tokens, nodes))
    let operands = project_last_operand((tokens, nodes))
    let args = append((args, operands))
    A.ExprSyntaxInvocation(head, args, sp)
}

pub project_matched_arguments : (U.TokenTable, List<C.ConcreteNode>) -> List<A.SyntaxArg>
project_matched_arguments (tokens, nodes) = match nodes {
    Nil => Nil
    Cons(node, rest) => append((project_matched_argument((tokens, node)), project_matched_arguments((tokens, rest))))
}

project_matched_argument : (U.TokenTable, C.ConcreteNode) -> List<A.SyntaxArg>
project_matched_argument (tokens, node) = {
    let C.ConcreteNode(kind, elems) = node
    match kind {
        C.SyntaxArgument => Cons(project_syntax_arg((tokens, node)), Nil)
        C.SyntaxCapturedArgument => Cons(project_protected_arg((tokens, node)), Nil)
        C.SyntaxMatchedGroup => project_matched_arguments((tokens, U.child_nodes(elems)))
        C.SyntaxMatchedRepeat => project_repeated_args((tokens, node, U.child_nodes(elems)))
        _ => Nil
    }
}

project_last_operand : (U.TokenTable, List<C.ConcreteNode>) -> List<A.SyntaxArg>
project_last_operand (tokens, nodes) = match U.find_child_kind((nodes, "SyntaxLastOperand")) {
    Some(node) => Cons(project_protected_arg((tokens, node)), Nil)
    None => Nil
}

project_protected_arg : (U.TokenTable, C.ConcreteNode) -> A.SyntaxArg
project_protected_arg (tokens, node) = {
    let raw = U.collect_all_surface_tokens((tokens, node))
    let sp = U.node_span((tokens, node))
    let arg = project_syntax_arg((tokens, node))
    let typed = match (arg, raw) {
        (A.SyntaxArgTokens(_, _), Cons(A.SurfaceToken(T.Identifier(name), name_sp, context), Nil)) => A.SyntaxArgIdent(A.SpannedName(name, name_sp, context))
        (A.SyntaxArgTokens(_, _), Cons(A.SurfaceToken(T.UpperIdentifier(name), name_sp, context), Nil)) => A.SyntaxArgIdent(A.SpannedName(name, name_sp, context))
        _ => arg
    }
    A.SyntaxArgCaptured(typed, raw, sp)
}

project_repeated_args : (U.TokenTable, C.ConcreteNode, List<C.ConcreteNode>) -> List<A.SyntaxArg>
project_repeated_args (tokens, node, children) = match children {
    Cons(C.ConcreteNode(C.SyntaxCaptureArity(arity), _), iterations) => {
        let rows = project_repeat_rows((tokens, iterations))
        repeat_columns((arity, rows, U.node_span((tokens, node))))
    }
    _ => Nil
}

project_repeat_rows : (U.TokenTable, List<C.ConcreteNode>) -> List<List<A.SyntaxArg>>
project_repeat_rows (tokens, iterations) = match iterations {
    Nil => Nil
    Cons(C.ConcreteNode(C.SyntaxMatchedIteration, elems), rest) => Cons(project_matched_arguments((tokens, U.child_nodes(elems))), project_repeat_rows((tokens, rest)))
    Cons(_, rest) => project_repeat_rows((tokens, rest))
}

/// Transpose matcher iterations into one argument per capture, including empty lanes.
repeat_columns : (Int, List<List<A.SyntaxArg>>, ByteSpan) -> List<A.SyntaxArg>
repeat_columns (arity, rows, sp) = match I.equal((arity, 0)) {
    true => Nil
    false => {
        let (values, remaining) = repeat_column(rows)
        Cons(A.SyntaxArgRepeated(values, sp), repeat_columns((sub_int((arity, 1)), remaining, sp)))
    }
}

repeat_column : List<List<A.SyntaxArg>> -> (List<A.SyntaxArg>, List<List<A.SyntaxArg>>)
repeat_column rows = match rows {
    Nil => (Nil, Nil)
    Cons(Nil, rest) => repeat_column(rest)
    Cons(Cons(arg, tail), rest) => {
        let (values, remaining) = repeat_column(rest)
        (Cons(arg, values), Cons(tail, remaining))
    }
}

project_syntax_arg : (U.TokenTable, C.ConcreteNode) -> A.SyntaxArg
project_syntax_arg (tokens, node) = {
    let C.ConcreteNode(_, elems) = node
    let nodes = U.child_nodes(elems)
    let sp = U.node_span((tokens, node))
    match U.find_child_kind((nodes, "Type")) {
        Some(tn) => A.SyntaxArgType(PT.project_type((tokens, tn)), sp)
        None => project_syntax_arg_rest((tokens, node, nodes, sp))
    }
}

project_syntax_arg_rest : (U.TokenTable, C.ConcreteNode, List<C.ConcreteNode>, ByteSpan) -> A.SyntaxArg
project_syntax_arg_rest (tokens, node, nodes, sp) = match U.find_child_kind((nodes, "Pattern")) {
    Some(pn) => A.SyntaxArgPattern(PT.project_pattern((tokens, pn)), sp)
    None => match find_first_expr_node(nodes) {
        Some(en) => A.SyntaxArgExpr(project_expr((tokens, en)), sp)
        None => match U.find_child_kind((nodes, "DeclarationFragment")) {
            Some(decl) => A.SyntaxArgDecl(U.collect_all_surface_tokens((tokens, decl)), U.node_span((tokens, decl)))
            None => A.SyntaxArgTokens(U.collect_all_surface_tokens((tokens, node)), sp)
        }
    }
}

pub project_equations : (U.TokenTable, List<C.ConcreteNode>) -> List<A.Equation>
project_equations (tokens, nodes) = reverse(project_equations_acc((tokens, nodes, Nil)))

project_equations_acc : (U.TokenTable, List<C.ConcreteNode>, List<A.Equation>) -> List<A.Equation>
project_equations_acc (tokens, nodes, acc) = match nodes {
    Nil => acc
    Cons(n, rest) => project_equations_acc((tokens, rest, Cons(project_equation((tokens, n)), acc)))
}

project_equation : (U.TokenTable, C.ConcreteNode) -> A.Equation
project_equation (tokens, node) = {
    let C.ConcreteNode(_, elems) = node
    let nodes = U.child_nodes(elems)
    let sp = U.node_span((tokens, node))
    let name = U.project_binder_child((tokens, nodes, sp))
    let pats = PT.project_patterns((tokens, U.filter_child_kind((nodes, "Pattern"))))
    let body = project_first_expr((tokens, nodes, sp))
    A.Equation(name, pats, body, sp)
}

clause_has_word : (U.TokenTable, List<Int>, String) -> Bool
clause_has_word (tokens, idxs, word) = match idxs {
    Nil => false
    Cons(i, rest) => match U.token_is_word((tokens, i, word)) {
        true => true
        false => clause_has_word((tokens, rest, word))
    }
}

project_ensures_clause : (U.TokenTable, C.ConcreteNode) -> (A.Proposition, Bool)
project_ensures_clause (tokens, node) = {
    let C.ConcreteNode(_, elems) = node
    let assumed = clause_has_word((tokens, U.child_tokens(elems), "assume"))
    (project_clause_prop((tokens, node)), assumed)
}

pub project_contract : (U.TokenTable, List<C.ConcreteNode>) -> A.Contract
project_contract (tokens, nodes) = {
    let req = match U.find_child_kind((nodes, "RequiresClause")) {
        Some(rn) => Some(project_clause_prop((tokens, rn)))
        None => None
    }
    let ens = match U.find_child_kind((nodes, "EnsuresClause")) {
        Some(en) => Some(project_ensures_clause((tokens, en)))
        None => None
    }
    let (slots, ans_opt) = match U.find_child_kind((nodes, "FixedEffectContract")) {
        Some(fc) => {
            let C.ConcreteNode(_, elems) = fc
            let fc_nodes = U.child_nodes(elems)
            let sls = project_fixed_slots((tokens, U.filter_child_kind((fc_nodes, "FixedEffectSlot"))))
            let ao = match U.find_child_kind((fc_nodes, "Type")) {
                Some(tn) => Some(PT.project_type((tokens, tn)))
                None => None
            }
            (sls, ao)
        }
        None => (Nil, None)
    }
    A.Contract(req, ens, slots, ans_opt)
}

project_fixed_slots : (U.TokenTable, List<C.ConcreteNode>) -> List<A.FixedEffectSlot>
project_fixed_slots (tokens, nodes) = reverse(project_fixed_slots_acc((tokens, nodes, Nil)))

project_fixed_slots_acc : (U.TokenTable, List<C.ConcreteNode>, List<A.FixedEffectSlot>) -> List<A.FixedEffectSlot>
project_fixed_slots_acc (tokens, nodes, acc) = match nodes {
    Nil => acc
    Cons(n, rest) => {
        let C.ConcreteNode(_, elems) = n
        let children = U.child_nodes(elems)
        let sp = U.node_span((tokens, n))
        let inst = match U.find_child_kind((children, "EffectInstance")) {
            Some(ei) => PT.project_effect_instance((tokens, ei))
            None => A.EffectInstance(A.Unqualified(A.SpannedName("", sp, A.SourceContext)), Nil, sp)
        }
        let ty = match U.find_child_kind((children, "Type")) {
            Some(tn) => PT.project_type((tokens, tn))
            None => A.TypePrimitive(A.PrimUnit, sp)
        }
        project_fixed_slots_acc((tokens, rest, Cons(A.FixedEffectSlot(inst, ty, sp), acc)))
    }
}

is_prop_node_kind : C.NodeKind -> Bool
is_prop_node_kind kind = is_prop_kind_name(C.node_kind_name(kind))

is_prop_kind_name : String -> Bool
is_prop_kind_name k = match S.equal((k, "PropositionAtom")) {
    true => true
    false => match S.equal((k, "PropositionLaw")) {
        true => true
        false => is_prop_kind_name_1(k)
    }
}

is_prop_kind_name_1 : String -> Bool
is_prop_kind_name_1 k = match S.equal((k, "PropositionAnd")) {
    true => true
    false => match S.equal((k, "PropositionOr")) {
        true => true
        false => is_prop_kind_name_2(k)
    }
}

is_prop_kind_name_2 : String -> Bool
is_prop_kind_name_2 k = match S.equal((k, "PropositionImplies")) {
    true => true
    false => match S.equal((k, "PropositionNot")) {
        true => true
        false => is_prop_kind_name_3(k)
    }
}

is_prop_kind_name_3 : String -> Bool
is_prop_kind_name_3 k = match S.equal((k, "PropositionForall")) {
    true => true
    false => S.equal((k, "PropositionMatch"))
}

find_first_prop_node : List<C.ConcreteNode> -> Option<C.ConcreteNode>
find_first_prop_node nodes = match nodes {
    Nil => None
    Cons(n, rest) => {
        let C.ConcreteNode(kind, _) = n
        match is_prop_node_kind(kind) {
            true => Some(n)
            false => find_first_prop_node(rest)
        }
    }
}

filter_prop_nodes : List<C.ConcreteNode> -> List<C.ConcreteNode>
filter_prop_nodes nodes = reverse(filter_prop_nodes_acc((nodes, Nil)))

filter_prop_nodes_acc : (List<C.ConcreteNode>, List<C.ConcreteNode>) -> List<C.ConcreteNode>
filter_prop_nodes_acc (nodes, acc) = match nodes {
    Nil => acc
    Cons(n, rest) => {
        let C.ConcreteNode(kind, _) = n
        match is_prop_node_kind(kind) {
            true => filter_prop_nodes_acc((rest, Cons(n, acc)))
            false => filter_prop_nodes_acc((rest, acc))
        }
    }
}

project_clause_prop : (U.TokenTable, C.ConcreteNode) -> A.Proposition
project_clause_prop (tokens, node) = {
    let C.ConcreteNode(_, elems) = node
    project_first_prop((tokens, U.child_nodes(elems), U.node_span((tokens, node))))
}

pub project_first_prop : (U.TokenTable, List<C.ConcreteNode>, ByteSpan) -> A.Proposition
project_first_prop (tokens, nodes, sp) = match find_first_prop_node(nodes) {
    Some(pn) => project_prop((tokens, pn))
    None => A.PropAtom(A.ExprBool(true, sp), sp)
}

project_prop_atom : (U.TokenTable, List<C.ConcreteElement>, List<C.ConcreteNode>, ByteSpan) -> A.Proposition
project_prop_atom (tokens, elems, nodes, sp) = {
    let exprs = filter_expr_nodes(nodes)
    match exprs {
        Cons(lhs_n, Cons(rhs_n, _)) => {
            let lhs = project_expr((tokens, lhs_n))
            let rhs = project_expr((tokens, rhs_n))
            let idxs = U.child_tokens(elems)
            let has_lt = U.has_token_tag((tokens, idxs, "Less"))
            let has_eq = U.has_token_tag((tokens, idxs, "Equal"))
            let op = match (has_lt, has_eq) {
                (true, true) => A.CmpLe
                (true, false) => A.CmpLt
                _ => A.CmpEq
            }
            A.PropCompare(op, lhs, rhs, sp)
        }
        _ => A.PropAtom(project_first_expr((tokens, nodes, sp)), sp)
    }
}

project_prop : (U.TokenTable, C.ConcreteNode) -> A.Proposition
project_prop (tokens, node) = {
    let C.ConcreteNode(kind, elems) = node
    let k = C.node_kind_name(kind)
    let nodes = U.child_nodes(elems)
    let sp = U.node_span((tokens, node))
    match S.equal((k, "PropositionAtom")) {
        true => project_prop_atom((tokens, elems, nodes, sp))
        false => project_prop_1((tokens, k, nodes, sp))
    }
}

project_prop_1 : (U.TokenTable, String, List<C.ConcreteNode>, ByteSpan) -> A.Proposition
project_prop_1 (tokens, k, nodes, sp) = match S.equal((k, "PropositionLaw")) {
    true => match U.find_child_kind((nodes, "LawInstance")) {
        Some(li) => A.PropLaw(project_law_instance((tokens, li)), sp)
        None => A.PropAtom(A.ExprBool(true, sp), sp)
    }
    false => match S.equal((k, "PropositionNot")) {
        true => A.PropNot(project_first_prop((tokens, nodes, sp)), sp)
        false => project_prop_2((tokens, k, nodes, sp))
    }
}

project_prop_2 : (U.TokenTable, String, List<C.ConcreteNode>, ByteSpan) -> A.Proposition
project_prop_2 (tokens, k, nodes, sp) = match S.equal((k, "PropositionForall")) {
    true => A.PropForall(PT.project_typed_binders((tokens, U.filter_child_kind((nodes, "TypedBinder")))), project_first_prop((tokens, nodes, sp)), sp)
    false => match S.equal((k, "PropositionMatch")) {
        true => A.PropMatch(project_first_expr((tokens, nodes, sp)), project_prop_arms((tokens, U.filter_child_kind((nodes, "PropositionArm")))), sp)
        false => project_binary_prop((tokens, k, filter_prop_nodes(nodes), sp))
    }
}

project_binary_prop : (U.TokenTable, String, List<C.ConcreteNode>, ByteSpan) -> A.Proposition
project_binary_prop (tokens, k, props, sp) = match props {
    Nil => A.PropAtom(A.ExprBool(true, sp), sp)
    Cons(a, rest) => match rest {
        Nil => project_prop((tokens, a))
        Cons(b, _) => build_binary_prop((k, project_prop((tokens, a)), project_prop((tokens, b)), sp))
    }
}

build_binary_prop : (String, A.Proposition, A.Proposition, ByteSpan) -> A.Proposition
build_binary_prop (k, pa, pb, sp) = match S.equal((k, "PropositionAnd")) {
    true => A.PropAnd(pa, pb, sp)
    false => match S.equal((k, "PropositionOr")) {
        true => A.PropOr(pa, pb, sp)
        false => A.PropImplies(pa, pb, sp)
    }
}

project_prop_arms : (U.TokenTable, List<C.ConcreteNode>) -> List<A.PropArm>
project_prop_arms (tokens, nodes) = reverse(project_prop_arms_acc((tokens, nodes, Nil)))

project_prop_arms_acc : (U.TokenTable, List<C.ConcreteNode>, List<A.PropArm>) -> List<A.PropArm>
project_prop_arms_acc (tokens, nodes, acc) = match nodes {
    Nil => acc
    Cons(n, rest) => {
        let C.ConcreteNode(_, elems) = n
        let children = U.child_nodes(elems)
        let sp = U.node_span((tokens, n))
        let pat = match U.find_child_kind((children, "Pattern")) {
            Some(pn) => PT.project_pattern((tokens, pn))
            None => A.PatWildcard(sp)
        }
        let body = project_first_prop((tokens, children, sp))
        project_prop_arms_acc((tokens, rest, Cons(A.PropArm(pat, body, sp), acc)))
    }
}

pub project_law_instance : (U.TokenTable, C.ConcreteNode) -> A.LawInstance
project_law_instance (tokens, node) = {
    let C.ConcreteNode(_, elems) = node
    let nodes = U.child_nodes(elems)
    let idxs = U.child_tokens(elems)
    let sp = U.node_span((tokens, node))
    let target = U.project_upper_ref((tokens, nodes, idxs, sp))
    let tys = PT.project_types((tokens, U.filter_child_kind((nodes, "Type"))))
    let args = project_exprs((tokens, filter_expr_nodes(nodes)))
    A.LawInstance(target, tys, args, sp)
}

pub project_expression_fragment : C.Parsed -> Option<A.Expr>
project_expression_fragment parsed = match U.fragment_root(parsed) {
    Some((tokens, C.ConcreteNode(_, elems))) => match find_first_expr_node(U.child_nodes(elems)) {
        Some(node) => Some(project_expr((tokens, node)))
        None => None
    }
    None => None
}
