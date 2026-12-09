//! CST projection for expressions, blocks, equations, propositions, and contracts.
import @builtin.string as S
import @std.core.option (Option, None, Some)
import @std.data.list (List, Nil, Cons, reverse)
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
    false => S.equal((k, "SyntaxInvocation"))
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

pub project_first_expr : (List<T.Token>, List<C.ConcreteNode>, ByteSpan) -> A.Expr
project_first_expr (tokens, nodes, sp) = match find_first_expr_node(nodes) {
    Some(en) => project_expr((tokens, en))
    None => A.ExprUnit(sp)
}

pub project_exprs : (List<T.Token>, List<C.ConcreteNode>) -> List<A.Expr>
project_exprs (tokens, nodes) = reverse(project_exprs_acc((tokens, nodes, Nil)))

project_exprs_acc : (List<T.Token>, List<C.ConcreteNode>, List<A.Expr>) -> List<A.Expr>
project_exprs_acc (tokens, nodes, acc) = match nodes {
    Nil => acc
    Cons(n, rest) => project_exprs_acc((tokens, rest, Cons(project_expr((tokens, n)), acc)))
}

pub project_expr : (List<T.Token>, C.ConcreteNode) -> A.Expr
project_expr (tokens, node) = {
    let C.ConcreteNode(kind, _) = node
    let k = C.node_kind_name(kind)
    match S.equal((k, "PrimaryExpression")) {
        true => project_primary_expr((tokens, node))
        false => project_expr_1((tokens, node, k))
    }
}

project_expr_1 : (List<T.Token>, C.ConcreteNode, String) -> A.Expr
project_expr_1 (tokens, node, k) = match S.equal((k, "ParenthesizedExpression")) {
    true => project_paren_expr((tokens, node))
    false => match S.equal((k, "TupleExpression")) {
        true => project_tuple_expr((tokens, node))
        false => project_expr_2((tokens, node, k))
    }
}

project_expr_2 : (List<T.Token>, C.ConcreteNode, String) -> A.Expr
project_expr_2 (tokens, node, k) = match S.equal((k, "ApplicationExpression")) {
    true => project_app_expr((tokens, node))
    false => match S.equal((k, "UnresolvedInfixExpression")) {
        true => project_unresolved_infix((tokens, node))
        false => project_expr_3((tokens, node, k))
    }
}

project_expr_3 : (List<T.Token>, C.ConcreteNode, String) -> A.Expr
project_expr_3 (tokens, node, k) = match S.equal((k, "MultiplicativeExpression")) {
    true => project_infix_expr((tokens, node))
    false => match S.equal((k, "AdditiveExpression")) {
        true => project_infix_expr((tokens, node))
        false => project_expr_4((tokens, node, k))
    }
}

project_expr_4 : (List<T.Token>, C.ConcreteNode, String) -> A.Expr
project_expr_4 (tokens, node, k) = match S.equal((k, "EqualityExpression")) {
    true => project_infix_expr((tokens, node))
    false => match S.equal((k, "FunctionExpression")) {
        true => project_fn_expr((tokens, node))
        false => project_expr_5((tokens, node, k))
    }
}

project_expr_5 : (List<T.Token>, C.ConcreteNode, String) -> A.Expr
project_expr_5 (tokens, node, k) = match S.equal((k, "Block")) {
    true => project_block((tokens, node))
    false => match S.equal((k, "MatchExpression")) {
        true => project_match_expr((tokens, node))
        false => project_expr_6((tokens, node, k))
    }
}

project_expr_6 : (List<T.Token>, C.ConcreteNode, String) -> A.Expr
project_expr_6 (tokens, node, k) = match S.equal((k, "ScopeExpression")) {
    true => project_scope_expr((tokens, node))
    false => match S.equal((k, "EffectRequest")) {
        true => project_effect_request((tokens, node))
        false => project_expr_7((tokens, node, k))
    }
}

project_expr_7 : (List<T.Token>, C.ConcreteNode, String) -> A.Expr
project_expr_7 (tokens, node, k) = match S.equal((k, "EffectHandler")) {
    true => project_effect_handler((tokens, node))
    false => match S.equal((k, "SyntaxQuote")) {
        true => A.ExprSyntaxQuote(U.collect_all_surface_tokens((tokens, node)), U.node_span((tokens, node)))
        false => match S.equal((k, "SyntaxInvocation")) {
            true => project_expr_syntax_invocation((tokens, node))
            false => A.ExprUnit(U.node_span((tokens, node)))
        }
    }
}

project_primary_expr : (List<T.Token>, C.ConcreteNode) -> A.Expr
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

project_primary_tokens : (List<T.Token>, List<Int>, ByteSpan) -> A.Expr
project_primary_tokens (tokens, idxs, sp) = match idxs {
    Nil => A.ExprUnit(sp)
    Cons(i, rest) => {
        let (tag, payload) = T.kind_tag_and_payload(U.token_kind_at((tokens, i)))
        project_primary_tag((tokens, i, rest, tag, payload, sp))
    }
}

project_primary_tag : (List<T.Token>, Int, List<Int>, String, Option<String>, ByteSpan) -> A.Expr
project_primary_tag (tokens, i, rest, tag, payload, sp) = match S.equal((tag, "Integer")) {
    true => A.ExprInt(U.opt_str(payload), sp)
    false => match S.equal((tag, "FloatLiteral")) {
        true => A.ExprFloat(U.opt_str(payload), sp)
        false => project_primary_tag_1((tokens, i, rest, tag, payload, sp))
    }
}

project_primary_tag_1 : (List<T.Token>, Int, List<Int>, String, Option<String>, ByteSpan) -> A.Expr
project_primary_tag_1 (tokens, i, rest, tag, payload, sp) = match S.equal((tag, "StringLiteral")) {
    true => A.ExprString(U.opt_str(payload), sp)
    false => match S.equal((tag, "True")) {
        true => A.ExprBool(true, sp)
        false => project_primary_tag_2((tokens, i, rest, tag, payload, sp))
    }
}

project_primary_tag_2 : (List<T.Token>, Int, List<Int>, String, Option<String>, ByteSpan) -> A.Expr
project_primary_tag_2 (tokens, i, rest, tag, payload, sp) = match S.equal((tag, "False")) {
    true => A.ExprBool(false, sp)
    false => match S.equal((tag, "Question")) {
        true => A.ExprHole(U.first_spanned((U.collect_name_tokens((tokens, rest)), sp)), sp)
        false => project_primary_tag_3((tokens, i, tag, payload, sp))
    }
}

project_primary_tag_3 : (List<T.Token>, Int, String, Option<String>, ByteSpan) -> A.Expr
project_primary_tag_3 (tokens, i, tag, payload, sp) = match S.equal((tag, "Identifier")) {
    true => A.ExprVar(A.Unqualified(A.SpannedName(U.opt_str(payload), U.token_span_at((tokens, i)), A.SourceContext)))
    false => match S.equal((tag, "UpperIdentifier")) {
        true => A.ExprVar(A.Unqualified(A.SpannedName(U.opt_str(payload), U.token_span_at((tokens, i)), A.SourceContext)))
        false => A.ExprUnit(sp)
    }
}

project_paren_expr : (List<T.Token>, C.ConcreteNode) -> A.Expr
project_paren_expr (tokens, node) = {
    let C.ConcreteNode(_, elems) = node
    let sp = U.node_span((tokens, node))
    A.ExprParen(project_first_expr((tokens, U.child_nodes(elems), sp)), sp)
}

project_tuple_expr : (List<T.Token>, C.ConcreteNode) -> A.Expr
project_tuple_expr (tokens, node) = {
    let C.ConcreteNode(_, elems) = node
    let sp = U.node_span((tokens, node))
    A.ExprTuple(project_exprs((tokens, filter_expr_nodes(U.child_nodes(elems)))), sp)
}

project_app_expr : (List<T.Token>, C.ConcreteNode) -> A.Expr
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

project_infix_expr : (List<T.Token>, C.ConcreteNode) -> A.Expr
project_infix_expr (tokens, node) = {
    let C.ConcreteNode(_, elems) = node
    let sp = U.node_span((tokens, node))
    let op = U.find_infix_op((tokens, U.child_tokens(elems)))
    let exprs = project_exprs((tokens, filter_expr_nodes(U.child_nodes(elems))))
    build_infix_expr((op, exprs, sp))
}

project_unresolved_infix : (List<T.Token>, C.ConcreteNode) -> A.Expr
project_unresolved_infix (tokens, node) = {
    let C.ConcreteNode(_, elems) = node
    let sp = U.node_span((tokens, node))
    let op = U.find_infix_op((tokens, U.child_tokens(elems)))
    let arg_nodes = U.filter_child_kind((U.child_nodes(elems), "SyntaxArgument"))
    let exprs = project_syntax_arg_exprs((tokens, arg_nodes, sp))
    build_infix_expr((op, exprs, sp))
}

build_infix_expr : (A.InfixOp, List<A.Expr>, ByteSpan) -> A.Expr
build_infix_expr (op, exprs, sp) = match exprs {
    Nil => A.ExprUnit(sp)
    Cons(l, rest) => match rest {
        Cons(r, _) => A.ExprInfix(op, l, r, sp, A.SourceContext)
        Nil => l
    }
}

project_syntax_arg_exprs : (List<T.Token>, List<C.ConcreteNode>, ByteSpan) -> List<A.Expr>
project_syntax_arg_exprs (tokens, nodes, sp) = reverse(project_syntax_arg_exprs_acc((tokens, nodes, sp, Nil)))

project_syntax_arg_exprs_acc : (List<T.Token>, List<C.ConcreteNode>, ByteSpan, List<A.Expr>) -> List<A.Expr>
project_syntax_arg_exprs_acc (tokens, nodes, sp, acc) = match nodes {
    Nil => acc
    Cons(n, rest) => {
        let C.ConcreteNode(_, elems) = n
        project_syntax_arg_exprs_acc((tokens, rest, sp, Cons(project_first_expr((tokens, U.child_nodes(elems), sp)), acc)))
    }
}

project_fn_expr : (List<T.Token>, C.ConcreteNode) -> A.Expr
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

project_fn_params : (List<T.Token>, List<C.ConcreteNode>) -> List<A.Pattern>
project_fn_params (tokens, nodes) = reverse(project_fn_params_acc((tokens, nodes, Nil)))

project_fn_params_acc : (List<T.Token>, List<C.ConcreteNode>, List<A.Pattern>) -> List<A.Pattern>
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

pub project_block : (List<T.Token>, C.ConcreteNode) -> A.Expr
project_block (tokens, node) = {
    let C.ConcreteNode(_, elems) = node
    let nodes = U.child_nodes(elems)
    let sp = U.node_span((tokens, node))
    let items = project_block_items((tokens, nodes))
    let result_expr = project_last_expr((tokens, filter_expr_nodes(nodes), sp))
    A.ExprBlock(items, result_expr, sp)
}

project_last_expr : (List<T.Token>, List<C.ConcreteNode>, ByteSpan) -> A.Expr
project_last_expr (tokens, nodes, sp) = match reverse(nodes) {
    Cons(last, _) => project_expr((tokens, last))
    Nil => A.ExprUnit(sp)
}

project_block_items : (List<T.Token>, List<C.ConcreteNode>) -> List<A.BlockItem>
project_block_items (tokens, nodes) = reverse(project_block_items_acc((tokens, nodes, Nil)))

project_block_items_acc : (List<T.Token>, List<C.ConcreteNode>, List<A.BlockItem>) -> List<A.BlockItem>
project_block_items_acc (tokens, nodes, acc) = match nodes {
    Nil => acc
    Cons(n, rest) => match project_block_item_opt((tokens, n)) {
        Some(item) => project_block_items_acc((tokens, rest, Cons(item, acc)))
        None => project_block_items_acc((tokens, rest, acc))
    }
}

project_block_item_opt : (List<T.Token>, C.ConcreteNode) -> Option<A.BlockItem>
project_block_item_opt (tokens, node) = {
    let C.ConcreteNode(kind, _) = node
    let k = C.node_kind_name(kind)
    match S.equal((k, "LocalBinding")) {
        true => Some(project_local_binding((tokens, node)))
        false => project_block_item_opt_1((tokens, node, k))
    }
}

project_block_item_opt_1 : (List<T.Token>, C.ConcreteNode, String) -> Option<A.BlockItem>
project_block_item_opt_1 (tokens, node, k) = match S.equal((k, "RecursiveBindingGroup")) {
    true => Some(project_rec_group((tokens, node)))
    false => match S.equal((k, "NewtypeDeclaration")) {
        true => Some(project_local_newtype((tokens, node)))
        false => project_block_item_opt_2((tokens, node, k))
    }
}

project_block_item_opt_2 : (List<T.Token>, C.ConcreteNode, String) -> Option<A.BlockItem>
project_block_item_opt_2 (tokens, node, k) = match S.equal((k, "LexicalEvidenceDeclaration")) {
    true => Some(project_lexical_evidence((tokens, node)))
    false => match S.equal((k, "BlockAssumption")) {
        true => Some(project_block_assumption((tokens, node)))
        false => None
    }
}

project_local_binding : (List<T.Token>, C.ConcreteNode) -> A.BlockItem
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

project_rec_group : (List<T.Token>, C.ConcreteNode) -> A.BlockItem
project_rec_group (tokens, node) = {
    let C.ConcreteNode(_, elems) = node
    let sp = U.node_span((tokens, node))
    let members = project_rec_members((tokens, U.filter_child_kind((U.child_nodes(elems), "RecursiveBindingMember"))))
    A.BlockLetRec(members, sp)
}

project_rec_members : (List<T.Token>, List<C.ConcreteNode>) -> List<A.RecBinding>
project_rec_members (tokens, nodes) = reverse(project_rec_members_acc((tokens, nodes, Nil)))

project_rec_members_acc : (List<T.Token>, List<C.ConcreteNode>, List<A.RecBinding>) -> List<A.RecBinding>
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

project_local_newtype : (List<T.Token>, C.ConcreteNode) -> A.BlockItem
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

project_lexical_evidence : (List<T.Token>, C.ConcreteNode) -> A.BlockItem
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

project_block_assumption : (List<T.Token>, C.ConcreteNode) -> A.BlockItem
project_block_assumption (tokens, node) = {
    let C.ConcreteNode(_, elems) = node
    let sp = U.node_span((tokens, node))
    A.BlockAssume(project_first_prop((tokens, U.child_nodes(elems), sp)), sp)
}

project_match_expr : (List<T.Token>, C.ConcreteNode) -> A.Expr
project_match_expr (tokens, node) = {
    let C.ConcreteNode(_, elems) = node
    let nodes = U.child_nodes(elems)
    let sp = U.node_span((tokens, node))
    let scrutinee = project_first_expr((tokens, nodes, sp))
    let arms = project_match_arms((tokens, U.filter_child_kind((nodes, "MatchArm"))))
    A.ExprMatch(scrutinee, arms, sp)
}

project_match_arms : (List<T.Token>, List<C.ConcreteNode>) -> List<A.MatchArm>
project_match_arms (tokens, nodes) = reverse(project_match_arms_acc((tokens, nodes, Nil)))

project_match_arms_acc : (List<T.Token>, List<C.ConcreteNode>, List<A.MatchArm>) -> List<A.MatchArm>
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

project_scope_expr : (List<T.Token>, C.ConcreteNode) -> A.Expr
project_scope_expr (tokens, node) = {
    let C.ConcreteNode(_, elems) = node
    let nodes = U.child_nodes(elems)
    let sp = U.node_span((tokens, node))
    let scope_name = U.first_spanned((U.collect_upper_tokens((tokens, U.child_tokens(elems))), sp))
    let body = project_first_expr((tokens, nodes, sp))
    A.ExprScope(scope_name, body, sp)
}

project_effect_request : (List<T.Token>, C.ConcreteNode) -> A.Expr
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

project_effect_handler : (List<T.Token>, C.ConcreteNode) -> A.Expr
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

has_word_in_tokens : (List<T.Token>, List<Int>, String) -> Bool
has_word_in_tokens (tokens, idxs, word) = match idxs {
    Nil => false
    Cons(i, rest) => match U.token_is_word((tokens, i, word)) {
        true => true
        false => has_word_in_tokens((tokens, rest, word))
    }
}

project_handler_effect_instances : (List<T.Token>, List<C.ConcreteNode>) -> List<A.EffectInstance>
project_handler_effect_instances (tokens, nodes) = reverse(project_handler_effect_instances_acc((tokens, nodes, Nil)))

project_handler_effect_instances_acc : (List<T.Token>, List<C.ConcreteNode>, List<A.EffectInstance>) -> List<A.EffectInstance>
project_handler_effect_instances_acc (tokens, nodes, acc) = match nodes {
    Nil => acc
    Cons(n, rest) => project_handler_effect_instances_acc((tokens, rest, Cons(PT.project_effect_instance((tokens, n)), acc)))
}

project_handler_matches : (List<T.Token>, List<C.ConcreteNode>) -> List<A.EffectMatchPred>
project_handler_matches (tokens, nodes) = reverse(project_handler_matches_acc((tokens, nodes, Nil)))

project_handler_matches_acc : (List<T.Token>, List<C.ConcreteNode>, List<A.EffectMatchPred>) -> List<A.EffectMatchPred>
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

project_expr_syntax_invocation : (List<T.Token>, C.ConcreteNode) -> A.Expr
project_expr_syntax_invocation (tokens, node) = {
    let C.ConcreteNode(_, elems) = node
    let sp = U.node_span((tokens, node))
    let head = U.first_spanned((U.collect_name_tokens((tokens, U.child_tokens(elems))), sp))
    let args = project_syntax_args((tokens, U.filter_child_kind((U.child_nodes(elems), "SyntaxArgument"))))
    A.ExprSyntaxInvocation(head, args, sp)
}

pub project_syntax_args : (List<T.Token>, List<C.ConcreteNode>) -> List<A.SyntaxArg>
project_syntax_args (tokens, nodes) = reverse(project_syntax_args_acc((tokens, nodes, Nil)))

project_syntax_args_acc : (List<T.Token>, List<C.ConcreteNode>, List<A.SyntaxArg>) -> List<A.SyntaxArg>
project_syntax_args_acc (tokens, nodes, acc) = match nodes {
    Nil => acc
    Cons(n, rest) => project_syntax_args_acc((tokens, rest, Cons(project_syntax_arg((tokens, n)), acc)))
}

project_syntax_arg : (List<T.Token>, C.ConcreteNode) -> A.SyntaxArg
project_syntax_arg (tokens, node) = {
    let C.ConcreteNode(_, elems) = node
    let nodes = U.child_nodes(elems)
    let sp = U.node_span((tokens, node))
    match U.find_child_kind((nodes, "Type")) {
        Some(tn) => A.SyntaxArgType(PT.project_type((tokens, tn)), sp)
        None => project_syntax_arg_rest((tokens, node, nodes, sp))
    }
}

project_syntax_arg_rest : (List<T.Token>, C.ConcreteNode, List<C.ConcreteNode>, ByteSpan) -> A.SyntaxArg
project_syntax_arg_rest (tokens, node, nodes, sp) = match U.find_child_kind((nodes, "Pattern")) {
    Some(pn) => A.SyntaxArgPattern(PT.project_pattern((tokens, pn)), sp)
    None => match find_first_expr_node(nodes) {
        Some(en) => A.SyntaxArgExpr(project_expr((tokens, en)), sp)
        None => A.SyntaxArgTokens(U.collect_all_surface_tokens((tokens, node)), sp)
    }
}

pub project_equations : (List<T.Token>, List<C.ConcreteNode>) -> List<A.Equation>
project_equations (tokens, nodes) = reverse(project_equations_acc((tokens, nodes, Nil)))

project_equations_acc : (List<T.Token>, List<C.ConcreteNode>, List<A.Equation>) -> List<A.Equation>
project_equations_acc (tokens, nodes, acc) = match nodes {
    Nil => acc
    Cons(n, rest) => project_equations_acc((tokens, rest, Cons(project_equation((tokens, n)), acc)))
}

project_equation : (List<T.Token>, C.ConcreteNode) -> A.Equation
project_equation (tokens, node) = {
    let C.ConcreteNode(_, elems) = node
    let nodes = U.child_nodes(elems)
    let sp = U.node_span((tokens, node))
    let name = U.project_binder_child((tokens, nodes, sp))
    let pats = PT.project_patterns((tokens, U.filter_child_kind((nodes, "Pattern"))))
    let body = project_first_expr((tokens, nodes, sp))
    A.Equation(name, pats, body, sp)
}

pub project_contract : (List<T.Token>, List<C.ConcreteNode>) -> A.Contract
project_contract (tokens, nodes) = {
    let req = match U.find_child_kind((nodes, "RequiresClause")) {
        Some(rn) => Some(project_clause_prop((tokens, rn)))
        None => None
    }
    let ens = match U.find_child_kind((nodes, "EnsuresClause")) {
        Some(en) => Some(project_clause_prop((tokens, en)))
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

project_fixed_slots : (List<T.Token>, List<C.ConcreteNode>) -> List<A.FixedEffectSlot>
project_fixed_slots (tokens, nodes) = reverse(project_fixed_slots_acc((tokens, nodes, Nil)))

project_fixed_slots_acc : (List<T.Token>, List<C.ConcreteNode>, List<A.FixedEffectSlot>) -> List<A.FixedEffectSlot>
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

project_clause_prop : (List<T.Token>, C.ConcreteNode) -> A.Proposition
project_clause_prop (tokens, node) = {
    let C.ConcreteNode(_, elems) = node
    project_first_prop((tokens, U.child_nodes(elems), U.node_span((tokens, node))))
}

pub project_first_prop : (List<T.Token>, List<C.ConcreteNode>, ByteSpan) -> A.Proposition
project_first_prop (tokens, nodes, sp) = match find_first_prop_node(nodes) {
    Some(pn) => project_prop((tokens, pn))
    None => A.PropAtom(A.ExprBool(true, sp), sp)
}

project_prop : (List<T.Token>, C.ConcreteNode) -> A.Proposition
project_prop (tokens, node) = {
    let C.ConcreteNode(kind, elems) = node
    let k = C.node_kind_name(kind)
    let nodes = U.child_nodes(elems)
    let sp = U.node_span((tokens, node))
    match S.equal((k, "PropositionAtom")) {
        true => A.PropAtom(project_first_expr((tokens, nodes, sp)), sp)
        false => project_prop_1((tokens, k, nodes, sp))
    }
}

project_prop_1 : (List<T.Token>, String, List<C.ConcreteNode>, ByteSpan) -> A.Proposition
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

project_prop_2 : (List<T.Token>, String, List<C.ConcreteNode>, ByteSpan) -> A.Proposition
project_prop_2 (tokens, k, nodes, sp) = match S.equal((k, "PropositionForall")) {
    true => A.PropForall(PT.project_typed_binders((tokens, U.filter_child_kind((nodes, "TypedBinder")))), project_first_prop((tokens, nodes, sp)), sp)
    false => match S.equal((k, "PropositionMatch")) {
        true => A.PropMatch(project_first_expr((tokens, nodes, sp)), project_prop_arms((tokens, U.filter_child_kind((nodes, "PropositionArm")))), sp)
        false => project_binary_prop((tokens, k, filter_prop_nodes(nodes), sp))
    }
}

project_binary_prop : (List<T.Token>, String, List<C.ConcreteNode>, ByteSpan) -> A.Proposition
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

project_prop_arms : (List<T.Token>, List<C.ConcreteNode>) -> List<A.PropArm>
project_prop_arms (tokens, nodes) = reverse(project_prop_arms_acc((tokens, nodes, Nil)))

project_prop_arms_acc : (List<T.Token>, List<C.ConcreteNode>, List<A.PropArm>) -> List<A.PropArm>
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

pub project_law_instance : (List<T.Token>, C.ConcreteNode) -> A.LawInstance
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
