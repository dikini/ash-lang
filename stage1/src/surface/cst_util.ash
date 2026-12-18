//! Concrete syntax tree traversal, span, token, and recovery-scan helpers.
import @builtin.integer as I
import @builtin.string as S
import @std.core.option (Option, None, Some)
import @std.core.ord (sub_int)
import @std.data.list (List, Nil, Cons, reverse)
import @stage1.source (ByteSpan)
import @stage1.lex.token as T
import @stage1.parse.cst as C
import @stage1.surface.ast as A

/// Returns the first recovery artifact found anywhere in `node`, if any.
pub scan_recovery_node : (List<T.Token>, C.ConcreteNode) -> Option<(String, ByteSpan)>
scan_recovery_node (tokens, node) = {
    let C.ConcreteNode(kind, elements) = node
    match S.equal((C.node_kind_name(kind), "Error")) {
        true => Some(("cst.error-node", node_span((tokens, node))))
        false => scan_recovery_elements((tokens, elements))
    }
}

scan_recovery_elements : (List<T.Token>, List<C.ConcreteElement>) -> Option<(String, ByteSpan)>
scan_recovery_elements (tokens, elements) = match elements {
    Nil => None
    Cons(elem, rest) => match scan_recovery_element((tokens, elem)) {
        Some(failure) => Some(failure)
        None => scan_recovery_elements((tokens, rest))
    }
}

scan_recovery_element : (List<T.Token>, C.ConcreteElement) -> Option<(String, ByteSpan)>
scan_recovery_element (tokens, elem) = match elem {
    C.Node(child) => scan_recovery_node((tokens, child))
    C.TokenIndex(_) => None
    C.Missing(expected, sp) => Some((C.expected_name(expected), sp))
    C.ErrorElement(reason) => Some((reason, ByteSpan(0, 0)))
}

pub token_at : (List<T.Token>, Int) -> Option<T.Token>
token_at (tokens, idx) = match tokens {
    Nil => None
    Cons(tok, rest) => match I.equal((idx, 0)) {
        true => Some(tok)
        false => token_at((rest, sub_int((idx, 1))))
    }
}

pub token_kind_at : (List<T.Token>, Int) -> T.TokenKind
token_kind_at (tokens, idx) = match token_at((tokens, idx)) {
    Some(tok) => {
        let (kind, _) = T.token_parts(tok)
        kind
    }
    None => T.EndOfFile
}

pub token_span_at : (List<T.Token>, Int) -> ByteSpan
token_span_at (tokens, idx) = match token_at((tokens, idx)) {
    Some(tok) => {
        let (_, sp) = T.token_parts(tok)
        sp
    }
    None => ByteSpan(0, 0)
}

pub span_merge : (ByteSpan, ByteSpan) -> ByteSpan
span_merge (a, b) = {
    let ByteSpan(start, _) = a
    let ByteSpan(_, end) = b
    match I.split_base256(sub_int((end, start))) {
        I.Negative => a
        I.Parts(_) => ByteSpan(start, end)
    }
}

pub node_span : (List<T.Token>, C.ConcreteNode) -> ByteSpan
node_span (tokens, node) = {
    let C.ConcreteNode(_, elems) = node
    match first_span((tokens, elems)) {
        None => ByteSpan(0, 0)
        Some(first) => match last_span((tokens, elems)) {
            None => first
            Some(last) => span_merge((first, last))
        }
    }
}

first_span : (List<T.Token>, List<C.ConcreteElement>) -> Option<ByteSpan>
first_span (tokens, elems) = match elems {
    Nil => None
    Cons(elem, rest) => match elem_first_span((tokens, elem)) {
        Some(sp) => Some(sp)
        None => first_span((tokens, rest))
    }
}

elem_first_span : (List<T.Token>, C.ConcreteElement) -> Option<ByteSpan>
elem_first_span (tokens, elem) = match elem {
    C.TokenIndex(i) => Some(token_span_at((tokens, i)))
    C.Node(n) => {
        let C.ConcreteNode(_, children) = n
        first_span((tokens, children))
    }
    C.Missing(_, sp) => Some(sp)
    C.ErrorElement(_) => None
}

last_span : (List<T.Token>, List<C.ConcreteElement>) -> Option<ByteSpan>
last_span (tokens, elems) = last_span_acc((tokens, elems, None))

last_span_acc : (List<T.Token>, List<C.ConcreteElement>, Option<ByteSpan>) -> Option<ByteSpan>
last_span_acc (tokens, elems, acc) = match elems {
    Nil => acc
    Cons(elem, rest) => {
        let next = match elem_last_span((tokens, elem)) {
            Some(sp) => Some(sp)
            None => acc
        }
        last_span_acc((tokens, rest, next))
    }
}

elem_last_span : (List<T.Token>, C.ConcreteElement) -> Option<ByteSpan>
elem_last_span (tokens, elem) = match elem {
    C.TokenIndex(i) => Some(token_span_at((tokens, i)))
    C.Node(n) => {
        let C.ConcreteNode(_, children) = n
        last_span((tokens, children))
    }
    C.Missing(_, sp) => Some(sp)
    C.ErrorElement(_) => None
}

pub node_kind_is : (C.ConcreteNode, String) -> Bool
node_kind_is (node, expected) = {
    let C.ConcreteNode(kind, _) = node
    S.equal((C.node_kind_name(kind), expected))
}

pub token_is_tag : (List<T.Token>, Int, String) -> Bool
token_is_tag (tokens, idx, expected) = {
    let (tag, _) = T.kind_tag_and_payload(token_kind_at((tokens, idx)))
    S.equal((tag, expected))
}

pub token_is_word : (List<T.Token>, Int, String) -> Bool
token_is_word (tokens, idx, expected) = {
    let (tag, payload) = T.kind_tag_and_payload(token_kind_at((tokens, idx)))
    match S.equal((tag, "Identifier")) {
        true => match payload {
            Some(w) => S.equal((w, expected))
            None => false
        }
        false => false
    }
}

pub token_text : (List<T.Token>, Int) -> Option<String>
token_text (tokens, idx) = {
    let (tag, payload) = T.kind_tag_and_payload(token_kind_at((tokens, idx)))
    match S.equal((tag, "Identifier")) {
        true => payload
        false => match S.equal((tag, "UpperIdentifier")) {
            true => payload
            false => token_text_kw(tag)
        }
    }
}

token_text_kw : String -> Option<String>
token_text_kw tag = match S.equal((tag, "With")) {
    true => Some("with")
    false => match S.equal((tag, "SyntaxKeyword")) {
        true => Some("syntax")
        false => None
    }
}

pub opt_str : Option<String> -> String
opt_str opt = match opt {
    Some(s) => s
    None => ""
}

pub child_nodes : List<C.ConcreteElement> -> List<C.ConcreteNode>
child_nodes elems = reverse(child_nodes_acc((elems, Nil)))

child_nodes_acc : (List<C.ConcreteElement>, List<C.ConcreteNode>) -> List<C.ConcreteNode>
child_nodes_acc (elems, acc) = match elems {
    Nil => acc
    Cons(elem, rest) => match elem {
        C.Node(n) => child_nodes_acc((rest, Cons(n, acc)))
        _ => child_nodes_acc((rest, acc))
    }
}

pub child_tokens : List<C.ConcreteElement> -> List<Int>
child_tokens elems = reverse(child_tokens_acc((elems, Nil)))

child_tokens_acc : (List<C.ConcreteElement>, List<Int>) -> List<Int>
child_tokens_acc (elems, acc) = match elems {
    Nil => acc
    Cons(elem, rest) => match elem {
        C.TokenIndex(i) => child_tokens_acc((rest, Cons(i, acc)))
        _ => child_tokens_acc((rest, acc))
    }
}

pub has_token_tag : (List<T.Token>, List<Int>, String) -> Bool
has_token_tag (tokens, idxs, expected) = match idxs {
    Nil => false
    Cons(i, rest) => match token_is_tag((tokens, i, expected)) {
        true => true
        false => has_token_tag((tokens, rest, expected))
    }
}

pub find_child_kind : (List<C.ConcreteNode>, String) -> Option<C.ConcreteNode>
find_child_kind (nodes, expected) = match nodes {
    Nil => None
    Cons(n, rest) => match node_kind_is((n, expected)) {
        true => Some(n)
        false => find_child_kind((rest, expected))
    }
}

pub filter_child_kind : (List<C.ConcreteNode>, String) -> List<C.ConcreteNode>
filter_child_kind (nodes, expected) = reverse(filter_child_kind_acc((nodes, expected, Nil)))

filter_child_kind_acc : (List<C.ConcreteNode>, String, List<C.ConcreteNode>) -> List<C.ConcreteNode>
filter_child_kind_acc (nodes, expected, acc) = match nodes {
    Nil => acc
    Cons(n, rest) => match node_kind_is((n, expected)) {
        true => filter_child_kind_acc((rest, expected, Cons(n, acc)))
        false => filter_child_kind_acc((rest, expected, acc))
    }
}

pub collect_name_tokens : (List<T.Token>, List<Int>) -> List<A.SpannedName>
collect_name_tokens (tokens, idxs) = reverse(collect_name_tokens_acc((tokens, idxs, Nil)))

collect_name_tokens_acc : (List<T.Token>, List<Int>, List<A.SpannedName>) -> List<A.SpannedName>
collect_name_tokens_acc (tokens, idxs, acc) = match idxs {
    Nil => acc
    Cons(i, rest) => match token_text((tokens, i)) {
        Some(w) => collect_name_tokens_acc((tokens, rest, Cons(token_name((tokens, i, w)), acc)))
        None => collect_name_tokens_acc((tokens, rest, acc))
    }
}

pub collect_upper_tokens : (List<T.Token>, List<Int>) -> List<A.SpannedName>
collect_upper_tokens (tokens, idxs) = reverse(collect_upper_tokens_acc((tokens, idxs, Nil)))

collect_upper_tokens_acc : (List<T.Token>, List<Int>, List<A.SpannedName>) -> List<A.SpannedName>
collect_upper_tokens_acc (tokens, idxs, acc) = match idxs {
    Nil => acc
    Cons(i, rest) => {
        let (tag, payload) = T.kind_tag_and_payload(token_kind_at((tokens, i)))
        match S.equal((tag, "UpperIdentifier")) {
            true => collect_upper_tokens_acc((tokens, rest, cons_payload_name((tokens, i, payload, acc))))
            false => collect_upper_tokens_acc((tokens, rest, acc))
        }
    }
}

pub collect_lower_tokens : (List<T.Token>, List<Int>) -> List<A.SpannedName>
collect_lower_tokens (tokens, idxs) = reverse(collect_lower_tokens_acc((tokens, idxs, Nil)))

collect_lower_tokens_acc : (List<T.Token>, List<Int>, List<A.SpannedName>) -> List<A.SpannedName>
collect_lower_tokens_acc (tokens, idxs, acc) = match idxs {
    Nil => acc
    Cons(i, rest) => {
        let (tag, payload) = T.kind_tag_and_payload(token_kind_at((tokens, i)))
        match S.equal((tag, "Identifier")) {
            true => collect_lower_tokens_acc((tokens, rest, cons_payload_name((tokens, i, payload, acc))))
            false => collect_lower_tokens_acc((tokens, rest, acc))
        }
    }
}

cons_payload_name : (List<T.Token>, Int, Option<String>, List<A.SpannedName>) -> List<A.SpannedName>
cons_payload_name (tokens, i, payload, acc) = match payload {
    Some(w) => Cons(token_name((tokens, i, w)), acc)
    None => acc
}

pub first_spanned : (List<A.SpannedName>, ByteSpan) -> A.SpannedName
first_spanned (names, fallback) = match names {
    Cons(n, _) => n
    Nil => A.SpannedName("", fallback, A.SourceContext)
}

pub second_spanned : (List<A.SpannedName>, ByteSpan) -> A.SpannedName
second_spanned (names, fallback) = match names {
    Cons(_, rest) => first_spanned((rest, fallback))
    Nil => A.SpannedName("", fallback, A.SourceContext)
}

pub optional_second_spanned : List<A.SpannedName> -> Option<A.SpannedName>
optional_second_spanned names = match names {
    Cons(_, rest) => match rest {
        Cons(second, _) => Some(second)
        Nil => None
    }
    Nil => None
}

pub tail_spanned : List<A.SpannedName> -> List<A.SpannedName>
tail_spanned names = match names {
    Cons(_, rest) => rest
    Nil => Nil
}

pub last_lower_spanned : (List<T.Token>, List<Int>, ByteSpan) -> A.SpannedName
last_lower_spanned (tokens, idxs, fallback) = last_spanned_acc((collect_lower_tokens((tokens, idxs)), A.SpannedName("", fallback, A.SourceContext)))

last_spanned_acc : (List<A.SpannedName>, A.SpannedName) -> A.SpannedName
last_spanned_acc (names, acc) = match names {
    Nil => acc
    Cons(n, rest) => last_spanned_acc((rest, n))
}

pub project_qualified_name : (List<T.Token>, C.ConcreteNode) -> A.NameRef
project_qualified_name (tokens, node) = {
    let C.ConcreteNode(_, elems) = node
    let sp = node_span((tokens, node))
    let names = collect_name_tokens((tokens, child_tokens(elems)))
    A.Qualified(first_spanned((names, sp)), second_spanned((names, sp)), sp)
}

pub project_upper_ref : (List<T.Token>, List<C.ConcreteNode>, List<Int>, ByteSpan) -> A.NameRef
project_upper_ref (tokens, nodes, idxs, sp) = match find_child_kind((nodes, "QualifiedName")) {
    Some(qn) => project_qualified_name((tokens, qn))
    None => A.Unqualified(first_spanned((collect_upper_tokens((tokens, idxs)), sp)))
}

pub project_binder_child : (List<T.Token>, List<C.ConcreteNode>, ByteSpan) -> A.SpannedName
project_binder_child (tokens, nodes, sp) = match find_child_kind((nodes, "Binder")) {
    Some(b) => project_binder_node((tokens, b))
    None => A.SpannedName("", sp, A.SourceContext)
}

pub project_binder_node : (List<T.Token>, C.ConcreteNode) -> A.SpannedName
project_binder_node (tokens, node) = {
    let C.ConcreteNode(_, elems) = node
    let sp = node_span((tokens, node))
    first_spanned((collect_name_tokens((tokens, child_tokens(elems))), sp))
}

pub find_infix_op : (List<T.Token>, List<Int>) -> A.InfixOp
find_infix_op (tokens, idxs) = match idxs {
    Nil => A.OpAdd
    Cons(i, rest) => match token_to_infix_op(token_kind_at((tokens, i))) {
        Some(op) => op
        None => find_infix_op((tokens, rest))
    }
}

pub infix_context : (List<T.Token>, List<Int>) -> A.SyntaxContext
infix_context (tokens, idxs) = match idxs {
    Nil => A.SourceContext
    Cons(i, rest) => match token_to_infix_op(token_kind_at((tokens, i))) {
        Some(_) => token_context_at((tokens, i))
        None => infix_context((tokens, rest))
    }
}

pub token_to_infix_op : T.TokenKind -> Option<A.InfixOp>
token_to_infix_op kind = {
    let (tag, _) = T.kind_tag_and_payload(kind)
    match S.equal((tag, "Plus")) {
        true => Some(A.OpAdd)
        false => match S.equal((tag, "Star")) {
            true => Some(A.OpMul)
            false => token_to_infix_op_1(tag)
        }
    }
}

token_to_infix_op_1 : String -> Option<A.InfixOp>
token_to_infix_op_1 tag = match S.equal((tag, "Slash")) {
    true => Some(A.OpDiv)
    false => match S.equal((tag, "EqualEqual")) {
        true => Some(A.OpEq)
        false => token_to_infix_op_2(tag)
    }
}

token_to_infix_op_2 : String -> Option<A.InfixOp>
token_to_infix_op_2 tag = match S.equal((tag, "TripleBang")) {
    true => Some(A.OpTripleBang)
    false => match S.equal((tag, "PipeForward")) {
        true => Some(A.OpPipeForward)
        false => None
    }
}

pub collect_all_surface_tokens : (List<T.Token>, C.ConcreteNode) -> List<A.SurfaceToken>
collect_all_surface_tokens (tokens, node) = reverse(collect_node_surface_tokens_acc((tokens, node, Nil)))

collect_node_surface_tokens_acc : (List<T.Token>, C.ConcreteNode, List<A.SurfaceToken>) -> List<A.SurfaceToken>
collect_node_surface_tokens_acc (tokens, node, acc) = {
    let C.ConcreteNode(_, elems) = node
    collect_elems_surface_tokens_acc((tokens, elems, acc))
}

collect_elems_surface_tokens_acc : (List<T.Token>, List<C.ConcreteElement>, List<A.SurfaceToken>) -> List<A.SurfaceToken>
collect_elems_surface_tokens_acc (tokens, elems, acc) = match elems {
    Nil => acc
    Cons(elem, rest) => match elem {
        C.TokenIndex(i) => {
            let (kind, span, context) = token_view_at((tokens, i))
            let st = A.SurfaceToken(kind, span, context)
            collect_elems_surface_tokens_acc((tokens, rest, Cons(st, acc)))
        }
        C.Node(n) => collect_elems_surface_tokens_acc((tokens, rest, collect_node_surface_tokens_acc((tokens, n, acc))))
        _ => collect_elems_surface_tokens_acc((tokens, rest, acc))
    }
}

pub first_string_token : (List<T.Token>, List<Int>) -> String
first_string_token (tokens, idxs) = match idxs {
    Nil => ""
    Cons(i, rest) => {
        let (tag, payload) = T.kind_tag_and_payload(token_kind_at((tokens, i)))
        match S.equal((tag, "StringLiteral")) {
            true => opt_str(payload)
            false => first_string_token((tokens, rest))
        }
    }
}


pub usage_qualifier_span : (List<T.Token>, List<Int>) -> Option<ByteSpan>
usage_qualifier_span (tokens, indices) = match indices {
    Nil => None
    Cons(i, rest) => match token_is_word((tokens, i, "affine")) {
        true => Some(token_span_at((tokens, i)))
        false => match token_is_word((tokens, i, "linear")) {
            true => Some(token_span_at((tokens, i)))
            false => usage_qualifier_span((tokens, rest))
        }
    }
}

pub token_view_at : (List<T.Token>, Int) -> (T.TokenKind, ByteSpan, A.SyntaxContext)
token_view_at pair = match token_at(pair) {
    Some(tok) => {
        let (kind, span) = T.token_parts(tok)
        (kind, span, token_context(tok))
    }
    None => (T.EndOfFile, ByteSpan(0, 0), A.SourceContext)
}

token_context : T.Token -> A.SyntaxContext
token_context tok = match T.token_context(tok) {
    T.PlainContext => A.SourceContext
    T.CallerTokenContext(origin) => A.CallerContext(origin)
    T.DefinitionTokenContext(m, expansion, origin) => A.DefinitionContext(m, expansion, origin)
    T.FreshTokenContext(id, origin) => A.FreshContext(id, origin)
}

pub token_context_at : (List<T.Token>, Int) -> A.SyntaxContext
token_context_at pair = match token_at(pair) {
    Some(tok) => token_context(tok)
    None => A.SourceContext
}

pub token_name : (List<T.Token>, Int, String) -> A.SpannedName
token_name (tokens, i, text) = {
    let (_, span, context) = token_view_at((tokens, i))
    A.SpannedName(text, span, context)
}

pub fragment_root : C.Parsed -> Option<(List<T.Token>, C.ConcreteNode)>
fragment_root parsed = match parsed {
    C.Parsed(tokens, Nil, Nil, None, Some(root)) => match scan_recovery_node((tokens, root)) {
        None => Some((tokens, root))
        Some(_) => None
    }
    _ => None
}
