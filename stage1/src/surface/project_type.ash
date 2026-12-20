//! CST projection for kinds, type parameters, types, effect rows, and patterns.
import @builtin.string as S
import @std.core.option (Option, None, Some)
import @std.data.list (List, Nil, Cons, reverse)
import @stage1.source (ByteSpan)
import @stage1.lex.token as T
import @stage1.parse.cst as C
import @stage1.surface.ast as A
import @stage1.surface.cst_util as U

pub project_type_params_opt : (U.TokenTable, List<C.ConcreteNode>) -> (List<A.TypeParam>, Bool)
project_type_params_opt (tokens, nodes) = match U.find_child_kind((nodes, "TypeParameters")) {
    None => (Nil, false)
    Some(tp_node) => {
        let C.ConcreteNode(_, elems) = tp_node
        (project_type_params((tokens, U.filter_child_kind((U.child_nodes(elems), "TypeParameter")))), true)
    }
}

project_type_params : (U.TokenTable, List<C.ConcreteNode>) -> List<A.TypeParam>
project_type_params (tokens, nodes) = reverse(project_type_params_acc((tokens, nodes, Nil)))

project_type_params_acc : (U.TokenTable, List<C.ConcreteNode>, List<A.TypeParam>) -> List<A.TypeParam>
project_type_params_acc (tokens, nodes, acc) = match nodes {
    Nil => acc
    Cons(n, rest) => project_type_params_acc((tokens, rest, Cons(project_type_param((tokens, n)), acc)))
}

project_type_param : (U.TokenTable, C.ConcreteNode) -> A.TypeParam
project_type_param (tokens, node) = {
    let C.ConcreteNode(_, elems) = node
    let sp = U.node_span((tokens, node))
    let name = U.first_spanned((U.collect_upper_tokens((tokens, U.child_tokens(elems))), sp))
    let kind_opt = match U.find_child_kind((U.child_nodes(elems), "Kind")) {
        Some(kn) => Some(project_kind((tokens, kn)))
        None => None
    }
    A.TypeParam(name, kind_opt, sp)
}

pub project_kind : (U.TokenTable, C.ConcreteNode) -> A.KindExpr
project_kind (tokens, node) = {
    let C.ConcreteNode(_, elems) = node
    let sp = U.node_span((tokens, node))
    let nodes = U.child_nodes(elems)
    let idxs = U.child_tokens(elems)
    match U.has_token_tag((tokens, idxs, "Arrow")) {
        true => project_kind_arrow((tokens, elems, sp))
        false => project_kind_non_arrow((tokens, nodes, idxs, sp))
    }
}

project_kind_non_arrow : (U.TokenTable, List<C.ConcreteNode>, List<Int>, ByteSpan) -> A.KindExpr
project_kind_non_arrow (tokens, nodes, idxs, sp) = match U.find_child_kind((nodes, "ParenthesizedKind")) {
    Some(pk) => project_paren_kind((tokens, pk, sp))
    None => project_kind_atom((tokens, idxs, sp))
}

project_paren_kind : (U.TokenTable, C.ConcreteNode, ByteSpan) -> A.KindExpr
project_paren_kind (tokens, pk, sp) = {
    let C.ConcreteNode(_, pk_elems) = pk
    match U.find_child_kind((U.child_nodes(pk_elems), "Kind")) {
        Some(inner) => project_kind((tokens, inner))
        None => A.KindType(sp)
    }
}

project_kind_arrow : (U.TokenTable, List<C.ConcreteElement>, ByteSpan) -> A.KindExpr
project_kind_arrow (tokens, elems, sp) = {
    let nodes = U.child_nodes(elems)
    let left = project_kind_non_arrow((tokens, nodes, U.child_tokens(elems), sp))
    let right = match U.find_child_kind((nodes, "Kind")) {
        Some(rk) => project_kind((tokens, rk))
        None => A.KindType(sp)
    }
    A.KindArrow(left, right, sp)
}

project_kind_atom : (U.TokenTable, List<Int>, ByteSpan) -> A.KindExpr
project_kind_atom (tokens, idxs, sp) = match U.collect_upper_tokens((tokens, idxs)) {
    Nil => A.KindType(sp)
    Cons(n, _) => classify_kind_name(n)
}

classify_kind_name : A.SpannedName -> A.KindExpr
classify_kind_name n = {
    let A.SpannedName(w, nsp, _) = n
    match S.equal((w, "Type")) {
        true => A.KindType(nsp)
        false => classify_kind_name_rest((w, n, nsp))
    }
}

classify_kind_name_rest : (String, A.SpannedName, ByteSpan) -> A.KindExpr
classify_kind_name_rest (w, n, nsp) = match S.equal((w, "EffectRow")) {
    true => A.KindEffectRow(nsp)
    false => match S.equal((w, "Scope")) {
        true => A.KindScope(nsp)
        false => A.KindNamed(n)
    }
}

pub project_where_clause : (U.TokenTable, List<C.ConcreteNode>) -> List<A.InterfaceApp>
project_where_clause (tokens, nodes) = match U.find_child_kind((nodes, "WhereClause")) {
    None => Nil
    Some(wc) => {
        let C.ConcreteNode(_, elems) = wc
        project_interface_apps((tokens, U.filter_child_kind((U.child_nodes(elems), "InterfaceApplication"))))
    }
}

pub project_interface_apps : (U.TokenTable, List<C.ConcreteNode>) -> List<A.InterfaceApp>
project_interface_apps (tokens, nodes) = reverse(project_interface_apps_acc((tokens, nodes, Nil)))

project_interface_apps_acc : (U.TokenTable, List<C.ConcreteNode>, List<A.InterfaceApp>) -> List<A.InterfaceApp>
project_interface_apps_acc (tokens, nodes, acc) = match nodes {
    Nil => acc
    Cons(n, rest) => project_interface_apps_acc((tokens, rest, Cons(project_interface_app((tokens, n)), acc)))
}

pub project_interface_app : (U.TokenTable, C.ConcreteNode) -> A.InterfaceApp
project_interface_app (tokens, node) = {
    let C.ConcreteNode(_, elems) = node
    let nodes = U.child_nodes(elems)
    let idxs = U.child_tokens(elems)
    let sp = U.node_span((tokens, node))
    let target = U.project_upper_ref((tokens, nodes, idxs, sp))
    let args = project_types((tokens, U.filter_child_kind((nodes, "Type"))))
    A.InterfaceApp(target, args, sp)
}

pub project_types : (U.TokenTable, List<C.ConcreteNode>) -> List<A.TypeExpr>
project_types (tokens, nodes) = reverse(project_types_acc((tokens, nodes, Nil)))

project_types_acc : (U.TokenTable, List<C.ConcreteNode>, List<A.TypeExpr>) -> List<A.TypeExpr>
project_types_acc (tokens, nodes, acc) = match nodes {
    Nil => acc
    Cons(n, rest) => project_types_acc((tokens, rest, Cons(project_type((tokens, n)), acc)))
}

pub project_type : (U.TokenTable, C.ConcreteNode) -> A.TypeExpr
project_type (tokens, node) = {
    let C.ConcreteNode(kind, elems) = node
    let k = C.node_kind_name(kind)
    let nodes = U.child_nodes(elems)
    let idxs = U.child_tokens(elems)
    let sp = U.node_span((tokens, node))
    match kind {
        C.Type => project_type_node((tokens, elems, nodes, idxs, sp))
        C.TraceLiteral => A.TypeTrace(project_trace_events((tokens, elems)), sp)
        _ => project_type_1((tokens, k, nodes, idxs, sp))
    }
}

project_type_1 : (U.TokenTable, String, List<C.ConcreteNode>, List<Int>, ByteSpan) -> A.TypeExpr
project_type_1 (tokens, k, nodes, idxs, sp) = match S.equal((k, "QualifiedType")) {
    true => project_qualified_type((tokens, nodes, idxs, sp))
    false => match S.equal((k, "AtomicType")) {
        true => project_atomic_type((tokens, nodes, idxs, sp))
        false => project_type_2((tokens, k, nodes, idxs, sp))
    }
}

project_parenthesized_type : (U.TokenTable, List<C.ConcreteNode>, ByteSpan) -> A.TypeExpr
project_parenthesized_type (tokens, nodes, sp) = match U.find_child_kind((nodes, "TupleType")) {
    Some(tt) => project_type((tokens, tt))
    None => match U.find_child_kind((nodes, "Type")) {
        Some(inner) => project_type((tokens, inner))
        None => A.TypePrimitive(A.PrimUnit, sp)
    }
}

project_type_2 : (U.TokenTable, String, List<C.ConcreteNode>, List<Int>, ByteSpan) -> A.TypeExpr
project_type_2 (tokens, k, nodes, _, sp) = match S.equal((k, "ParenthesizedType")) {
    true => project_parenthesized_type((tokens, nodes, sp))
    false => match S.equal((k, "TupleType")) {
        true => A.TypeTuple(project_types((tokens, U.filter_child_kind((nodes, "Type")))), sp)
        false => A.TypePrimitive(A.PrimUnit, sp)
    }
}

project_trace_events : (U.TokenTable, List<C.ConcreteElement>) -> List<A.NameRef>
project_trace_events (tokens, elems) = match elems {
    Nil => Nil
    Cons(e, rest) => match e {
        C.Node(node) => Cons(U.project_qualified_name((tokens, node)), project_trace_events((tokens, rest)))
        C.TokenIndex(i) => match U.token_kind_at((tokens, i)) {
            T.UpperIdentifier(name) => {
                let sn = U.token_name((tokens, i, name))
                Cons(A.Unqualified(sn), project_trace_events((tokens, rest)))
            }
            _ => project_trace_events((tokens, rest))
        }
        _ => project_trace_events((tokens, rest))
    }
}

project_trace_parts : (U.TokenTable, List<C.ConcreteNode>) -> List<A.TypeExpr>
project_trace_parts (tokens, nodes) = match nodes {
    Nil => Nil
    Cons(node, rest) => match U.node_kind_is((node, "AtomicType")) {
        true => Cons(project_type((tokens, node)), project_trace_parts((tokens, rest)))
        false => match U.node_kind_is((node, "QualifiedType")) {
            true => Cons(project_type((tokens, node)), project_trace_parts((tokens, rest)))
            false => project_trace_parts((tokens, rest))
        }
    }
}

project_dimension_parts : (U.TokenTable, List<C.ConcreteElement>, Bool) -> List<(Bool, A.TypeExpr)>
project_dimension_parts (tokens, elems, mul) = match elems {
    Nil => Nil
    Cons(e, rest) => project_dimension_element((tokens, e, rest, mul))
}

project_dimension_element : (U.TokenTable, C.ConcreteElement, List<C.ConcreteElement>, Bool) -> List<(Bool, A.TypeExpr)>
project_dimension_element (tokens, e, rest, mul) = match e {
    C.TokenIndex(i) => match U.token_kind_at((tokens, i)) {
        T.Star => project_dimension_parts((tokens, rest, true))
        T.Slash => project_dimension_parts((tokens, rest, false))
        _ => project_dimension_parts((tokens, rest, mul))
    }
    C.Node(node) => project_dimension_node((tokens, node, rest, mul))
    _ => project_dimension_parts((tokens, rest, mul))
}

project_dimension_node : (U.TokenTable, C.ConcreteNode, List<C.ConcreteElement>, Bool) -> List<(Bool, A.TypeExpr)>
project_dimension_node (tokens, node, rest, mul) = {
    let C.ConcreteNode(kind, _) = node
    match kind {
        C.QualifiedType => Cons((mul, project_type((tokens, node))), project_dimension_parts((tokens, rest, mul)))
        C.AtomicType => Cons((mul, project_type((tokens, node))), project_dimension_parts((tokens, rest, mul)))
        _ => project_dimension_parts((tokens, rest, mul))
    }
}

has_dimension_operator : (U.TokenTable, List<Int>) -> Bool
has_dimension_operator (tokens, idxs) = match U.has_token_tag((tokens, idxs, "Star")) {
    true => true
    false => U.has_token_tag((tokens, idxs, "Slash"))
}

project_type_node : (U.TokenTable, List<C.ConcreteElement>, List<C.ConcreteNode>, List<Int>, ByteSpan) -> A.TypeExpr
project_type_node (tokens, elems, nodes, idxs, sp) = {
    let base = match U.has_token_tag((tokens, idxs, "PlusPlus")) {
        true => A.TypeTraceConcat(project_trace_parts((tokens, nodes)), sp)
        false => match has_dimension_operator((tokens, idxs)) {
            true => A.TypeDimensionProduct(project_dimension_parts((tokens, elems, true)), sp)
            false => project_type_base((tokens, nodes, sp))
        }
    }
    let inner = match U.find_child_kind((nodes, "Type")) {
        Some(ret_node) => {
            let eff = match U.find_child_kind((nodes, "EffectRow")) {
                Some(er) => Some(project_effect_row((tokens, er)))
                None => None
            }
            A.TypeFunction(base, project_type((tokens, ret_node)), eff, sp)
        }
        None => base
    }
    wrap_type_contracts((tokens, nodes, inner, sp))
}

project_type_atomics : (U.TokenTable, List<C.ConcreteNode>, ByteSpan) -> A.TypeExpr
project_type_atomics (tokens, nodes, sp) = {
    let ats = U.filter_child_kind((nodes, "AtomicType"))
    match ats {
        Cons(at, rest) => match rest {
            Nil => project_type((tokens, at))
            Cons(_, _) => A.TypeTuple(project_types((tokens, ats)), sp)
        }
        Nil => project_type_trace_fallback((tokens, nodes, sp))
    }
}

project_type_base : (U.TokenTable, List<C.ConcreteNode>, ByteSpan) -> A.TypeExpr
project_type_base (tokens, nodes, sp) = {
    let qts = U.filter_child_kind((nodes, "QualifiedType"))
    match qts {
        Cons(qt, rest) => match rest {
            Nil => project_type((tokens, qt))
            Cons(_, _) => A.TypeTuple(project_types((tokens, qts)), sp)
        }
        Nil => project_type_atomics((tokens, nodes, sp))
    }
}

project_type_trace_fallback : (U.TokenTable, List<C.ConcreteNode>, ByteSpan) -> A.TypeExpr
project_type_trace_fallback (tokens, nodes, sp) = match U.find_child_kind((nodes, "TraceLiteral")) {
    Some(tr) => project_type((tokens, tr))
    None => A.TypePrimitive(A.PrimUnit, sp)
}

pub wrap_type_contracts : (U.TokenTable, List<C.ConcreteNode>, A.TypeExpr, ByteSpan) -> A.TypeExpr
wrap_type_contracts (tokens, nodes, inner, sp) = {
    let with_sup = match U.find_child_kind((nodes, "ScopeSupport")) {
        Some(ss) => A.TypeSupport(project_support_bounds((tokens, ss)), inner, sp)
        None => inner
    }
    match U.find_child_kind((nodes, "AuthorityContract")) {
        Some(ac) => A.TypeAuthority(project_authority_steps((tokens, ac)), with_sup, sp)
        None => with_sup
    }
}

project_qualified_type : (U.TokenTable, List<C.ConcreteNode>, List<Int>, ByteSpan) -> A.TypeExpr
project_qualified_type (tokens, nodes, idxs, sp) = {
    let apps = project_interface_apps((tokens, U.filter_child_kind((nodes, "InterfaceApplication"))))
    let body = match U.find_child_kind((nodes, "AtomicType")) {
        Some(at) => project_type((tokens, at))
        None => match U.find_child_kind((nodes, "Type")) {
            Some(tn) => project_type((tokens, tn))
            None => A.TypePrimitive(A.PrimUnit, sp)
        }
    }
    let qualified = match apps {
        Nil => body
        Cons(_, _) => A.TypeQualified(apps, body, sp)
    }
    let supported = wrap_type_contracts((tokens, nodes, qualified, sp))
    match U.usage_qualifier((tokens, idxs)) {
        None => supported
        Some((usage, usage_sp)) => A.TypeUsage(usage, supported, usage_sp)
    }
}

project_atomic_type : (U.TokenTable, List<C.ConcreteNode>, List<Int>, ByteSpan) -> A.TypeExpr
project_atomic_type (tokens, nodes, idxs, sp) = match U.find_child_kind((nodes, "TupleType")) {
    Some(tt) => project_type((tokens, tt))
    None => match U.find_child_kind((nodes, "ParenthesizedType")) {
        Some(pt) => project_type((tokens, pt))
        None => match U.find_child_kind((nodes, "TraceLiteral")) {
            Some(tr) => project_type((tokens, tr))
            None => project_atomic_leaf((tokens, nodes, idxs, sp))
        }
    }
}

project_atomic_leaf : (U.TokenTable, List<C.ConcreteNode>, List<Int>, ByteSpan) -> A.TypeExpr
project_atomic_leaf (tokens, nodes, idxs, sp) = match U.has_token_tag((tokens, idxs, "Integer")) {
    true => A.TypeDimensionOne(sp)
    false => project_atomic_named((tokens, nodes, idxs, sp))
}

project_atomic_named : (U.TokenTable, List<C.ConcreteNode>, List<Int>, ByteSpan) -> A.TypeExpr
project_atomic_named (tokens, nodes, idxs, sp) = match first_primitive_type((tokens, idxs)) {
    Some(p) => A.TypePrimitive(p, sp)
    None => {
        let head = U.project_upper_ref((tokens, nodes, idxs, sp))
        let args = project_types((tokens, U.filter_child_kind((nodes, "Type"))))
        A.TypeNamed(head, args, sp)
    }
}

first_primitive_type : (U.TokenTable, List<Int>) -> Option<A.PrimitiveType>
first_primitive_type (tokens, idxs) = match idxs {
    Nil => None
    Cons(i, rest) => match token_primitive(U.token_kind_at((tokens, i))) {
        Some(p) => Some(p)
        None => first_primitive_type((tokens, rest))
    }
}

token_primitive : T.TokenKind -> Option<A.PrimitiveType>
token_primitive kind = {
    let (tag, _) = T.kind_tag_and_payload(kind)
    match S.equal((tag, "IntType")) {
        true => Some(A.PrimInt)
        false => match S.equal((tag, "BoolType")) {
            true => Some(A.PrimBool)
            false => token_primitive_1(tag)
        }
    }
}

token_primitive_1 : String -> Option<A.PrimitiveType>
token_primitive_1 tag = match S.equal((tag, "UnitType")) {
    true => Some(A.PrimUnit)
    false => match S.equal((tag, "StringType")) {
        true => Some(A.PrimString)
        false => match S.equal((tag, "BytesType")) {
            true => Some(A.PrimBytes)
            false => None
        }
    }
}

pub project_effect_row : (U.TokenTable, C.ConcreteNode) -> A.EffectRow
project_effect_row (tokens, node) = {
    let C.ConcreteNode(_, elems) = node
    let nodes = U.child_nodes(elems)
    let idxs = U.child_tokens(elems)
    let sp = U.node_span((tokens, node))
    let instances = project_effect_instances((tokens, U.filter_child_kind((nodes, "EffectInstance"))))
    let tail = find_row_tail((tokens, idxs))
    A.EffectRow(instances, tail, sp)
}

find_row_tail : (U.TokenTable, List<Int>) -> Option<A.SpannedName>
find_row_tail (tokens, idxs) = match idxs {
    Nil => None
    Cons(i, rest) => match U.token_is_tag((tokens, i, "Pipe")) {
        true => match U.collect_upper_tokens((tokens, rest)) {
            Cons(t, _) => Some(t)
            Nil => None
        }
        false => find_row_tail((tokens, rest))
    }
}

project_effect_instances : (U.TokenTable, List<C.ConcreteNode>) -> List<A.EffectInstance>
project_effect_instances (tokens, nodes) = reverse(project_effect_instances_acc((tokens, nodes, Nil)))

project_effect_instances_acc : (U.TokenTable, List<C.ConcreteNode>, List<A.EffectInstance>) -> List<A.EffectInstance>
project_effect_instances_acc (tokens, nodes, acc) = match nodes {
    Nil => acc
    Cons(n, rest) => project_effect_instances_acc((tokens, rest, Cons(project_effect_instance((tokens, n)), acc)))
}

pub project_effect_instance : (U.TokenTable, C.ConcreteNode) -> A.EffectInstance
project_effect_instance (tokens, node) = {
    let C.ConcreteNode(_, elems) = node
    let nodes = U.child_nodes(elems)
    let idxs = U.child_tokens(elems)
    let sp = U.node_span((tokens, node))
    let ref = U.project_upper_ref((tokens, nodes, idxs, sp))
    let args = project_types((tokens, U.filter_child_kind((nodes, "Type"))))
    A.EffectInstance(ref, args, sp)
}

project_support_bounds : (U.TokenTable, C.ConcreteNode) -> List<A.SupportBound>
project_support_bounds (tokens, node) = {
    let C.ConcreteNode(_, elems) = node
    reverse(project_support_elems_acc((tokens, elems, Nil)))
}

project_support_elems_acc : (U.TokenTable, List<C.ConcreteElement>, List<A.SupportBound>) -> List<A.SupportBound>
project_support_elems_acc (tokens, elems, acc) = match elems {
    Nil => acc
    Cons(elem, rest) => project_support_elems_acc((tokens, rest, project_support_elem((tokens, elem, acc))))
}

project_support_elem : (U.TokenTable, C.ConcreteElement, List<A.SupportBound>) -> List<A.SupportBound>
project_support_elem (tokens, elem, acc) = match elem {
    C.Node(n) => project_support_node((tokens, n, acc))
    C.TokenIndex(i) => project_support_token((tokens, i, acc))
    _ => acc
}

project_support_node : (U.TokenTable, C.ConcreteNode, List<A.SupportBound>) -> List<A.SupportBound>
project_support_node (tokens, n, acc) = match U.node_kind_is((n, "SupportProjection")) {
    true => {
        let C.ConcreteNode(_, pe) = n
        let sp = U.node_span((tokens, n))
        let param = U.first_spanned((U.collect_upper_tokens((tokens, U.child_tokens(pe))), sp))
        Cons(A.SupportProjection(param, sp), acc)
    }
    false => match U.node_kind_is((n, "QualifiedName")) {
        true => Cons(A.SupportScope(U.project_qualified_name((tokens, n)), U.node_span((tokens, n))), acc)
        false => acc
    }
}

project_support_token : (U.TokenTable, Int, List<A.SupportBound>) -> List<A.SupportBound>
project_support_token (tokens, i, acc) = {
    let (tag, payload) = T.kind_tag_and_payload(U.token_kind_at((tokens, i)))
    match S.equal((tag, "UpperIdentifier")) {
        true => match payload {
            Some(w) => {
                let sp = U.token_span_at((tokens, i))
                Cons(A.SupportScope(A.Unqualified(U.token_name((tokens, i, w))), sp), acc)
            }
            None => acc
        }
        false => acc
    }
}

project_authority_steps : (U.TokenTable, C.ConcreteNode) -> List<A.AuthorityStep>
project_authority_steps (tokens, node) = {
    let C.ConcreteNode(_, elems) = node
    reverse(project_authority_steps_acc((tokens, U.filter_child_kind((U.child_nodes(elems), "AuthorityStep")), Nil)))
}

drop_until_colon : (U.TokenTable, List<Int>) -> List<Int>
drop_until_colon (tokens, idxs) = match idxs {
    Nil => Nil
    Cons(i, rest) => match U.token_is_tag((tokens, i, "Colon")) {
        true => rest
        false => drop_until_colon((tokens, rest))
    }
}

project_authority_steps_acc : (U.TokenTable, List<C.ConcreteNode>, List<A.AuthorityStep>) -> List<A.AuthorityStep>
project_authority_steps_acc (tokens, nodes, acc) = match nodes {
    Nil => acc
    Cons(n, rest) => {
        let C.ConcreteNode(_, elems) = n
        let children = U.child_nodes(elems)
        let idxs = U.child_tokens(elems)
        let sp = U.node_span((tokens, n))
        let eff = U.project_upper_ref((tokens, children, idxs, sp))
        let phase_uppers = U.collect_upper_tokens((tokens, drop_until_colon((tokens, idxs))))
        let s1 = U.first_spanned((phase_uppers, sp))
        let s2 = U.second_spanned((phase_uppers, sp))
        project_authority_steps_acc((tokens, rest, Cons(A.AuthorityStep(eff, s1, s2, sp), acc)))
    }
}

pub project_newtype_ctor : (U.TokenTable, C.ConcreteNode) -> (A.SpannedName, A.TypeExpr)
project_newtype_ctor (tokens, node) = {
    let C.ConcreteNode(_, elems) = node
    let sp = U.node_span((tokens, node))
    let ctor_name = U.first_spanned((U.collect_upper_tokens((tokens, U.child_tokens(elems))), sp))
    let repr = match U.find_child_kind((U.child_nodes(elems), "Type")) {
        Some(tn) => project_type((tokens, tn))
        None => A.TypePrimitive(A.PrimUnit, sp)
    }
    (ctor_name, repr)
}

pub project_patterns : (U.TokenTable, List<C.ConcreteNode>) -> List<A.Pattern>
project_patterns (tokens, nodes) = reverse(project_patterns_acc((tokens, nodes, Nil)))

project_patterns_acc : (U.TokenTable, List<C.ConcreteNode>, List<A.Pattern>) -> List<A.Pattern>
project_patterns_acc (tokens, nodes, acc) = match nodes {
    Nil => acc
    Cons(n, rest) => project_patterns_acc((tokens, rest, Cons(project_pattern((tokens, n)), acc)))
}

pub project_pattern : (U.TokenTable, C.ConcreteNode) -> A.Pattern
project_pattern (tokens, node) = {
    let C.ConcreteNode(kind, elems) = node
    let k = C.node_kind_name(kind)
    let nodes = U.child_nodes(elems)
    let idxs = U.child_tokens(elems)
    let sp = U.node_span((tokens, node))
    match S.equal((k, "Pattern")) {
        true => project_pattern_wrapper((tokens, nodes, sp))
        false => project_pattern_1((tokens, node, k, nodes, idxs, sp))
    }
}

project_pattern_1 : (U.TokenTable, C.ConcreteNode, String, List<C.ConcreteNode>, List<Int>, ByteSpan) -> A.Pattern
project_pattern_1 (tokens, node, k, nodes, idxs, sp) = match S.equal((k, "WildcardPattern")) {
    true => A.PatWildcard(sp)
    false => match S.equal((k, "UnitPattern")) {
        true => A.PatUnit(sp)
        false => project_pattern_2((tokens, node, k, nodes, idxs, sp))
    }
}

project_pattern_2 : (U.TokenTable, C.ConcreteNode, String, List<C.ConcreteNode>, List<Int>, ByteSpan) -> A.Pattern
project_pattern_2 (tokens, node, k, nodes, idxs, sp) = match S.equal((k, "BooleanPattern")) {
    true => A.PatBool(U.has_token_tag((tokens, idxs, "True")), sp)
    false => match S.equal((k, "Binder")) {
        true => A.PatVar(U.project_binder_node((tokens, node)))
        false => project_pattern_3((tokens, k, nodes, idxs, sp))
    }
}

project_ctor_pattern_args : (U.TokenTable, List<C.ConcreteNode>) -> List<A.Pattern>
project_ctor_pattern_args (tokens, nodes) = {
    let direct = U.filter_child_kind((nodes, "Pattern"))
    match direct {
        Cons(_, _) => project_patterns((tokens, direct))
        Nil => match U.find_child_kind((nodes, "TuplePattern")) {
            Some(tp) => {
                let C.ConcreteNode(_, telems) = tp
                project_patterns((tokens, U.filter_child_kind((U.child_nodes(telems), "Pattern"))))
            }
            None => Nil
        }
    }
}

project_pattern_3 : (U.TokenTable, String, List<C.ConcreteNode>, List<Int>, ByteSpan) -> A.Pattern
project_pattern_3 (tokens, k, nodes, idxs, sp) = match S.equal((k, "ConstructorPattern")) {
    true => A.PatConstructor(U.project_upper_ref((tokens, nodes, idxs, sp)), project_ctor_pattern_args((tokens, nodes)), sp)
    false => match S.equal((k, "TuplePattern")) {
        true => A.PatTuple(project_patterns((tokens, U.filter_child_kind((nodes, "Pattern")))), sp)
        false => match S.equal((k, "TypedPattern")) {
            true => project_typed_pat_node((tokens, nodes, sp))
            false => A.PatWildcard(sp)
        }
    }
}

project_pattern_wrapper : (U.TokenTable, List<C.ConcreteNode>, ByteSpan) -> A.Pattern
project_pattern_wrapper (tokens, nodes, sp) = match nodes {
    Cons(inner, _) => project_pattern((tokens, inner))
    Nil => A.PatWildcard(sp)
}

project_typed_pat_node : (U.TokenTable, List<C.ConcreteNode>, ByteSpan) -> A.Pattern
project_typed_pat_node (tokens, nodes, sp) = {
    let pat = match U.find_child_kind((nodes, "Pattern")) {
        Some(pn) => project_pattern((tokens, pn))
        None => A.PatWildcard(sp)
    }
    let ty = match U.find_child_kind((nodes, "Type")) {
        Some(tn) => project_type((tokens, tn))
        None => A.TypePrimitive(A.PrimUnit, sp)
    }
    A.PatTyped(pat, ty, sp)
}

pub project_typed_binders : (U.TokenTable, List<C.ConcreteNode>) -> List<A.TypedBinder>
project_typed_binders (tokens, nodes) = reverse(project_typed_binders_acc((tokens, nodes, Nil)))

project_typed_binders_acc : (U.TokenTable, List<C.ConcreteNode>, List<A.TypedBinder>) -> List<A.TypedBinder>
project_typed_binders_acc (tokens, nodes, acc) = match nodes {
    Nil => acc
    Cons(n, rest) => {
        let C.ConcreteNode(_, elems) = n
        let children = U.child_nodes(elems)
        let sp = U.node_span((tokens, n))
        let name = U.project_binder_child((tokens, children, sp))
        let ty = match U.find_child_kind((children, "Type")) {
            Some(tn) => project_type((tokens, tn))
            None => A.TypePrimitive(A.PrimUnit, sp)
        }
        project_typed_binders_acc((tokens, rest, Cons(A.TypedBinder(name, ty, sp), acc)))
    }
}

pub project_type_fragment : C.Parsed -> Option<A.TypeExpr>
project_type_fragment parsed = match U.fragment_root(parsed) {
    Some((tokens, C.ConcreteNode(_, elems))) => match U.find_child_kind((U.child_nodes(elems), "Type")) {
        Some(node) => Some(project_type((tokens, node)))
        None => None
    }
    None => None
}

pub project_pattern_fragment : C.Parsed -> Option<A.Pattern>
project_pattern_fragment parsed = match U.fragment_root(parsed) {
    Some((tokens, C.ConcreteNode(_, elems))) => match U.find_child_kind((U.child_nodes(elems), "Pattern")) {
        Some(node) => Some(project_pattern((tokens, node)))
        None => None
    }
    None => None
}
