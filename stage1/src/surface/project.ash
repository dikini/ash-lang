//! Recovery-rejecting CST-to-surface projection (AD-0005, AD-0006).
import @builtin.string as S
import @builtin.integer as I
import @std.core.option (Option, None, Some)
import @std.data.list (List, Nil, Cons, reverse, append)
import @stage1.source (ByteSpan)
import @stage1.lex.token as T
import @stage1.parse.cst as C
import @stage1.surface.ast as A
import @stage1.surface.cst_util as U
import @stage1.surface.project_type as PT
import @stage1.surface.project_expr as PE

/// Structured reason why a parsed CST could not cross into the surface AST.
pub type ProjectionFailure =
    ProjectionResourceFailure(C.ResourceFailure)
    | ProjectionLexDiagnostics(List<T.LexDiagnostic>)
    | ProjectionParseDiagnostics(List<C.ParseDiagnostic>)
    | ProjectionMissingRoot
    | ProjectionRecoveryNode(String, ByteSpan)
    | ProjectionMalformedTree(String, ByteSpan)

/// Outcome of projecting a concrete syntax tree into a recovery-free surface module.
pub type ProjectionOutcome =
    Projected(A.SurfaceModule)
    | ProjectionFailed(ProjectionFailure)

/// Projects a `Parsed` CST into a recovery-free `SurfaceModule`, rejecting any recovery data.
pub project : C.Parsed -> ProjectionOutcome
project parsed = {
    let C.Parsed(tokens, lex_diags, parse_diags, resource_fail, root_opt) = parsed
    match resource_fail {
        Some(rf) => ProjectionFailed(ProjectionResourceFailure(rf))
        None => project_after_resource((tokens, lex_diags, parse_diags, root_opt))
    }
}

project_after_resource : (List<T.Token>, List<T.LexDiagnostic>, List<C.ParseDiagnostic>, Option<C.ConcreteNode>) -> ProjectionOutcome
project_after_resource (tokens, lex_diags, parse_diags, root_opt) = match lex_diags {
    Cons(_, _) => ProjectionFailed(ProjectionLexDiagnostics(lex_diags))
    Nil => project_after_lex((tokens, parse_diags, root_opt))
}

project_after_lex : (List<T.Token>, List<C.ParseDiagnostic>, Option<C.ConcreteNode>) -> ProjectionOutcome
project_after_lex (tokens, parse_diags, root_opt) = match parse_diags {
    Cons(_, _) => ProjectionFailed(ProjectionParseDiagnostics(parse_diags))
    Nil => project_after_parse((tokens, root_opt))
}

project_after_parse : (List<T.Token>, Option<C.ConcreteNode>) -> ProjectionOutcome
project_after_parse (tokens, root_opt) = match root_opt {
    None => ProjectionFailed(ProjectionMissingRoot)
    Some(root) => project_validated_root((U.index_tokens(tokens), root))
}

project_validated_root : (U.TokenTable, C.ConcreteNode) -> ProjectionOutcome
project_validated_root (tokens, root) = match U.scan_recovery_node((tokens, root)) {
    Some(pair) => {
        let (reason, sp) = pair
        ProjectionFailed(ProjectionRecoveryNode(reason, sp))
    }
    None => project_module((tokens, root))
}

project_module : (U.TokenTable, C.ConcreteNode) -> ProjectionOutcome
project_module (tokens, root) = match U.node_kind_is((root, "Module")) {
    false => ProjectionFailed(ProjectionMalformedTree("expected Module root", U.node_span((tokens, root))))
    true => {
        let C.ConcreteNode(_, elems) = root
        let no_prelude = find_no_prelude((tokens, U.child_tokens(elems)))
        let nodes = U.child_nodes(elems)
        let imports = project_imports((tokens, nodes))
        let decls = project_decls((tokens, nodes))
        let header = A.ModuleHeader(no_prelude, imports)
        Projected(A.SurfaceModule(header, decls, U.node_span((tokens, root))))
    }
}

find_no_prelude : (U.TokenTable, List<Int>) -> Option<ByteSpan>
find_no_prelude (tokens, idxs) = match idxs {
    Nil => None
    Cons(a, rest) => match rest {
        Nil => None
        Cons(b, _) => check_no_prelude_pair((tokens, a, b))
    }
}

check_no_prelude_pair : (U.TokenTable, Int, Int) -> Option<ByteSpan>
check_no_prelude_pair (tokens, a, b) = match U.token_is_word((tokens, a, "no")) {
    true => match U.token_is_word((tokens, b, "prelude")) {
        true => Some(U.span_merge((U.token_span_at((tokens, a)), U.token_span_at((tokens, b)))))
        false => None
    }
    false => None
}

project_imports : (U.TokenTable, List<C.ConcreteNode>) -> List<A.ImportDecl>
project_imports (tokens, nodes) = reverse(project_imports_acc((tokens, nodes, Nil)))

project_imports_acc : (U.TokenTable, List<C.ConcreteNode>, List<A.ImportDecl>) -> List<A.ImportDecl>
project_imports_acc (tokens, nodes, acc) = match nodes {
    Nil => acc
    Cons(n, rest) => match U.node_kind_is((n, "ImportDeclaration")) {
        true => project_imports_acc((tokens, rest, Cons(project_import((tokens, n)), acc)))
        false => project_imports_acc((tokens, rest, acc))
    }
}

project_import : (U.TokenTable, C.ConcreteNode) -> A.ImportDecl
project_import (tokens, node) = {
    let C.ConcreteNode(_, elems) = node
    let idxs = U.child_tokens(elems)
    let nodes = U.child_nodes(elems)
    let sp = U.node_span((tokens, node))
    let is_pub = U.has_token_tag((tokens, idxs, "Pub"))
    let path = match U.find_child_kind((nodes, "ModulePath")) {
        Some(mp) => project_module_path((tokens, mp))
        None => A.RelativePath(Nil, sp)
    }
    let form = match U.has_token_tag((tokens, idxs, "As")) {
        true => A.CompleteImport(U.first_spanned((U.collect_upper_tokens((tokens, idxs)), sp)))
        false => A.TargetedImport(project_import_items((tokens, U.filter_child_kind((nodes, "ImportItem")))))
    }
    A.ImportDecl(is_pub, path, form, sp)
}

project_module_path : (U.TokenTable, C.ConcreteNode) -> A.ModulePath
project_module_path (tokens, node) = {
    let C.ConcreteNode(_, elems) = node
    let idxs = U.child_tokens(elems)
    let sp = U.node_span((tokens, node))
    let segs = U.collect_name_tokens((tokens, idxs))
    match U.has_token_tag((tokens, idxs, "At")) {
        true => match segs {
            Cons(root, rest) => A.AbsolutePath(root, rest, sp)
            Nil => A.RelativePath(Nil, sp)
        }
        false => A.RelativePath(segs, sp)
    }
}

project_import_items : (U.TokenTable, List<C.ConcreteNode>) -> List<A.ImportItem>
project_import_items (tokens, nodes) = reverse(project_import_items_acc((tokens, nodes, Nil)))

project_import_items_acc : (U.TokenTable, List<C.ConcreteNode>, List<A.ImportItem>) -> List<A.ImportItem>
project_import_items_acc (tokens, nodes, acc) = match nodes {
    Nil => acc
    Cons(n, rest) => project_import_items_acc((tokens, rest, Cons(project_import_item((tokens, n)), acc)))
}

project_import_item : (U.TokenTable, C.ConcreteNode) -> A.ImportItem
project_import_item (tokens, node) = {
    let C.ConcreteNode(_, elems) = node
    let idxs = U.child_tokens(elems)
    let sp = U.node_span((tokens, node))
    match U.has_token_tag((tokens, idxs, "Impl")) {
        true => A.ImportImpl(U.first_spanned((U.collect_upper_tokens((tokens, idxs)), sp)), sp)
        false => project_named_import_item((tokens, idxs, sp))
    }
}

project_named_import_item : (U.TokenTable, List<Int>, ByteSpan) -> A.ImportItem
project_named_import_item (tokens, idxs, sp) = match U.has_token_tag((tokens, idxs, "SyntaxKeyword")) {
    true => {
        let names = drop_leading_syntax_token((tokens, idxs))
        A.ImportSyntax(U.first_spanned((names, sp)), U.optional_second_spanned(names), sp)
    }
    false => {
        let names = U.collect_name_tokens((tokens, idxs))
        A.ImportName(U.first_spanned((names, sp)), U.optional_second_spanned(names), sp)
    }
}

drop_leading_syntax_token : (U.TokenTable, List<Int>) -> List<A.SpannedName>
drop_leading_syntax_token (tokens, idxs) = match idxs {
    Cons(first, rest) => match U.token_is_tag((tokens, first, "SyntaxKeyword")) {
        true => U.collect_name_tokens((tokens, rest))
        false => U.collect_name_tokens((tokens, idxs))
    }
    Nil => Nil
}

project_decls : (U.TokenTable, List<C.ConcreteNode>) -> List<A.Decl>
project_decls (tokens, nodes) = reverse(project_decls_acc((tokens, nodes, Nil)))

project_decls_acc : (U.TokenTable, List<C.ConcreteNode>, List<A.Decl>) -> List<A.Decl>
project_decls_acc (tokens, nodes, acc) = match nodes {
    Nil => acc
    Cons(n, rest) => match project_decl_opt((tokens, n)) {
        Some(d) => project_decls_acc((tokens, rest, Cons(d, acc)))
        None => project_decls_acc((tokens, rest, acc))
    }
}

project_decl_opt : (U.TokenTable, C.ConcreteNode) -> Option<A.Decl>
project_decl_opt (tokens, node) = {
    let C.ConcreteNode(kind, _) = node
    let k = C.node_kind_name(kind)
    match S.equal((k, "TypeDeclaration")) {
        true => Some(project_type_decl((tokens, node)))
        false => project_decl_opt_1((tokens, node, k))
    }
}

project_decl_opt_1 : (U.TokenTable, C.ConcreteNode, String) -> Option<A.Decl>
project_decl_opt_1 (tokens, node, k) = match S.equal((k, "NewtypeDeclaration")) {
    true => Some(project_newtype_decl((tokens, node)))
    false => match S.equal((k, "InterfaceDeclaration")) {
        true => Some(project_interface_decl((tokens, node)))
        false => project_decl_opt_2((tokens, node, k))
    }
}

project_decl_opt_2 : (U.TokenTable, C.ConcreteNode, String) -> Option<A.Decl>
project_decl_opt_2 (tokens, node, k) = match S.equal((k, "EffectDeclaration")) {
    true => Some(project_effect_decl((tokens, node)))
    false => match S.equal((k, "ImplementationDeclaration")) {
        true => Some(project_impl_decl((tokens, node)))
        false => project_decl_opt_3((tokens, node, k))
    }
}

project_decl_opt_3 : (U.TokenTable, C.ConcreteNode, String) -> Option<A.Decl>
project_decl_opt_3 (tokens, node, k) = match S.equal((k, "EquationalGlobal")) {
    true => Some(project_equational_global((tokens, node)))
    false => match S.equal((k, "InlineOperationalGlobal")) {
        true => Some(project_operational_global((tokens, node)))
        false => project_decl_opt_4((tokens, node, k))
    }
}

project_decl_opt_4 : (U.TokenTable, C.ConcreteNode, String) -> Option<A.Decl>
project_decl_opt_4 (tokens, node, k) = match S.equal((k, "ForeignLibrary")) {
    true => Some(project_foreign_library((tokens, node)))
    false => match S.equal((k, "ForeignAbstractDeclaration")) {
        true => Some(project_foreign_abstract((tokens, node)))
        false => project_decl_opt_5((tokens, node, k))
    }
}

project_decl_opt_5 : (U.TokenTable, C.ConcreteNode, String) -> Option<A.Decl>
project_decl_opt_5 (tokens, node, k) = match S.equal((k, "IndexDeclaration")) {
    true => Some(project_index_decl((tokens, node)))
    false => match S.equal((k, "LawDeclaration")) {
        true => Some(project_law_decl((tokens, node)))
        false => project_decl_opt_6((tokens, node, k))
    }
}

project_decl_opt_6 : (U.TokenTable, C.ConcreteNode, String) -> Option<A.Decl>
project_decl_opt_6 (tokens, node, k) = match S.equal((k, "LawProof")) {
    true => Some(project_law_proof((tokens, node)))
    false => match S.equal((k, "SyntaxDeclaration")) {
        true => Some(project_syntax_decl((tokens, node)))
        false => match S.equal((k, "DeclarationSyntaxInvocation")) {
            true => Some(project_decl_syntax_invocation((tokens, node)))
            false => None
        }
    }
}

visibility_of : (U.TokenTable, List<Int>) -> A.Visibility
visibility_of (tokens, idxs) = match U.has_token_tag((tokens, idxs, "Pub")) {
    false => A.Private
    true => match U.has_token_tag((tokens, idxs, "Opaque")) {
        true => A.PublicOpaque
        false => A.Public
    }
}

project_deriving : (U.TokenTable, List<C.ConcreteNode>) -> List<A.SpannedName>
project_deriving (tokens, nodes) = match U.find_child_kind((nodes, "DerivingClause")) {
    None => Nil
    Some(clause) => {
        let C.ConcreteNode(_, elems) = clause
        drop_leading_deriving_word((tokens, U.child_tokens(elems)))
    }
}

drop_leading_deriving_word : (U.TokenTable, List<Int>) -> List<A.SpannedName>
drop_leading_deriving_word (tokens, idxs) = match idxs {
    Cons(first, rest) => match U.token_is_word((tokens, first, "deriving")) {
        true => U.collect_name_tokens((tokens, rest))
        false => U.collect_name_tokens((tokens, idxs))
    }
    Nil => Nil
}

project_type_decl : (U.TokenTable, C.ConcreteNode) -> A.Decl
project_type_decl (tokens, node) = {
    let C.ConcreteNode(_, elems) = node
    let idxs = U.child_tokens(elems)
    let nodes = U.child_nodes(elems)
    let sp = U.node_span((tokens, node))
    let vis = visibility_of((tokens, idxs))
    let usage = U.usage_qualifier_or_default((tokens, idxs))
    let name = U.first_spanned((U.collect_upper_tokens((tokens, idxs)), sp))
    let (params, _) = PT.project_type_params_opt((tokens, nodes))
    let ctors = project_constructors((tokens, U.filter_child_kind((nodes, "ConstructorDeclaration"))))
    let derives = project_deriving((tokens, nodes))
    retain_deriving((tokens, node, A.DeclType(vis, usage, name, params, ctors, Nil, sp), derives, sp))
}

retain_deriving : (U.TokenTable, C.ConcreteNode, A.Decl, List<A.SpannedName>, ByteSpan) -> A.Decl
retain_deriving (tokens, node, declaration, derives, sp) = match derives {
    Nil => declaration
    Cons(_, _) => A.DeclDeriving(declaration, U.collect_all_surface_tokens((tokens, node)), derives, sp)
}

project_constructors : (U.TokenTable, List<C.ConcreteNode>) -> List<A.ConstructorDecl>
project_constructors (tokens, nodes) = reverse(project_constructors_acc((tokens, nodes, Nil)))

project_constructors_acc : (U.TokenTable, List<C.ConcreteNode>, List<A.ConstructorDecl>) -> List<A.ConstructorDecl>
project_constructors_acc (tokens, nodes, acc) = match nodes {
    Nil => acc
    Cons(n, rest) => project_constructors_acc((tokens, rest, Cons(project_constructor((tokens, n)), acc)))
}

project_constructor : (U.TokenTable, C.ConcreteNode) -> A.ConstructorDecl
project_constructor (tokens, node) = {
    let C.ConcreteNode(_, elems) = node
    let sp = U.node_span((tokens, node))
    let name = U.first_spanned((U.collect_upper_tokens((tokens, U.child_tokens(elems))), sp))
    let type_nodes = U.filter_child_kind((U.child_nodes(elems), "Type"))
    let payload = project_constructor_payload((tokens, type_nodes, sp))
    A.ConstructorDecl(name, payload, sp)
}

project_constructor_payload : (U.TokenTable, List<C.ConcreteNode>, ByteSpan) -> Option<A.TypeExpr>
project_constructor_payload (tokens, type_nodes, sp) = match type_nodes {
    Nil => None
    Cons(single, rest) => match rest {
        Nil => Some(PT.project_type((tokens, single)))
        Cons(_, _) => Some(A.TypeTuple(PT.project_types((tokens, type_nodes)), sp))
    }
}

project_newtype_decl : (U.TokenTable, C.ConcreteNode) -> A.Decl
project_newtype_decl (tokens, node) = {
    let C.ConcreteNode(_, elems) = node
    let idxs = U.child_tokens(elems)
    let nodes = U.child_nodes(elems)
    let sp = U.node_span((tokens, node))
    let vis = visibility_of((tokens, idxs))
    let usage = U.usage_qualifier_or_default((tokens, idxs))
    let name = U.first_spanned((U.collect_upper_tokens((tokens, idxs)), sp))
    let (params, _) = PT.project_type_params_opt((tokens, nodes))
    let (ctor_name, repr) = match U.find_child_kind((nodes, "ConstructorDeclaration")) {
        Some(cn) => PT.project_newtype_ctor((tokens, cn))
        None => (name, A.TypePrimitive(A.PrimUnit, sp))
    }
    let derives = project_deriving((tokens, nodes))
    retain_deriving((tokens, node, A.DeclNewtype(vis, usage, name, params, ctor_name, repr, Nil, sp), derives, sp))
}

project_interface_decl : (U.TokenTable, C.ConcreteNode) -> A.Decl
project_interface_decl (tokens, node) = {
    let C.ConcreteNode(_, elems) = node
    let idxs = U.child_tokens(elems)
    let nodes = U.child_nodes(elems)
    let sp = U.node_span((tokens, node))
    let vis = visibility_of((tokens, idxs))
    let uppers = U.collect_upper_tokens((tokens, idxs))
    let name = U.first_spanned((uppers, sp))
    let dets = project_determination((tokens, idxs))
    let (params, _) = PT.project_type_params_opt((tokens, nodes))
    let implies_apps = PT.project_interface_apps((tokens, U.filter_child_kind((nodes, "InterfaceApplication"))))
    let methods = project_interface_methods((tokens, U.filter_child_kind((nodes, "InterfaceMethod"))))
    let laws = project_interface_laws((tokens, U.filter_child_kind((nodes, "InterfaceLaw"))))
    A.DeclInterface(vis, name, params, dets, implies_apps, methods, laws, sp)
}

project_determination : (U.TokenTable, List<Int>) -> Option<(List<A.SpannedName>, List<A.SpannedName>)>
project_determination (tokens, idxs) = match idxs {
    Nil => None
    Cons(i, rest) => match U.token_is_tag((tokens, i, "Where")) {
        true => Some(project_determinant_side((tokens, rest, Nil)))
        false => project_determination((tokens, rest))
    }
}

project_determinant_side : (U.TokenTable, List<Int>, List<Int>) -> (List<A.SpannedName>, List<A.SpannedName>)
project_determinant_side (tokens, idxs, acc) = match idxs {
    Nil => (Nil, Nil)
    Cons(i, rest) => match U.token_is_tag((tokens, i, "Arrow")) {
        true => (U.collect_upper_tokens((tokens, reverse(acc))), project_dependent_side((tokens, rest, Nil)))
        false => project_determinant_side((tokens, rest, Cons(i, acc)))
    }
}

project_dependent_side : (U.TokenTable, List<Int>, List<Int>) -> List<A.SpannedName>
project_dependent_side (tokens, idxs, acc) = match idxs {
    Nil => U.collect_upper_tokens((tokens, reverse(acc)))
    Cons(i, rest) => match U.token_is_tag((tokens, i, "LeftBrace")) {
        true => U.collect_upper_tokens((tokens, reverse(acc)))
        false => match U.token_is_word((tokens, i, "implies")) {
            true => U.collect_upper_tokens((tokens, reverse(acc)))
            false => project_dependent_side((tokens, rest, Cons(i, acc)))
        }
    }
}

project_interface_methods : (U.TokenTable, List<C.ConcreteNode>) -> List<A.InterfaceMethod>
project_interface_methods (tokens, nodes) = reverse(project_interface_methods_acc((tokens, nodes, Nil)))

project_interface_methods_acc : (U.TokenTable, List<C.ConcreteNode>, List<A.InterfaceMethod>) -> List<A.InterfaceMethod>
project_interface_methods_acc (tokens, nodes, acc) = match nodes {
    Nil => acc
    Cons(n, rest) => project_interface_methods_acc((tokens, rest, Cons(project_interface_method((tokens, n)), acc)))
}

project_interface_method : (U.TokenTable, C.ConcreteNode) -> A.InterfaceMethod
project_interface_method (tokens, node) = {
    let C.ConcreteNode(_, elems) = node
    let nodes = U.child_nodes(elems)
    let sp = U.node_span((tokens, node))
    let name = U.project_binder_child((tokens, nodes, sp))
    let (params, has_explicit) = PT.project_type_params_opt((tokens, nodes))
    let ty = match U.find_child_kind((nodes, "Type")) {
        Some(tn) => PT.project_type((tokens, tn))
        None => A.TypePrimitive(A.PrimUnit, sp)
    }
    A.InterfaceMethod(name, params, has_explicit, ty, sp)
}

project_interface_laws : (U.TokenTable, List<C.ConcreteNode>) -> List<A.LawInstance>
project_interface_laws (tokens, nodes) = reverse(project_interface_laws_acc((tokens, nodes, Nil)))

project_interface_laws_acc : (U.TokenTable, List<C.ConcreteNode>, List<A.LawInstance>) -> List<A.LawInstance>
project_interface_laws_acc (tokens, nodes, acc) = match nodes {
    Nil => acc
    Cons(n, rest) => {
        let C.ConcreteNode(_, elems) = n
        match U.find_child_kind((U.child_nodes(elems), "LawInstance")) {
            Some(li) => project_interface_laws_acc((tokens, rest, Cons(PE.project_law_instance((tokens, li)), acc)))
            None => project_interface_laws_acc((tokens, rest, acc))
        }
    }
}

project_effect_decl : (U.TokenTable, C.ConcreteNode) -> A.Decl
project_effect_decl (tokens, node) = {
    let C.ConcreteNode(_, elems) = node
    let idxs = U.child_tokens(elems)
    let nodes = U.child_nodes(elems)
    let sp = U.node_span((tokens, node))
    let vis = visibility_of((tokens, idxs))
    let uppers = U.collect_upper_tokens((tokens, idxs))
    let name = U.first_spanned((uppers, sp))
    let (params, _) = PT.project_type_params_opt((tokens, nodes))
    let handler_spec = match U.find_child_kind((nodes, "InterfaceApplication")) {
        Some(ia) => {
            let rest_uppers = U.tail_spanned(uppers)
            let h_param = U.first_spanned((rest_uppers, sp))
            let a_param = U.second_spanned((rest_uppers, sp))
            Some(A.EffectHandlerSpec(h_param, a_param, PT.project_interface_app((tokens, ia)), sp))
        }
        None => None
    }
    A.DeclEffect(vis, name, params, Nil, handler_spec, sp)
}

project_impl_decl : (U.TokenTable, C.ConcreteNode) -> A.Decl
project_impl_decl (tokens, node) = {
    let C.ConcreteNode(_, elems) = node
    let idxs = U.child_tokens(elems)
    let nodes = U.child_nodes(elems)
    let sp = U.node_span((tokens, node))
    let vis = visibility_of((tokens, idxs))
    let (params, has_explicit) = PT.project_type_params_opt((tokens, nodes))
    let head = match U.find_child_kind((nodes, "InterfaceApplication")) {
        Some(ia) => PT.project_interface_app((tokens, ia))
        None => A.InterfaceApp(A.Unqualified(A.SpannedName("", sp, A.SourceContext)), Nil, sp)
    }
    let prereqs = PT.project_where_clause((tokens, nodes))
    let eqs = PE.project_equations((tokens, U.filter_child_kind((nodes, "Equation"))))
    let assumes = project_interface_laws((tokens, U.filter_child_kind((nodes, "ImplementationLawAssumption"))))
    A.DeclImpl(vis, params, has_explicit, head, prereqs, eqs, assumes, sp)
}

project_equational_global : (U.TokenTable, C.ConcreteNode) -> A.Decl
project_equational_global (tokens, node) = {
    let C.ConcreteNode(_, elems) = node
    let idxs = U.child_tokens(elems)
    let nodes = U.child_nodes(elems)
    let sp = U.node_span((tokens, node))
    let vis = visibility_of((tokens, idxs))
    let eqs = PE.project_equations((tokens, U.filter_child_kind((nodes, "Equation"))))
    match U.find_child_kind((nodes, "ExternalInterface")) {
        None => A.DeclGlobal(vis, A.EquationalPresentation, A.SpannedName("", sp, A.SourceContext), Nil, false, A.TypePrimitive(A.PrimUnit, sp), Nil, A.Contract(None, None, Nil, None), eqs, sp)
        Some(ext) => project_equational_ext((tokens, vis, ext, eqs, sp))
    }
}

project_equational_ext : (U.TokenTable, A.Visibility, C.ConcreteNode, List<A.Equation>, ByteSpan) -> A.Decl
project_equational_ext (tokens, vis, ext, eqs, sp) = {
    let C.ConcreteNode(_, ext_elems) = ext
    let ext_nodes = U.child_nodes(ext_elems)
    let name = U.project_binder_child((tokens, ext_nodes, sp))
    let (params, has_explicit) = PT.project_type_params_opt((tokens, ext_nodes))
    let ty = match U.find_child_kind((ext_nodes, "Type")) {
        Some(tn) => PT.project_type((tokens, tn))
        None => A.TypePrimitive(A.PrimUnit, sp)
    }
    let reqs = PT.project_where_clause((tokens, ext_nodes))
    let contract = PE.project_contract((tokens, ext_nodes))
    A.DeclGlobal(vis, A.EquationalPresentation, name, params, has_explicit, ty, reqs, contract, eqs, sp)
}

project_operational_global : (U.TokenTable, C.ConcreteNode) -> A.Decl
project_operational_global (tokens, node) = {
    let C.ConcreteNode(_, elems) = node
    let idxs = U.child_tokens(elems)
    let nodes = U.child_nodes(elems)
    let sp = U.node_span((tokens, node))
    let vis = visibility_of((tokens, idxs))
    let body = match U.find_child_kind((nodes, "Block")) {
        Some(bn) => PE.project_block((tokens, bn))
        None => A.ExprUnit(sp)
    }
    match U.find_child_kind((nodes, "InlineOperationalHeader")) {
        None => A.DeclGlobal(vis, A.InlineOperationalPresentation, A.SpannedName("", sp, A.SourceContext), Nil, false, A.TypePrimitive(A.PrimUnit, sp), Nil, A.Contract(None, None, Nil, None), Nil, sp)
        Some(hdr) => project_operational_hdr((tokens, vis, hdr, body, sp))
    }
}

project_operational_hdr : (U.TokenTable, A.Visibility, C.ConcreteNode, A.Expr, ByteSpan) -> A.Decl
project_operational_hdr (tokens, vis, hdr, body, sp) = {
    let C.ConcreteNode(_, hdr_elems) = hdr
    let hdr_nodes = U.child_nodes(hdr_elems)
    let name = U.project_binder_child((tokens, hdr_nodes, sp))
    let (params, has_explicit) = PT.project_type_params_opt((tokens, hdr_nodes))
    let typed_pats = U.filter_child_kind((hdr_nodes, "TypedPattern"))
    let (param_pats, param_tys) = project_typed_patterns((tokens, typed_pats))
    let ret_ty = match U.find_child_kind((hdr_nodes, "Type")) {
        Some(tn) => PT.project_type((tokens, tn))
        None => A.TypePrimitive(A.PrimUnit, sp)
    }
    let eff_row = match U.find_child_kind((hdr_nodes, "EffectRow")) {
        Some(er) => Some(PT.project_effect_row((tokens, er)))
        None => None
    }
    let fn_ty = PT.wrap_type_contracts((tokens, hdr_nodes, build_operational_type((param_tys, ret_ty, eff_row, sp)), sp))
    let reqs = PT.project_where_clause((tokens, hdr_nodes))
    let contract = PE.project_contract((tokens, hdr_nodes))
    let eq = A.Equation(name, param_pats, body, sp)
    A.DeclGlobal(vis, A.InlineOperationalPresentation, name, params, has_explicit, fn_ty, reqs, contract, Cons(eq, Nil), sp)
}

project_typed_patterns : (U.TokenTable, List<C.ConcreteNode>) -> (List<A.Pattern>, List<A.TypeExpr>)
project_typed_patterns (tokens, nodes) = {
    let (pats, tys) = project_typed_patterns_acc((tokens, nodes, Nil, Nil))
    (reverse(pats), reverse(tys))
}

project_typed_patterns_acc : (U.TokenTable, List<C.ConcreteNode>, List<A.Pattern>, List<A.TypeExpr>) -> (List<A.Pattern>, List<A.TypeExpr>)
project_typed_patterns_acc (tokens, nodes, pats, tys) = match nodes {
    Nil => (pats, tys)
    Cons(n, rest) => {
        let C.ConcreteNode(_, elems) = n
        let children = U.child_nodes(elems)
        let sp = U.node_span((tokens, n))
        let pat = match U.find_child_kind((children, "Pattern")) {
            Some(pn) => PT.project_pattern((tokens, pn))
            None => A.PatWildcard(sp)
        }
        let ty = match U.find_child_kind((children, "Type")) {
            Some(tn) => PT.project_type((tokens, tn))
            None => A.TypePrimitive(A.PrimUnit, sp)
        }
        project_typed_patterns_acc((tokens, rest, Cons(A.PatTyped(pat, ty, sp), pats), Cons(ty, tys)))
    }
}

build_operational_type : (List<A.TypeExpr>, A.TypeExpr, Option<A.EffectRow>, ByteSpan) -> A.TypeExpr
build_operational_type (param_tys, ret_ty, eff_row, sp) = match param_tys {
    Nil => A.TypeFunction(A.TypePrimitive(A.PrimUnit, sp), ret_ty, eff_row, sp)
    Cons(single, rest) => match rest {
        Nil => A.TypeFunction(single, ret_ty, eff_row, sp)
        Cons(_, _) => A.TypeFunction(A.TypeTuple(param_tys, sp), ret_ty, eff_row, sp)
    }
}

project_foreign_library : (U.TokenTable, C.ConcreteNode) -> A.Decl
project_foreign_library (tokens, node) = {
    let C.ConcreteNode(_, elems) = node
    let idxs = U.child_tokens(elems)
    let nodes = U.child_nodes(elems)
    let sp = U.node_span((tokens, node))
    let vis = visibility_of((tokens, idxs))
    let name = U.first_spanned((U.collect_upper_tokens((tokens, idxs)), sp))
    let members = project_foreign_members((tokens, U.filter_child_kind((nodes, "ForeignMember"))))
    A.DeclForeignLibrary(vis, name, members, sp)
}

project_foreign_members : (U.TokenTable, List<C.ConcreteNode>) -> List<A.ForeignMember>
project_foreign_members (tokens, nodes) = reverse(project_foreign_members_acc((tokens, nodes, Nil)))

project_foreign_members_acc : (U.TokenTable, List<C.ConcreteNode>, List<A.ForeignMember>) -> List<A.ForeignMember>
project_foreign_members_acc (tokens, nodes, acc) = match nodes {
    Nil => acc
    Cons(n, rest) => project_foreign_members_acc((tokens, rest, Cons(project_foreign_member((tokens, n)), acc)))
}

find_callable_after : (U.TokenTable, List<Int>) -> Option<A.SpannedName>
find_callable_after (tokens, idxs) = match idxs {
    Nil => None
    Cons(i, rest) => match U.token_is_word((tokens, i, "callable")) {
        true => first_lower_spanned((tokens, rest))
        false => find_callable_after((tokens, rest))
    }
}

first_lower_spanned : (U.TokenTable, List<Int>) -> Option<A.SpannedName>
first_lower_spanned (tokens, idxs) = match idxs {
    Nil => None
    Cons(i, rest) => {
        let (tag, payload) = T.kind_tag_and_payload(U.token_kind_at((tokens, i)))
        match S.equal((tag, "Identifier")) {
            true => Some(A.SpannedName(U.opt_str(payload), U.token_span_at((tokens, i)), U.token_context_at((tokens, i))))
            false => first_lower_spanned((tokens, rest))
        }
    }
}

is_profile_member : (U.TokenTable, List<Int>) -> Bool
is_profile_member (tokens, idxs) = match idxs {
    Nil => false
    Cons(i, _) => U.token_is_word((tokens, i, "profile"))
}

project_foreign_member : (U.TokenTable, C.ConcreteNode) -> A.ForeignMember
project_foreign_member (tokens, node) = {
    let C.ConcreteNode(_, elems) = node
    let idxs = U.child_tokens(elems)
    let nodes = U.child_nodes(elems)
    let sp = U.node_span((tokens, node))
    match is_profile_member((tokens, idxs)) {
        true => A.ForeignProfile(U.first_string_token((tokens, idxs)), sp)
        false => {
            let name = U.first_spanned((U.collect_upper_tokens((tokens, idxs)), sp))
            let (params, _) = PT.project_type_params_opt((tokens, nodes))
            let callable = find_callable_after((tokens, idxs))
            let ty = match U.find_child_kind((nodes, "Type")) {
                Some(tn) => PT.project_type((tokens, tn))
                None => A.TypePrimitive(A.PrimUnit, sp)
            }
            let link_name = U.first_string_token((tokens, idxs))
            A.ForeignSymbol(name, params, ty, link_name, callable, sp)
        }
    }
}

project_foreign_abstract : (U.TokenTable, C.ConcreteNode) -> A.Decl
project_foreign_abstract (tokens, node) = {
    let C.ConcreteNode(_, elems) = node
    let idxs = U.child_tokens(elems)
    let nodes = U.child_nodes(elems)
    let sp = U.node_span((tokens, node))
    let vis = visibility_of((tokens, idxs))
    let usage = U.usage_qualifier_or_default((tokens, idxs))
    let name = U.first_spanned((U.collect_upper_tokens((tokens, idxs)), sp))
    let (params, _) = PT.project_type_params_opt((tokens, nodes))
    let repr = match U.find_child_kind((nodes, "Type")) {
        Some(tn) => PT.project_type((tokens, tn))
        None => A.TypePrimitive(A.PrimUnit, sp)
    }
    A.DeclForeignAbstract(vis, usage, name, params, repr, sp)
}

project_index_decl : (U.TokenTable, C.ConcreteNode) -> A.Decl
project_index_decl (tokens, node) = {
    let C.ConcreteNode(_, elems) = node
    let idxs = U.child_tokens(elems)
    let sp = U.node_span((tokens, node))
    let vis = visibility_of((tokens, idxs))
    let name = U.first_spanned((U.collect_upper_tokens((tokens, idxs)), sp))
    A.DeclIndex(vis, name, has_index_event((tokens, idxs)), sp)
}

has_index_event : (U.TokenTable, List<Int>) -> Bool
has_index_event (tokens, idxs) = match idxs {
    Nil => false
    Cons(i, rest) => match U.token_is_word((tokens, i, "event")) {
        true => true
        false => has_index_event((tokens, rest))
    }
}

project_law_decl : (U.TokenTable, C.ConcreteNode) -> A.Decl
project_law_decl (tokens, node) = {
    let C.ConcreteNode(_, elems) = node
    let idxs = U.child_tokens(elems)
    let nodes = U.child_nodes(elems)
    let sp = U.node_span((tokens, node))
    let vis = visibility_of((tokens, idxs))
    let name = U.first_spanned((U.collect_upper_tokens((tokens, idxs)), sp))
    let (params, _) = PT.project_type_params_opt((tokens, nodes))
    let binders = PT.project_typed_binders((tokens, U.filter_child_kind((nodes, "TypedBinder"))))
    let prop = PE.project_first_prop((tokens, nodes, sp))
    A.DeclLaw(vis, name, params, binders, prop, sp)
}

has_word_in_tokens : (U.TokenTable, List<Int>, String) -> Bool
has_word_in_tokens (tokens, idxs, word) = match idxs {
    Nil => false
    Cons(i, rest) => match U.token_is_word((tokens, i, word)) {
        true => true
        false => has_word_in_tokens((tokens, rest, word))
    }
}

project_law_proof : (U.TokenTable, C.ConcreteNode) -> A.Decl
project_law_proof (tokens, node) = {
    let C.ConcreteNode(_, elems) = node
    let idxs = U.child_tokens(elems)
    let nodes = U.child_nodes(elems)
    let sp = U.node_span((tokens, node))
    let vis = visibility_of((tokens, idxs))
    let is_assumed = has_word_in_tokens((tokens, idxs, "unsafe"))
    let name = U.project_binder_child((tokens, nodes, sp))
    let inst = match U.find_child_kind((nodes, "LawInstance")) {
        Some(li) => PE.project_law_instance((tokens, li))
        None => A.LawInstance(A.Unqualified(A.SpannedName("", sp, A.SourceContext)), Nil, Nil, sp)
    }
    let premises = project_law_premises((tokens, U.filter_child_kind((nodes, "LawPremise"))))
    A.DeclLawProof(vis, name, is_assumed, inst, premises, sp)
}

project_law_premises : (U.TokenTable, List<C.ConcreteNode>) -> List<A.SpannedName>
project_law_premises (tokens, nodes) = reverse(project_law_premises_acc((tokens, nodes, Nil)))

project_law_premises_acc : (U.TokenTable, List<C.ConcreteNode>, List<A.SpannedName>) -> List<A.SpannedName>
project_law_premises_acc (tokens, nodes, acc) = match nodes {
    Nil => acc
    Cons(n, rest) => {
        let C.ConcreteNode(_, elems) = n
        let sp = U.node_span((tokens, n))
        let nm = U.first_spanned((U.collect_name_tokens((tokens, U.child_tokens(elems))), sp))
        project_law_premises_acc((tokens, rest, Cons(nm, acc)))
    }
}

project_syntax_decl : (U.TokenTable, C.ConcreteNode) -> A.Decl
project_syntax_decl (tokens, node) = {
    let C.ConcreteNode(_, elems) = node
    let idxs = U.child_tokens(elems)
    let nodes = U.child_nodes(elems)
    let sp = U.node_span((tokens, node))
    let vis = visibility_of((tokens, idxs))
    let (style, name) = project_syntax_header((tokens, idxs, sp))
    let A.SpannedName(_, head_span, _) = name
    let parts = syntax_matcher_elements((tokens, elems, head_span, style))
    let matcher = reverse(project_matcher_elems_acc((tokens, parts, Nil)))
    let rhs = match U.find_child_kind((nodes, "TemplateBody")) {
        Some(tb) => A.SyntaxTemplate(U.collect_all_surface_tokens((tokens, tb)), U.node_span((tokens, tb)))
        None => A.SyntaxTransformer(U.last_lower_spanned((tokens, idxs, sp)), sp)
    }
    A.DeclSyntax(vis, style, name, matcher, rhs, sp)
}

project_syntax_header : (U.TokenTable, List<Int>, ByteSpan) -> (A.SyntaxStyle, A.SpannedName)
project_syntax_header (tokens, idxs, sp) = match drop_leading_syntax_keywords((tokens, idxs)) {
    Nil => (A.SyntaxPrefix, A.SpannedName("", sp, A.SourceContext))
    Cons(first, rest) => classify_syntax_header((tokens, idxs, first, rest, sp))
}

classify_syntax_header : (U.TokenTable, List<Int>, A.SpannedName, List<A.SpannedName>, ByteSpan) -> (A.SyntaxStyle, A.SpannedName)
classify_syntax_header (tokens, idxs, first, rest, sp) = {
    let A.SpannedName(w, _, _) = first
    match S.equal((w, "infix")) {
        true => (A.SyntaxInfix(U.find_infix_op((tokens, idxs))), U.first_spanned((rest, sp)))
        false => match S.equal((w, "suffix")) {
            true => (A.SyntaxSuffix, U.first_spanned((rest, sp)))
            false => project_syntax_header_more((w, first, rest, sp))
        }
    }
}

project_syntax_header_more : (String, A.SpannedName, List<A.SpannedName>, ByteSpan) -> (A.SyntaxStyle, A.SpannedName)
project_syntax_header_more (w, first, rest, sp) = match S.equal((w, "operand_first")) {
    true => (A.SyntaxOperandFirst, U.first_spanned((rest, sp)))
    false => project_syntax_header_tail((w, first, rest, sp))
}

project_syntax_header_tail : (String, A.SpannedName, List<A.SpannedName>, ByteSpan) -> (A.SyntaxStyle, A.SpannedName)
project_syntax_header_tail (w, first, rest, sp) = match S.equal((w, "declaration")) {
    true => (A.SyntaxDeclarationStyle, U.first_spanned((rest, sp)))
    false => match S.equal((w, "derive")) {
        true => (A.SyntaxDeriveStyle, U.first_spanned((rest, sp)))
        false => (A.SyntaxPrefix, first)
    }
}

drop_leading_syntax_keywords : (U.TokenTable, List<Int>) -> List<A.SpannedName>
drop_leading_syntax_keywords (tokens, idxs) = match idxs {
    Nil => Nil
    Cons(i, rest) => match U.token_is_tag((tokens, i, "Pub")) {
        true => drop_leading_syntax_keywords((tokens, rest))
        false => match U.token_is_tag((tokens, i, "SyntaxKeyword")) {
            true => U.collect_name_tokens((tokens, rest))
            false => drop_leading_syntax_keywords((tokens, rest))
        }
    }
}

syntax_matcher_elements : (U.TokenTable, List<C.ConcreteElement>, ByteSpan, A.SyntaxStyle) -> List<C.ConcreteElement>
syntax_matcher_elements (tokens, elems, head_span, style) = match style {
    A.SyntaxPrefix => take_matcher_elements((tokens, after_syntax_head((tokens, elems, head_span)), Nil))
    _ => {
        let after_head = after_syntax_head((tokens, elems, head_span))
        take_matcher_elements((tokens, drop_direct_token((tokens, after_head, "RightParen")), Nil))
    }
}

after_syntax_head : (U.TokenTable, List<C.ConcreteElement>, ByteSpan) -> List<C.ConcreteElement>
after_syntax_head (tokens, elems, head_span) = match elems {
    Nil => Nil
    Cons(C.TokenIndex(i), rest) => {
        let ByteSpan(head, _) = head_span
        let ByteSpan(found, _) = U.token_span_at((tokens, i))
        match I.equal((head, found)) {
            true => rest
            false => after_syntax_head((tokens, rest, head_span))
        }
    }
    Cons(_, rest) => after_syntax_head((tokens, rest, head_span))
}

drop_direct_token : (U.TokenTable, List<C.ConcreteElement>, String) -> List<C.ConcreteElement>
drop_direct_token (tokens, elems, tag) = match elems {
    Cons(C.TokenIndex(i), rest) => match U.token_is_tag((tokens, i, tag)) {
        true => rest
        false => elems
    }
    _ => elems
}

take_matcher_elements : (U.TokenTable, List<C.ConcreteElement>, List<C.ConcreteElement>) -> List<C.ConcreteElement>
take_matcher_elements (tokens, elems, acc) = match elems {
    Nil => reverse(acc)
    Cons(elem, rest) => match elem {
        C.TokenIndex(i) => match U.token_is_tag((tokens, i, "FatArrow")) {
            true => reverse(acc)
            false => take_matcher_elements((tokens, rest, Cons(elem, acc)))
        }
        C.Node(C.ConcreteNode(C.SyntaxMatcherSequence, body)) => take_matcher_elements((tokens, append((body, rest)), acc))
        _ => take_matcher_elements((tokens, rest, Cons(elem, acc)))
    }
}

project_matcher_parts : (U.TokenTable, C.ConcreteNode) -> List<A.SyntaxMatcherPart>
project_matcher_parts (tokens, node) = {
    let C.ConcreteNode(_, elems) = node
    reverse(project_matcher_elems_acc((tokens, elems, Nil)))
}

project_matcher_elems_acc : (U.TokenTable, List<C.ConcreteElement>, List<A.SyntaxMatcherPart>) -> List<A.SyntaxMatcherPart>
project_matcher_elems_acc (tokens, elems, acc) = match elems {
    Nil => acc
    Cons(elem, rest) => match elem {
        C.TokenIndex(i) => project_matcher_elems_acc((tokens, rest, Cons(A.MatcherLiteral(U.token_kind_at((tokens, i)), U.token_span_at((tokens, i))), acc)))
        C.Node(n) => project_matcher_elems_acc((tokens, rest, Cons(project_matcher_node((tokens, n)), acc)))
        _ => project_matcher_elems_acc((tokens, rest, acc))
    }
}

project_matcher_node : (U.TokenTable, C.ConcreteNode) -> A.SyntaxMatcherPart
project_matcher_node (tokens, node) = {
    let C.ConcreteNode(kind, elems) = node
    let k = C.node_kind_name(kind)
    let sp = U.node_span((tokens, node))
    match S.equal((k, "SyntaxCapture")) {
        true => project_syntax_capture((tokens, U.child_tokens(elems), sp))
        false => match S.equal((k, "SyntaxMatcherRepeat")) {
            true => {
                let body = drop_direct_token((tokens, drop_direct_token((tokens, elems, "Dollar")), "LeftParen"))
                project_matcher_repeat((tokens, body, Nil, sp))
            }
            false => A.MatcherGroup(project_matcher_parts((tokens, node)), sp)
        }
    }
}

project_syntax_capture : (U.TokenTable, List<Int>, ByteSpan) -> A.SyntaxMatcherPart
project_syntax_capture (tokens, idxs, sp) = match idxs {
    Cons(_, Cons(name_idx, Cons(_, Cons(cat_idx, _)))) => {
        let cap_name = match T.metaname_spelling(U.token_kind_at((tokens, name_idx))) {
            Some(w) => U.token_name((tokens, name_idx, w))
            None => A.SpannedName("", sp, A.SourceContext)
        }
        let cat = match U.token_is_tag((tokens, cat_idx, "Type")) {
            true => A.CaptureType
            false => match U.token_text((tokens, cat_idx)) {
                Some(w) => capture_category_of(U.token_name((tokens, cat_idx, w)))
                None => A.CaptureExpr
            }
        }
        A.MatcherCapture(cap_name, cat, sp)
    }
    _ => {
        let names = U.collect_name_tokens((tokens, idxs))
        let cap_name = U.first_spanned((names, sp))
        let cat = match U.has_token_tag((tokens, idxs, "Type")) {
            true => A.CaptureType
            false => capture_category_of(U.second_spanned((names, sp)))
        }
        A.MatcherCapture(cap_name, cat, sp)
    }
}

project_matcher_repeat : (U.TokenTable, List<C.ConcreteElement>, List<C.ConcreteElement>, ByteSpan) -> A.SyntaxMatcherPart
project_matcher_repeat (tokens, elems, acc, sp) = match elems {
    Nil => A.MatcherRepeat(Nil, None, false, sp)
    Cons(elem, rest) => match elem {
        C.TokenIndex(i) => match U.token_is_tag((tokens, i, "RightParen")) {
            true => {
                let body = project_matcher_elems_acc((tokens, reverse(acc), Nil))
                project_matcher_quantifier((tokens, reverse(body), U.child_tokens(rest), sp))
            }
            false => project_matcher_repeat((tokens, rest, Cons(elem, acc), sp))
        }
        _ => project_matcher_repeat((tokens, rest, Cons(elem, acc), sp))
    }
}

project_matcher_quantifier : (U.TokenTable, List<A.SyntaxMatcherPart>, List<Int>, ByteSpan) -> A.SyntaxMatcherPart
project_matcher_quantifier (tokens, body, idxs, sp) = match idxs {
    Cons(i, Cons(q, _)) => A.MatcherRepeat(body, Some(U.token_kind_at((tokens, i))), U.token_is_tag((tokens, q, "Plus")), sp)
    Cons(q, Nil) => match U.token_kind_at((tokens, q)) {
        T.Question => A.MatcherOptional(body, sp)
        T.Plus => A.MatcherRepeat(body, None, true, sp)
        _ => A.MatcherRepeat(body, None, false, sp)
    }
    Nil => A.MatcherRepeat(body, None, false, sp)
}

capture_category_of : A.SpannedName -> A.SyntaxCaptureCategory
capture_category_of (A.SpannedName(w, _, _)) = match S.equal((w, "ident")) {
    true => A.CaptureIdent
    false => match S.equal((w, "type")) {
        true => A.CaptureType
        false => capture_category_rest(w)
    }
}

capture_category_rest : String -> A.SyntaxCaptureCategory
capture_category_rest w = match S.equal((w, "block")) {
    true => A.CaptureBlock
    false => match S.equal((w, "pattern")) {
        true => A.CapturePattern
        false => capture_category_tail(w)
    }
}

capture_category_tail : String -> A.SyntaxCaptureCategory
capture_category_tail w = match S.equal((w, "declaration")) {
    true => A.CaptureDeclaration
    false => A.CaptureExpr
}

project_decl_syntax_invocation : (U.TokenTable, C.ConcreteNode) -> A.Decl
project_decl_syntax_invocation (tokens, node) = {
    let C.ConcreteNode(_, elems) = node
    let sp = U.node_span((tokens, node))
    let head = U.first_spanned((U.collect_name_tokens((tokens, U.child_tokens(elems))), sp))
    let args = PE.project_matched_arguments((tokens, U.child_nodes(elems)))
    A.DeclSyntaxInvocation(head, args, sp)
}

pub project_declaration_fragment : C.Parsed -> Option<A.Decl>
project_declaration_fragment parsed = match project(parsed) {
    Projected(m) => single_projected_declaration(m)
    ProjectionFailed(_) => None
}

single_projected_declaration : A.SurfaceModule -> Option<A.Decl>
single_projected_declaration (A.SurfaceModule(A.ModuleHeader(None, Nil), declarations, _)) = match declarations {
    Cons(decl, Nil) => Some(decl)
    _ => None
}
single_projected_declaration _ = None
