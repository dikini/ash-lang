//! Admission and publication of checked syntax transformers.
import @builtin.integer as I
import @builtin.string as S
import @std.core.option (Option, None, Some)
import @std.data.list (List, Nil, Cons)
import @stage1.source (ByteSpan)
import @stage1.surface.ast as A
import @stage1.resolve.ids as ID
import @stage1.resolve.env as E
import @stage1.module.header (CanonicalModulePath)
import @stage1.types.ty as T
import @stage1.types.qual as Q
import @stage1.types.unify as U
import @stage1.types.compiler_syntax as CS
import @stage1.core.core as C
import @stage1.core.link as L
import @stage1.core.validate as Val
import @stage1.expand.syntax_env as SE
import @stage1.expand.transformer_core as TC

/// A compile-time entry from a checked defining module.
pub type Transformer = Transformer(SE.SyntaxId, ID.BinderId, Val.ValidatedCore, String)

pub type CheckedSyntax = CheckedSyntax(SE.DependencySyntaxTable, List<Transformer>, Int, String, SE.MatcherEnv, E.DefinitionView)

pub type SyntaxAdmission =
    SyntaxChecked(CheckedSyntax)
    | SyntaxInvalid(SE.SyntaxDiagnostic)

type Binding = Binding(SE.SyntaxId, ID.BinderId)

pub admit : (CanonicalModulePath, String, ID.ModuleId, List<A.Decl>, C.CoreModuleFragment, List<C.CoreModuleFragment>, SE.MatcherEnv, E.DefinitionView) -> SyntaxAdmission
admit (path, file, mid, decls, fragment, dependencies, matcher, view) = {
    let C.CoreModuleFragment(_, _, _, globals, _, _, _, _) = fragment
    let ID.ModuleId(module_num) = mid
    let initial = CheckSyntax(Nil, Nil)
    match collect((path, module_num, decls, globals, 1, initial)) {
        CheckFailed(diag) => SyntaxInvalid(diag)
        CheckSyntax(exports, bindings) => publish((path, file, exports, bindings, append_fragment((dependencies, fragment)), module_num, matcher, view))
    }
}

append_fragment : (List<C.CoreModuleFragment>, C.CoreModuleFragment) -> List<C.CoreModuleFragment>
append_fragment (dependencies, fragment) = match dependencies {
    Nil => Cons(fragment, Nil)
    Cons(dep, rest) => Cons(dep, append_fragment((rest, fragment)))
}

type CheckSyntax = CheckSyntax(List<SE.SyntaxExport>, List<Binding>)
    | CheckFailed(SE.SyntaxDiagnostic)

collect : (CanonicalModulePath, Int, List<A.Decl>, List<C.CoreGlobal>, Int, CheckSyntax) -> CheckSyntax
collect (path, mid, decls, globals, ordinal, checked) = match checked {
    CheckFailed(_) => checked
    CheckSyntax(_, _) => match decls {
        Nil => checked
        Cons(decl, rest) => {
            let sid = SE.SyntaxId(mid, ordinal)
            let next = collect_decl((path, sid, decl, globals, checked))
            collect((path, mid, rest, globals, I.add((ordinal, 1)), next))
        }
    }
}

collect_decl : (CanonicalModulePath, SE.SyntaxId, A.Decl, List<C.CoreGlobal>, CheckSyntax) -> CheckSyntax
collect_decl (path, sid, decl, globals, checked) = match decl {
    A.DeclSyntax(vis, style, name, parts, rhs, sp) => {
        let A.SpannedName(text, _, _) = name
        let export = SE.SyntaxExport(sid, path, style, text, parts, rhs, sp)
        check_export((checked, vis, export, globals))
    }
    _ => checked
}

check_export : (CheckSyntax, A.Visibility, SE.SyntaxExport, List<C.CoreGlobal>) -> CheckSyntax
check_export (checked, vis, export, globals) = match checked {
    CheckFailed(_) => checked
    CheckSyntax(exports, bindings) => {
        let SE.SyntaxExport(sid, _, _, _, _, rhs, _) = export
        let public_exports = match vis {
            A.Public => Cons(export, exports)
            _ => exports
        }
        match rhs {
            A.SyntaxTemplate(_, _) => CheckSyntax(public_exports, bindings)
            A.SyntaxTransformer(name, _) => check_binding((name, sid, public_exports, bindings, globals))
        }
    }
}

check_binding : (A.SpannedName, SE.SyntaxId, List<SE.SyntaxExport>, List<Binding>, List<C.CoreGlobal>) -> CheckSyntax
check_binding (spanned, sid, exports, bindings, globals) = {
    let A.SpannedName(name, sp, _) = spanned
    match find_global((name, globals)) {
        Some(id) => CheckSyntax(exports, Cons(Binding(sid, id), bindings))
        None => CheckFailed(SE.SyntaxDiagnostic("syntax.invalid-transformer", sp, Nil))
    }
}

find_global : (String, List<C.CoreGlobal>) -> Option<ID.BinderId>
find_global (name, globals) = match globals {
    Nil => None
    Cons(global, rest) => {
        let C.GlobalFields(id, text, scheme, _, _, _) = C.global_fields(global)
        match S.equal((text, name)) {
            false => find_global((name, rest))
            true => match admitted_scheme(scheme) {
                true => Some(id)
                false => None
            }
        }
    }
}

admitted_scheme : T.Scheme -> Bool
admitted_scheme (T.Scheme(Nil, Nil, ty)) = admits_transformer_type(ty)
admitted_scheme _ = false

admits_transformer_type : T.Ty -> Bool
admits_transformer_type ty = {
    let input = T.TyNominal(ID.syntax_nominal(7), Nil)
    let result = T.TyNominal(ID.syntax_nominal(23), Nil)
    match U.ty_equal((ty, T.ty_fun_pure((input, result)))) {
        true => true
        false => U.ty_equal((ty, T.TyFun(input, result, CS.ops_row (), Q.empty_authority ())))
    }
}

publish : (CanonicalModulePath, String, List<SE.SyntaxExport>, List<Binding>, List<C.CoreModuleFragment>, Int, SE.MatcherEnv, E.DefinitionView) -> SyntaxAdmission
publish (path, file, exports, bindings, fragments, owner, matcher, view) = match bindings {
    Nil => SyntaxChecked(CheckedSyntax(SE.DependencySyntaxTable(path, exports), Nil, owner, file, matcher, view))
    Cons(_, _) => publish_transformers((path, file, exports, bindings, fragments, owner, matcher, view))
}

publish_transformers : (CanonicalModulePath, String, List<SE.SyntaxExport>, List<Binding>, List<C.CoreModuleFragment>, Int, SE.MatcherEnv, E.DefinitionView) -> SyntaxAdmission
publish_transformers (path, file, exports, bindings, fragments, owner, matcher, view) = {
    let program = L.link_fragments(fragments)
    match entries((file, bindings, program, Nil)) {
        None => SyntaxInvalid(SE.SyntaxDiagnostic("syntax.invalid-transformer-core", ByteSpan(0, 0), Nil))
        Some(transforms) => SyntaxChecked(CheckedSyntax(SE.DependencySyntaxTable(path, exports), transforms, owner, file, matcher, view))
    }
}

entries : (String, List<Binding>, C.CoreProgram, List<Transformer>) -> Option<List<Transformer>>
entries (file, bindings, program, acc) = match bindings {
    Nil => Some(acc)
    Cons(Binding(sid, id), rest) => match Val.validate_program((TC.select((program, id)), true)) {
        Val.Validated(vc) => entries((file, rest, program, Cons(Transformer(sid, id, vc, file), acc)))
        Val.ValidationFailed(_) => None
    }
}

pub find_transformer : (SE.SyntaxId, List<CheckedSyntax>) -> Option<Transformer>
find_transformer (sid, modules) = match modules {
    Nil => None
    Cons(CheckedSyntax(_, transforms, _, _, _, _), rest) => match find_in_module((sid, transforms)) {
        None => find_transformer((sid, rest))
        found => found
    }
}

find_in_module : (SE.SyntaxId, List<Transformer>) -> Option<Transformer>
find_in_module (sid, transforms) = match transforms {
    Nil => None
    Cons(transformer, rest) => {
        let Transformer(other, _, _, _) = transformer
        match SE.syntax_id_equal((sid, other)) {
            true => Some(transformer)
            false => find_in_module((sid, rest))
        }
    }
}

pub definition_views : List<CheckedSyntax> -> List<E.DefinitionView>
definition_views modules = match modules {
    Nil => Nil
    Cons(CheckedSyntax(_, _, _, _, _, view), rest) => Cons(view, definition_views(rest))
}

pub matcher_views : List<CheckedSyntax> -> List<(Int, SE.MatcherEnv)>
matcher_views modules = match modules {
    Nil => Nil
    Cons(CheckedSyntax(_, _, owner, _, matcher, _), rest) => Cons((owner, matcher), matcher_views(rest))
}

pub module_files : List<CheckedSyntax> -> List<(Int, String)>
module_files modules = match modules {
    Nil => Nil
    Cons(CheckedSyntax(_, _, owner, file, _, _), rest) => Cons((owner, file), module_files(rest))
}
