//! Source-level admission for the local program entry before Core linking.
import @builtin.string as S
import @std.core.option (Option, None, Some)
import @std.data.list (List, Nil, Cons, append)
import @stage1.source (ByteSpan)
import @stage1.surface.ast as A
import @stage1.resolve.ids as ID
import @stage1.resolve.resolved as R
import @stage1.types.ty as T
import @stage1.types.unify as U
import @stage1.types.foreign as FR
import @stage1.core.core as C

main_name_span : (List<A.Decl>, ByteSpan) -> ByteSpan
main_name_span (decls, fallback) = match decls {
    Nil => fallback
    Cons(decl, rest) => match own_main_span(decl) {
        Some(sp) => sp
        None => main_name_span((rest, fallback))
    }
}

own_main_span : A.Decl -> Option<ByteSpan>
own_main_span decl = match decl {
    A.DeclGlobal(_, _, name, _, _, _, _, _, _, _) => {
        let A.SpannedName(text, sp, _) = name
        match S.equal((text, "main")) {
            true => Some(sp)
            false => None
        }
    }
    _ => None
}

entry_result_open : T.Ty -> Bool
entry_result_open ty = match ty {
    T.TyVar(_) => true
    T.TyMeta(_) => true
    T.TyNominal(_, args) => entry_types_open(args)
    T.TyApp(head, args) => entry_types_open(Cons(head, args))
    T.TyTuple(items) => entry_types_open(items)
    T.TyQualified(inner, _, _) => entry_result_open(inner)
    T.TyFun(dom, cod, T.EffectRowTy(effects, tail), _) => match tail {
        Some(_) => true
        None => entry_types_open(Cons(dom, Cons(cod, effect_argument_types(effects))))
    }
    T.TyTrace(atoms) => trace_open(atoms)
    T.TyDimension(terms) => dimension_open(terms)
    _ => false
}

trace_open : List<T.TraceAtom> -> Bool
trace_open atoms = match atoms {
    Nil => false
    Cons(T.TraceEvent(_), rest) => trace_open(rest)
    Cons(_, _) => true
}

dimension_open : List<(T.DimensionAtom, Int)> -> Bool
dimension_open terms = match terms {
    Nil => false
    Cons((T.DimensionUnit(_), _), rest) => dimension_open(rest)
    Cons(_, _) => true
}

entry_types_open : List<T.Ty> -> Bool
entry_types_open tys = match tys {
    Nil => false
    Cons(ty, rest) => match entry_result_open(ty) {
        true => true
        false => entry_types_open(rest)
    }
}

effect_argument_types : List<T.EffectInstanceTy> -> List<T.Ty>
effect_argument_types effects = match effects {
    Nil => Nil
    Cons(T.EffectInstanceTy(_, args), rest) => append((args, effect_argument_types(rest)))
}

entry_result_reason : (T.Ty, List<T.ConstraintTy>, List<R.ResolvedRequirement>) -> Option<String>
entry_result_reason (result, constraints, requirements) = match entry_result_open(result) {
    true => Some("entry.main-open-result")
    false => match (constraints, requirements) {
        (Nil, Nil) => None
        _ => Some("entry.main-constrained")
    }
}

entry_function_reason : (T.Ty, T.Ty, T.EffectRowTy, List<T.ConstraintTy>, List<R.ResolvedRequirement>, List<C.CoreForeignSymbol>) -> Option<String>
entry_function_reason (dom, result, row, constraints, requirements, symbols) = match U.ty_equal((dom, T.ty_unit ())) {
    false => Some("entry.main-domain")
    true => match FR.native_entry_row((row, symbols)) {
        true => entry_result_reason((result, constraints, requirements))
        false => Some("entry.main-effects")
    }
}

entry_scheme_reason : (List<ID.TypeVarRecord>, R.ResolvedType, List<R.ResolvedRequirement>, List<C.CoreForeignSymbol>) -> Option<String>
entry_scheme_reason (tvs, rty, reqs, symbols) = match tvs {
    Cons(_, _) => Some("entry.main-polymorphic")
    Nil => {
        let (qualified, ty) = U.split_resolved_qualified(rty)
        match ty {
            T.TyFun(dom, cod, row, _) => entry_function_reason((dom, cod, row, qualified, reqs, symbols))
            _ => Some("entry.main-domain")
        }
    }
}

type MainSearch =
    NoLocalMain
    | MainScheme(List<ID.TypeVarRecord>, R.ResolvedType, List<R.ResolvedRequirement>, ByteSpan)

find_local_main : List<R.ResolvedDecl> -> MainSearch
find_local_main decls = match decls {
    Nil => NoLocalMain
    Cons(decl, rest) => match local_main_in_decl(decl) {
        NoLocalMain => find_local_main(rest)
        found => found
    }
}

local_main_in_decl : R.ResolvedDecl -> MainSearch
local_main_in_decl decl = match decl {
    R.RDeclGlobal(_, _, _, name, tvs, ty, reqs, _, _, _, sp) => match S.equal((name, "main")) {
        true => MainScheme(tvs, ty, reqs, sp)
        false => NoLocalMain
    }
    _ => NoLocalMain
}

/// Checks the source scheme, before the loader consumes its lowered Core fragment.
pub source_entry_failure : (List<R.ResolvedDecl>, List<A.Decl>, ByteSpan, List<C.CoreForeignSymbol>) -> Option<(String, ByteSpan)>
source_entry_failure (decls, source_decls, file_span, symbols) = match find_local_main(decls) {
    NoLocalMain => Some(("entry.missing-main", file_span))
    MainScheme(tvs, ty, reqs, sp) => match entry_scheme_reason((tvs, ty, reqs, symbols)) {
        None => None
        Some(reason) => Some((reason, main_name_span((source_decls, sp))))
    }
}
