//! Pure structured diagnostic tests for all required ResolveDiagnostic reason codes.
import @builtin.string as S
import @std.core.option (Option, None, Some)
import @std.data.list (List, Nil, Cons)
import @stage1.source (ByteSpan)
import @stage1.surface.ast as A
import @stage1.module.header (RootedModule)
import @stage1.resolve.ids as ID
import @stage1.resolve.resolved as R
import @stage1.resolve.resolve (resolve_module)

both : (Bool, Bool) -> Bool
both (true, true) = true
both _ = false

sn : String -> A.SpannedName
sn w = A.SpannedName(w, ByteSpan(1, 2), A.SourceContext)

sp : Unit -> ByteSpan
sp () = ByteSpan(1, 2)

mod_of : (List<A.ImportDecl>, List<A.Decl>) -> A.SurfaceModule
mod_of (imps, decls) = A.SurfaceModule(A.ModuleHeader(Some(sp ()), imps), decls, sp ())

has_reason : (A.SurfaceModule, List<ID.ModuleSummary>, String) -> Bool
has_reason (m, deps, expected) = match resolve_module((ID.ModuleId(1), m, Nil, deps)) {
    R.Resolved(_) => false
    R.ResolveFailed(diags) => list_has_reason((diags, expected))
}

list_has_reason : (List<R.ResolveDiagnostic>, String) -> Bool
list_has_reason (diags, expected) = match diags {
    Nil => false
    Cons(d, rest) => {
        let r = match d {
            R.ResolveDiagnostic(code, _, _, _) => code
            R.ResolveDiagnosticAt(code, _, _, _, _) => code
        }
        match S.equal((r, expected)) {
            true => true
            false => list_has_reason((rest, expected))
        }
    }
}

mk_dep : Unit -> List<ID.ModuleSummary>
mk_dep () = {
    let z = ByteSpan(0, 0)
    let m2 = ID.ModuleId(2)
    let tid = ID.NominalId(m2, 1, false)
    let tc = ID.ConstructorExport("Secret", ID.ConstructorId(tid, 0), tid, false, z)
    let tn = ID.NominalExport("Secret", tid, true, Nil, Cons(tc, Nil), ID.OrdinaryNominal, z)
    let g = ID.GlobalExport("foo", ID.BinderId(m2, 1), z)
    Cons(ID.ModuleSummary(m2, RootedModule("", Cons("dep", Nil)), Cons(tn, Nil), Cons(tc, Nil), Nil, Nil, Nil, Cons(g, Nil), Nil, Nil), Nil)
}

dep_path : Unit -> A.ModulePath
dep_path () = A.RelativePath(Cons(sn("dep"), Nil), sp ())

test_import_diags : Unit -> Bool
test_import_diags () = {
    let dep = mk_dep ()
    let imp_d = A.ImportDecl(false, dep_path (), A.CompleteImport(sn("D")), sp ())
    let d1 = has_reason((mod_of((Cons(imp_d, Cons(imp_d, Nil)), Nil)), dep, "resolve.duplicate-module-alias"))
    let imp_foo = A.ImportDecl(false, dep_path (), A.TargetedImport(Cons(A.ImportName(sn("foo"), None, sp ()), Nil)), sp ())
    let g_foo = A.DeclGlobal(A.Private, A.EquationalPresentation, sn("foo"), Nil, false, A.TypePrimitive(A.PrimInt, sp ()), Nil, A.Contract(None, None, Nil, None), Nil, sp ())
    let d2 = has_reason((mod_of((Cons(imp_foo, Nil), Cons(g_foo, Nil))), dep, "resolve.import-conflict"))
    let imp_miss = A.ImportDecl(false, dep_path (), A.TargetedImport(Cons(A.ImportName(sn("missing"), None, sp ()), Nil)), sp ())
    let d3 = has_reason((mod_of((Cons(imp_miss, Nil), Nil)), dep, "resolve.unavailable-export"))
    let imp_opq = A.ImportDecl(false, dep_path (), A.TargetedImport(Cons(A.ImportName(sn("Secret"), None, sp ()), Nil)), sp ())
    let call_opq = A.DeclGlobal(A.Private, A.EquationalPresentation, sn("f"), Nil, false, A.TypePrimitive(A.PrimInt, sp ()), Nil, A.Contract(None, None, Nil, None), Cons(A.Equation(sn("f"), Nil, A.ExprVar(A.Qualified(sn("D"), sn("Secret"), sp ())), sp ()), Nil), sp ())
    let d4 = has_reason((mod_of((Cons(imp_d, Nil), Cons(call_opq, Nil))), dep, "resolve.opaque-constructor"))
    let imp_bad_if = A.ImportDecl(false, dep_path (), A.TargetedImport(Cons(A.ImportImpl(sn("Secret"), sp ()), Nil)), sp ())
    let d5 = has_reason((mod_of((Cons(imp_bad_if, Nil), Nil)), dep, "resolve.interface-kind"))
    let call_unk = A.DeclGlobal(A.Private, A.EquationalPresentation, sn("f"), Nil, false, A.TypePrimitive(A.PrimInt, sp ()), Nil, A.Contract(None, None, Nil, None), Cons(A.Equation(sn("f"), Nil, A.ExprVar(A.Unqualified(sn("nope"))), sp ()), Nil), sp ())
    let d6 = has_reason((mod_of((Nil, Cons(call_unk, Nil))), Nil, "resolve.unknown-name"))
    both((both((d1, d2)), both((both((d3, d4)), both((d5, d6))))))
}

test_decl_diags : Unit -> Bool
test_decl_diags () = {
    let t1 = A.DeclType(A.Private, A.UsageUnrestricted, sn("T"), Nil, Nil, Nil, sp ())
    let d1 = has_reason((mod_of((Nil, Cons(t1, Cons(t1, Nil)))), Nil, "resolve.duplicate-type"))
    let g1 = A.DeclGlobal(A.Private, A.EquationalPresentation, sn("g"), Nil, false, A.TypePrimitive(A.PrimInt, sp ()), Nil, A.Contract(None, None, Nil, None), Nil, sp ())
    let d2 = has_reason((mod_of((Nil, Cons(g1, Cons(g1, Nil)))), Nil, "resolve.duplicate-global"))
    let tp_a = A.TypeParam(sn("A"), None, sp ())
    let tp_b = A.TypeParam(sn("B"), None, sp ())
    let t_dup_p = A.DeclType(A.Private, A.UsageUnrestricted, sn("P"), Cons(tp_a, Cons(tp_a, Nil)), Nil, Nil, sp ())
    let d3 = has_reason((mod_of((Nil, Cons(t_dup_p, Nil))), Nil, "resolve.duplicate-type-parameter"))
    let ty_a = A.TypeNamed(A.Unqualified(sn("A")), Nil, sp ())
    let g_unused = A.DeclGlobal(A.Private, A.EquationalPresentation, sn("u"), Cons(tp_a, Cons(tp_b, Nil)), true, ty_a, Nil, A.Contract(None, None, Nil, None), Nil, sp ())
    let d4 = has_reason((mod_of((Nil, Cons(g_unused, Nil))), Nil, "resolve.unused-type-parameter"))
    let ty_miss = A.TypeNamed(A.Unqualified(sn("Missing")), Nil, sp ())
    let g_unk = A.DeclGlobal(A.Private, A.EquationalPresentation, sn("k"), Cons(tp_a, Nil), true, ty_miss, Nil, A.Contract(None, None, Nil, None), Nil, sp ())
    let d5 = has_reason((mod_of((Nil, Cons(g_unk, Nil))), Nil, "resolve.unknown-type"))
    let iface = A.DeclInterface(A.Private, sn("Eq"), Cons(tp_a, Nil), None, Nil, Nil, Nil, sp ())
    let g_kind = A.DeclGlobal(A.Private, A.EquationalPresentation, sn("q"), Nil, true, A.TypeNamed(A.Unqualified(sn("Eq")), Nil, sp ()), Nil, A.Contract(None, None, Nil, None), Nil, sp ())
    let d6 = has_reason((mod_of((Nil, Cons(iface, Cons(g_kind, Nil)))), Nil, "resolve.type-kind"))
    let nt_bad = A.DeclNewtype(A.Private, A.UsageUnrestricted, sn("Id"), Nil, sn("Wrong"), A.TypePrimitive(A.PrimInt, sp ()), Nil, sp ())
    let d7 = has_reason((mod_of((Nil, Cons(nt_bad, Nil))), Nil, "resolve.newtype-constructor-name"))
    both((both((both((d1, d2)), both((d3, d4)))), both((both((d5, d6)), d7))))
}

main : Unit -> Bool
main () = both((test_import_diags (), test_decl_diags ()))
