//! Pure end-to-end test for structured TypeDiagnostic reason codes and expected/found types (AD-0006).
import @builtin.string as S
import @std.core.option (None, Some)
import @std.data.list (List, Nil, Cons)
import @stage1.lex.lexer (lex_string)
import @stage1.parse.parser (parse)
import @stage1.surface.project (Projected, ProjectionFailed, project)
import @stage1.module.header (EntryModule)
import @stage1.resolve.ids as ID
import @stage1.resolve.resolved as R
import @stage1.resolve.resolve (resolve_module)
import @stage1.types.ty as T
import @stage1.types.env as E
import @stage1.types.module_check as MC
import @stage1.core.link as L
import @stage1.core.validate as V

both : (Bool, Bool) -> Bool
both (true, true) = true
both _ = false

check_src : String -> MC.CheckOutcome
check_src src = match project(parse(lex_string(src))) {
    ProjectionFailed(_) => MC.CheckFailed(Nil)
    Projected(m) => match resolve_module((ID.ModuleId(1), m, Nil, Nil)) {
        R.ResolveFailed(_) => MC.CheckFailed(Nil)
        R.Resolved(rm) => MC.check_resolved_module((EntryModule("main"), rm, Nil))
    }
}

has_diag_code : (List<T.TypeDiagnostic>, String) -> Bool
has_diag_code (ds, code) = match ds {
    Nil => false
    Cons(d, rest) => {
        let T.TypeDiagnostic(c, _, _, _, _, _) = d
        match S.equal((c, code)) {
            true => true
            false => has_diag_code((rest, code))
        }
    }
}

has_expected_and_found : List<T.TypeDiagnostic> -> Bool
has_expected_and_found ds = match ds {
    Nil => false
    Cons(d, rest) => {
        let T.TypeDiagnostic(_, _, _, exp, fnd, _) = d
        match exp {
            Some(_) => match fnd {
                Some(_) => true
                None => has_expected_and_found(rest)
            }
            None => has_expected_and_found(rest)
        }
    }
}

main : Unit -> Bool
main () = {
    let bad_app_src = "no prelude\nf : Int -> Int\nf x = x 1\n"
    let ok_not_app = match check_src(bad_app_src) {
        MC.Checked(_) => false
        MC.CheckFailed(ds) => has_diag_code((ds, "type.not-applicable"))
    }
    let bad_arg_src = "no prelude\nf : Int -> Int\nf x = x\ng : Unit -> Int\ng () = f true\n"
    let ok_mismatch = match check_src(bad_arg_src) {
        MC.Checked(_) => false
        MC.CheckFailed(ds) => both((has_diag_code((ds, "type.mismatch")), has_expected_and_found(ds)))
    }
    let ok_hole = match check_src("f : Int -> Int\nf x = ?todo\n") {
        MC.CheckFailed(_) => false
        MC.Checked(exp) => {
            let E.CheckedModuleExport(_, _, _, _, _, _, _, _, _, frag, _) = exp
            match L.link_and_validate((Cons(frag, Nil), true)) {
                V.Validated(_) => true
                V.ValidationFailed(_) => false
            }
        }
    }
    both((both((ok_not_app, ok_mismatch)), ok_hole))
}
