//! Pure tests for interface constraint satisfaction and named source holes (AD-0006).
import @builtin.string as S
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

all_true : List<Bool> -> Bool
all_true xs = match xs {
    Nil => true
    Cons(x, rest) => both((x, all_true(rest)))
}

check_src : String -> MC.CheckOutcome
check_src src = match project(parse(lex_string(src))) {
    ProjectionFailed(_) => MC.CheckFailed(Nil)
    Projected(m) => match resolve_module((ID.ModuleId(1), m, Nil, Nil)) {
        R.ResolveFailed(_) => MC.CheckFailed(Nil)
        R.Resolved(rm) => MC.check_resolved_module((EntryModule("main"), rm, Nil))
    }
}

has_code : (MC.CheckOutcome, String) -> Bool
has_code (out, code) = match out {
    MC.Checked(_) => false
    MC.CheckFailed(ds) => list_has_code((ds, code))
}

list_has_code : (List<T.TypeDiagnostic>, String) -> Bool
list_has_code (ds, code) = match ds {
    Nil => false
    Cons(d, rest) => {
        let T.TypeDiagnostic(c, _, _, _, _, _) = d
        match S.equal((c, code)) {
            true => true
            false => list_has_code((rest, code))
        }
    }
}

is_checked_and_valid : MC.CheckOutcome -> Bool
is_checked_and_valid out = match out {
    MC.CheckFailed(_) => false
    MC.Checked(exp) => {
        let E.CheckedModuleExport(_, _, _, _, _, _, _, _, _, frag) = exp
        match L.link_and_validate((Cons(frag, Nil), true)) {
            V.Validated(_) => true
            V.ValidationFailed(_) => false
        }
    }
}

main : Unit -> Bool
main () = {
    // 1. Interface + impl satisfies method constraint
    let ok_iface = "no prelude\ninterface Show<A> {\n    show : A -> Int\n}\nimpl Show<Int> {\n    show x = x\n}\nf : Int -> Int\nf n = show n\n"
    let t1 = is_checked_and_valid(check_src(ok_iface))

    // 2. Missing impl rejected with `type.unsatisfied-constraint`
    let bad_iface = "no prelude\ninterface Show<A> {\n    show : A -> Int\n}\nf : Bool -> Int\nf b = show b\n"
    let t2 = has_code((check_src(bad_iface), "type.unsatisfied-constraint"))

    // 3. Named source hole checks against expected type and validates
    let ok_hole = "no prelude\nf : Int -> Int\nf x = ?todo\n"
    let t3 = is_checked_and_valid(check_src(ok_hole))

    all_true(Cons(t1, Cons(t2, Cons(t3, Nil))))
}
