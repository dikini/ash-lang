//! Pure tests for Stage-1 propositions, `law`/`prove`, callable contracts, and `--deny-assumed`.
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

has_type_reason : (List<T.TypeDiagnostic>, String) -> Bool
has_type_reason (ds, want) = match ds {
    Nil => false
    Cons(T.TypeDiagnostic(code, _, _, _, _, _), rest) => match S.equal((code, want)) {
        true => true
        false => has_type_reason((rest, want))
    }
}

has_val_reason : (List<V.CoreValidationError>, String) -> Bool
has_val_reason (es, want) = match es {
    Nil => false
    Cons(V.CoreValidationError(code, _, _), rest) => match S.equal((code, want)) {
        true => true
        false => has_val_reason((rest, want))
    }
}

check_src : String -> MC.CheckOutcome
check_src src = match project(parse(lex_string(src))) {
    ProjectionFailed(_) => MC.CheckFailed(Nil)
    Projected(m) => match resolve_module((ID.ModuleId(1), m, Nil, Nil)) {
        R.ResolveFailed(_) => MC.CheckFailed(Nil)
        R.Resolved(rm) => MC.check_resolved_module((EntryModule("main"), rm, Nil))
    }
}

ok_checked : String -> Bool
ok_checked src = match check_src(src) {
    MC.Checked(_) => true
    MC.CheckFailed(_) => false
}

fails_with : (String, String) -> Bool
fails_with (src, reason) = match check_src(src) {
    MC.Checked(_) => false
    MC.CheckFailed(ds) => has_type_reason((ds, reason))
}

denied_under_strict : String -> Bool
denied_under_strict src = match check_src(src) {
    MC.CheckFailed(_) => false
    MC.Checked(exp) => {
        let E.CheckedModuleExport(_, _, _, _, _, _, _, _, _, frag, _) = exp
        let allowed = match L.link_and_validate((Cons(frag, Nil), false)) {
            V.Validated(_) => true
            V.ValidationFailed(_) => false
        }
        let denied = match L.link_and_validate((Cons(frag, Nil), true)) {
            V.Validated(_) => false
            V.ValidationFailed(es) => has_val_reason((es, "contract.assumed"))
        }
        both((allowed, denied))
    }
}

main : Unit -> Bool
main () = {
    let t_law_ok = ok_checked("no prelude\ntype B = A\n    | C\nflip : B -> B\nflip x = match x {\n    A => C\n    C => A\n}\nlaw Inv(f : B -> B) = forall (x : B). f(f(x)) = x\nprove inv = Inv(flip)\n")
    let t_law_open = fails_with(("no prelude\ntype B = A\n    | C\nid : B -> B\nid x = A\nlaw Inv(f : B -> B) = forall (x : B). f(f(x)) = x\nprove inv = Inv(id)\n", "contract.law-open"))
    let t_law_assume = denied_under_strict("no prelude\ntype B = A\n    | C\nid : B -> B\nid x = A\nlaw Inv(f : B -> B) = forall (x : B). f(f(x)) = x\nunsafe assume inv = Inv(id)\n")
    let t_contract_ok = ok_checked("no prelude\nf : Bool -> Bool requires arg = true ensures result = true\nf x = x\ng : Unit -> Bool\ng () = f(true)\n")
    let a = both((both((t_law_ok, t_law_open)), both((t_law_assume, t_contract_ok))))
    a
}

pub test_callable_failures : Unit -> Bool
test_callable_failures () = {
    let t_post_fail = fails_with(("no prelude\nf : Bool -> Bool requires arg = true ensures result = false\nf x = x\n", "contract.postcondition"))
    let t_pre_fail = fails_with(("no prelude\nf : Bool -> Bool requires arg = true\nf x = x\ng : Unit -> Bool\ng () = f(false)\n", "contract.precondition"))
    let t_ens_assume = denied_under_strict("no prelude\nf : Bool -> Bool ensures result = true by unsafe assume\nf x = x\n")
    let t_frag = fails_with(("no prelude\nf : String -> String ensures true\nf x = x\n", "contract.fragment"))
    let b = both((both((t_post_fail, t_pre_fail)), both((t_ens_assume, t_frag))))
    b
}
