//! Pure soundness regression tests for Stage-1 propositions, logical sorts, contracts, and `unsafe assume`.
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
    let t_unbound_eq = fails_with(("no prelude\nf : Int -> Int ensures not arg = arg\nf x = x\n", "contract.postcondition"))
    let t_hetero_eq = fails_with(("no prelude\nf : Int -> Int ensures not true = 1\nf x = x\n", "contract.fragment"))
    let t_deep_box = fails_with(("no prelude\ntype Box<A> = Box(A)\nf : Box<Box<Box<Box<String>>>> -> Bool ensures true\nf _ = true\n", "contract.fragment"))
    let t_main_pre = fails_with(("no prelude\nmain : Unit -> Bool requires false\nmain () = true\n", "contract.precondition"))
    both((both((t_unbound_eq, t_hetero_eq)), both((t_deep_box, t_main_pre))))
}

pub check_assumptions_and_preconditions : Unit -> Bool
check_assumptions_and_preconditions () = {
    let t_letrec_pre = fails_with(("no prelude\nf : Bool -> Bool requires arg = true\nf x = x\ng : Unit -> Bool\ng () = {\n    let rec h : Unit -> Bool = fn(ignored) {\n        f(false)\n    }\n    h(())\n}\n", "contract.precondition"))
    let t_impl_assume = denied_under_strict("no prelude\nlaw Dummy<T>(f : T -> T) = forall (x : T). f(x) = x\ninterface I<T> {\n    op : T -> T\n    law Dummy<T>(op)\n}\nimpl I<Int> {\n    op x = 0\n    unsafe assume Dummy<Int>(op)\n}\n")
    let t_block_wf = fails_with(("no prelude\nf : Unit -> Unit\nf () = {\n    unsafe assume 1\n    ()\n}\n", "contract.fragment"))
    both((both((t_letrec_pre, t_impl_assume)), t_block_wf))
}
