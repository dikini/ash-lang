//! Pure end-to-end test for concrete interface method dispatch across multiple impls and transform preservation.
import @builtin.integer as I
import @std.core.option (Option, None, Some)
import @std.data.list (List, Nil, Cons)
import @stage1.lex.lexer (lex_string)
import @stage1.parse.parser (parse)
import @stage1.surface.ast as A
import @stage1.surface.project (Projected, ProjectionFailed, project)
import @stage1.module.header (EntryModule)
import @stage1.resolve.ids as ID
import @stage1.resolve.resolved as R
import @stage1.resolve.resolve (resolve_module)
import @stage1.types.module_check as MC
import @stage1.core.link as L
import @stage1.core.validate as Val
import @stage1.core.transform as TR
import @stage1.eval.value as EV
import @stage1.eval.machine as M

both : (Bool, Bool) -> Bool
both (true, true) = true
both _ = false

compile_src : String -> Option<Val.ValidatedCore>
compile_src src = match project(parse(lex_string(src))) {
    ProjectionFailed(_) => None
    Projected(surf) => resolve_and_validate(surf)
}

resolve_and_validate : A.SurfaceModule -> Option<Val.ValidatedCore>
resolve_and_validate surf = match resolve_module((ID.ModuleId(1), surf, Nil, Nil)) {
    R.ResolveFailed(_) => None
    R.Resolved(rm) => check_and_validate(rm)
}

check_and_validate : R.ResolvedModule -> Option<Val.ValidatedCore>
check_and_validate rm = match MC.check_resolved_module((EntryModule("t.ash"), rm, Nil)) {
    MC.CheckFailed(_) => None
    MC.Checked(exp) => match L.link_and_validate((MC.extract_fragments(Cons(exp, Nil)), true)) {
        Val.ValidationFailed(_) => None
        Val.Validated(vc) => Some(vc)
    }
}

eval_to_int : (Val.ValidatedCore, Int) -> Bool
eval_to_int (vc, expected) = match M.eval_main((vc, 500)) {
    M.MainEvalOk(EV.VInt(n), _, _, _) => I.equal((n, expected))
    _ => false
}

main : Unit -> Bool
main () = {
    let src = "no prelude\ninterface I<H> {\n    f : H -> Int\n}\nimpl I<Int> {\n    f k = k + 1\n}\nimpl I<Bool> {\n    f _ = 10\n}\nmain : Unit -> Int\nmain () = f 31 + f true\n"
    match compile_src(src) {
        None => false
        Some(vc) => {
            let ok1 = eval_to_int((vc, 42))
            let Val.ValidatedCore(prog) = vc
            let ok2 = match Val.validate_program((TR.simplify_core_identities(prog), true)) {
                Val.ValidationFailed(_) => false
                Val.Validated(vc2) => eval_to_int((vc2, 42))
            }
            both((ok1, ok2))
        }
    }
}
