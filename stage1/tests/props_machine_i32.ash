//! Seeded pure-Ash property tests for @builtin.machine I32 round-trip, bounds, commutativity, and I32Failure effect rejection.
import @builtin.integer as I
import @builtin.string as S
import @std.core.option (Option, None, Some)
import @std.core.ord (Ordering, Lt, compare_int, sub_int, negate_int)
import @std.data.list (List, Nil, Cons)
import @stage1.source (ByteSpan)
import @stage1.lex.lexer (lex_string)
import @stage1.parse.parser (parse)
import @stage1.surface.project (Projected, ProjectionFailed, project)
import @stage1.module.header (EntryModule)
import @stage1.resolve.ids as ID
import @stage1.resolve.resolved as R
import @stage1.resolve.resolve (resolve_module)
import @stage1.types.ty as T
import @stage1.types.module_check as MC
import @stage1.eval.value as EV
import @stage1.eval.builtins as BI

both : (Bool, Bool) -> Bool
both (true, true) = true
both _ = false

rem_997 : Int -> Int
rem_997 n = match compare_int((n, 997)) {
    Lt => n
    _ => rem_997(sub_int((n, 997)))
}

next_seed : Int -> Int
next_seed s = rem_997(I.add((I.mul((s, 37)), 13)))

check_i32_trial : Int -> Bool
check_i32_trial seed = {
    let sp = ByteSpan(0, 1)
    let a = sub_int((seed, 500))
    let b = sub_int((next_seed(seed), 500))
    let va = EV.VMachineI32(a)
    let vb = EV.VMachineI32(b)
    let ok_rt = match BI.apply_builtin((EV.BMachineI32FromInt, EV.VInt(a), sp)) {
        BI.PrimOk(EV.VConstructor(_, Some(wrapped))) => match BI.apply_builtin((EV.BMachineI32ToInt, wrapped, sp)) {
            BI.PrimOk(EV.VInt(back)) => I.equal((a, back))
            _ => false
        }
        _ => false
    }
    let ok_comm = match BI.apply_builtin((EV.BMachineI32Add, EV.VTuple(Cons(va, Cons(vb, Nil))), sp)) {
        BI.PrimOk(r1) => match BI.apply_builtin((EV.BMachineI32Add, EV.VTuple(Cons(vb, Cons(va, Nil))), sp)) {
            BI.PrimOk(r2) => EV.value_equal((r1, r2))
            _ => false
        }
        _ => false
    }
    let big_pos = I.add((2147483648, seed))
    let big_neg = negate_int(I.add((2147483649, seed)))
    let ok_pos = match BI.apply_builtin((EV.BMachineI32FromInt, EV.VInt(big_pos), sp)) {
        BI.PrimOk(EV.VConstructor(cid, None)) => ID.constructor_id_equal((cid, ID.ConstructorId(ID.NominalId(ID.ModuleId(104), 16, false), 1)))
        _ => false
    }
    let ok_neg = match BI.apply_builtin((EV.BMachineI32FromInt, EV.VInt(big_neg), sp)) {
        BI.PrimOk(EV.VConstructor(cid, None)) => ID.constructor_id_equal((cid, ID.ConstructorId(ID.NominalId(ID.ModuleId(104), 16, false), 1)))
        _ => false
    }
    both((both((ok_rt, ok_comm)), both((ok_pos, ok_neg))))
}

run_trials : (Int, Int) -> Bool
run_trials (remaining, seed) = match I.equal((remaining, 0)) {
    true => true
    false => match check_i32_trial(seed) {
        true => run_trials((sub_int((remaining, 1)), next_seed(seed)))
        false => false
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

test_reject_unhandled_i32_failure : Unit -> Bool
test_reject_unhandled_i32_failure () = {
    let src = "no prelude\nimport @builtin.machine as M\nf : M.I32 -> M.I32\nf x = M.i32_checked_add((x, x))\n"
    match project(parse(lex_string(src))) {
        ProjectionFailed(_) => false
        Projected(surf) => match resolve_module((ID.ModuleId(1), surf, Nil, Nil)) {
            R.ResolveFailed(_) => false
            R.Resolved(rm) => match MC.check_resolved_module((EntryModule("bad.ash"), rm, Nil)) {
                MC.Checked(_) => false
                MC.CheckFailed(ds) => has_diag_code((ds, "type.effect-row-mismatch"))
            }
        }
    }
}

main : Unit -> Bool
main () = both((run_trials((16, 41)), test_reject_unhandled_i32_failure ()))
