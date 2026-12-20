//! Explicit first-order small-step evaluator machine over ValidatedCore (AD-0004, AD-0008).
import @builtin.integer as I
import @builtin.string as S
import @std.core.option (Option, None, Some)
import @std.core.ord (Ordering, Lt, Gt, compare_int, sub_int)
import @std.data.list (List, Nil, Cons, append, reverse)
import @stage1.source (ByteSpan)
import @stage1.surface.ast as A
import @stage1.resolve.ids as ID
import @stage1.types.ty as T
import @stage1.types.machine_u32 as U32
import @stage1.types.compiler_syntax as CS
import @std.data.int_map as Map
import @stage1.core.core as C
import @stage1.core.validate as Val
import @stage1.eval.value as V
import @stage1.eval.frame as F
import @stage1.eval.builtins as BI

/// Outcome of evaluating a validated program's `main` entry point.
pub type MainEvalOutcome =
    MainEvalOk(V.RuntimeValue, T.Ty, Int, Int)
    | MainEvalFailed(V.RuntimeFailure, Int, Int)
    | MainMissing

// --- Helper lookups ---

next_frame_high_water : (Int, Int, Int) -> Int
next_frame_high_water (depth, next, high_water) = match I.equal((depth, high_water)) {
    true => next
    false => high_water
}

bool_eq : (Bool, Bool) -> Bool
bool_eq (true, true) = true
bool_eq (false, false) = true
bool_eq _ = false

lookup_ctor_sig : (ID.ConstructorId, List<C.CoreCtorSig>) -> Option<C.CoreCtorSig>
lookup_ctor_sig (cid, xs) = match xs {
    Nil => None
    Cons(sig, rest) => {
        let C.CoreCtorSig(other, _, _, _) = sig
        match ID.constructor_id_equal((cid, other)) {
            true => Some(sig)
            false => lookup_ctor_sig((cid, rest))
        }
    }
}

ctor_takes_payload : (ID.ConstructorId, List<C.CoreCtorSig>) -> Bool
ctor_takes_payload (cid, ctors) = match lookup_ctor_sig((cid, ctors)) {
    Some(sig) => signature_takes_payload(sig)
    None => syntax_ctor_takes_payload(cid)
}

syntax_ctor_takes_payload : ID.ConstructorId -> Bool
syntax_ctor_takes_payload cid = {
    let ID.ConstructorId(ID.NominalId(module_id, _, _), _) = cid
    match ID.module_id_equal((module_id, ID.syntax_module_id ())) {
        false => false
        true => match lookup_ctor_sig((cid, CS.ctor_sigs ())) {
            None => false
            Some(sig) => signature_takes_payload(sig)
        }
    }
}

signature_takes_payload : C.CoreCtorSig -> Bool
signature_takes_payload (C.CoreCtorSig(_, _, payload, _)) = match payload {
    None => false
    Some(_) => true
}

// --- Pattern matching ---

match_pattern : (C.CorePattern, V.RuntimeValue, List<(ID.BinderId, V.RuntimeValue)>) -> Option<List<(ID.BinderId, V.RuntimeValue)>>
match_pattern (pat, val, binds) = match pat {
    C.CPatWildcard(_, _) => Some(binds)
    C.CPatBool(expected, _, _) => match val {
        V.VBool(actual) => match bool_eq((expected, actual)) {
            true => Some(binds)
            false => None
        }
        _ => None
    }
    C.CPatUnit(_, _) => match val {
        V.VUnit => Some(binds)
        _ => None
    }
    C.CPatVar(bid, _, _, _) => Some(Cons((bid, val), binds))
    C.CPatTuple(ps, _, _) => match val {
        V.VTuple(vs) => match_pattern_list((ps, vs, binds))
        _ => None
    }
    C.CPatConstructor(cid, subpats, _, _) => match_ctor_pattern((cid, subpats, val, binds))
}

match_ctor_pattern : (ID.ConstructorId, List<C.CorePattern>, V.RuntimeValue, List<(ID.BinderId, V.RuntimeValue)>) -> Option<List<(ID.BinderId, V.RuntimeValue)>>
match_ctor_pattern (cid, subpats, val, binds) = match val {
    V.VConstructor(vcid, payload_opt) => match ID.constructor_id_equal((cid, vcid)) {
        false => None
        true => match_ctor_payload((subpats, payload_opt, binds))
    }
    _ => None
}

match_ctor_payload_some : (List<C.CorePattern>, V.RuntimeValue, List<(ID.BinderId, V.RuntimeValue)>) -> Option<List<(ID.BinderId, V.RuntimeValue)>>
match_ctor_payload_some (subpats, pv, binds) = match subpats {
    Nil => None
    Cons(p0, rest) => match rest {
        Nil => match_pattern((p0, pv, binds))
        Cons(_, _) => match pv {
            V.VTuple(vs) => match_pattern_list((subpats, vs, binds))
            _ => None
        }
    }
}

match_ctor_payload : (List<C.CorePattern>, Option<V.RuntimeValue>, List<(ID.BinderId, V.RuntimeValue)>) -> Option<List<(ID.BinderId, V.RuntimeValue)>>
match_ctor_payload (subpats, payload_opt, binds) = match payload_opt {
    None => match subpats {
        Nil => Some(binds)
        Cons(_, _) => None
    }
    Some(pv) => match_ctor_payload_some((subpats, pv, binds))
}

match_pattern_list : (List<C.CorePattern>, List<V.RuntimeValue>, List<(ID.BinderId, V.RuntimeValue)>) -> Option<List<(ID.BinderId, V.RuntimeValue)>>
match_pattern_list (ps, vs, binds) = match ps {
    Nil => match vs {
        Nil => Some(binds)
        Cons(_, _) => None
    }
    Cons(p, pr) => match vs {
        Nil => None
        Cons(v, vr) => match match_pattern((p, v, binds)) {
            None => None
            Some(binds2) => match_pattern_list((pr, vr, binds2))
        }
    }
}

find_matching_arm : (List<C.CoreMatchArm>, V.RuntimeValue) -> Option<(C.CoreExpr, List<(ID.BinderId, V.RuntimeValue)>)>
find_matching_arm (arms, val) = match arms {
    Nil => None
    Cons(arm, rest) => {
        let C.CoreMatchArm(pat, body, _) = arm
        match match_pattern((pat, val, Nil)) {
            Some(binds) => Some((body, binds))
            None => find_matching_arm((rest, val))
        }
    }
}

// --- Explicit machine transitions (small-step, left-to-right, AD-0004 / AD-0008) ---

type StepResult =
    StepContinue(F.MachineState)
    | StepDone(V.RuntimeValue, Int, Int)
    | StepFail(V.RuntimeFailure, Int, Int)

type EitherVal =
    ValOk(V.RuntimeValue)
    | ValErr(V.RuntimeFailure)

eval_core_value : (C.CoreValue, V.Env, List<C.CoreCtorSig>) -> EitherVal
eval_core_value (v, env, ctors) = {
    let sp = C.prov_span(C.core_val_prov(v))
    match v {
        C.CValInt(lex, _, _) => match BI.parse_int_literal(lex) {
            Some(n) => ValOk(V.VInt(n))
            None => ValErr(V.RuntimeFailure("runtime.invalid-int-literal", sp, "Invalid integer literal"))
        }
        C.CValFloat(lex, _, _) => ValOk(V.VFloat(lex))
        C.CValString(s, _, _) => ValOk(V.VString(s))
        C.CValBool(b, _, _) => ValOk(V.VBool(b))
        C.CValUnit(_, _) => ValOk(V.VUnit)
        C.CValVar(bid, _, _) => match V.env_lookup((env, bid)) {
            Some(val) => ValOk(val)
            None => missing_binder((bid, sp))
        }
        C.CValConstructor(cid, _, _) => match ctor_takes_payload((cid, ctors)) {
            true => ValOk(V.VCtorFn(cid))
            false => ValOk(V.VConstructor(cid, None))
        }
        C.CValLambda(bid, name, _, body, _, _) => ValOk(V.VClosure(bid, name, body, env))
    }
}

missing_binder : (ID.BinderId, ByteSpan) -> EitherVal
missing_binder (binder, span) = match CS.is_quote_binder(binder) {
    true => ValErr(V.RuntimeFailure("runtime.foreign-binding", span, "Quotation requires a syntax transformer invocation"))
    false => ValErr(V.RuntimeFailure("runtime.unbound-binder", span, "Unbound Core binder during evaluation"))
}

push_frame : (F.Control, F.Frame, List<F.Frame>, List<C.CoreCtorSig>, Int, Int, Int, Int) -> StepResult
push_frame (ctrl, frame, frames, ctors, budget, steps, cur_d, max_d) = {
    let next_d = I.add((cur_d, 1))
    let next_max = next_frame_high_water((cur_d, next_d, max_d))
    StepContinue(F.MachineState(ctrl, Cons(frame, frames), ctors, budget, steps, next_d, next_max))
}

step_eval : (C.CoreExpr, V.Env, List<F.Frame>, List<C.CoreCtorSig>, Int, Int, Int, Int) -> StepResult
step_eval (expr, env, frames, ctors, budget, steps, cur_d, max_d) = {
    let sp = C.prov_span(C.core_expr_prov(expr))
    match expr {
        C.CExprVal(v) => match eval_core_value((v, env, ctors)) {
            ValOk(rv) => StepContinue(F.MachineState(F.CtrlReturn(rv), frames, ctors, budget, steps, cur_d, max_d))
            ValErr(err) => StepFail(err, steps, max_d)
        }
        C.CExprTuple(elems, _, _) => match elems {
            Nil => StepContinue(F.MachineState(F.CtrlReturn(V.VTuple(Nil)), frames, ctors, budget, steps, cur_d, max_d))
            Cons(first, rest) => push_frame((F.CtrlEval(first, env), F.FrameTupleElem(Nil, rest, env, sp), frames, ctors, budget, steps, cur_d, max_d))
        }
        C.CExprApp(callee, arg, _, _) => push_frame((F.CtrlEval(callee, env), F.FrameAppArg(arg, env, sp), frames, ctors, budget, steps, cur_d, max_d))
        C.CExprInfix(op, lhs, rhs, _, _) => push_frame((F.CtrlEval(lhs, env), F.FrameInfixRhs(op, rhs, env, sp), frames, ctors, budget, steps, cur_d, max_d))
        C.CExprLet(pat, rhs, body, _, _) => push_frame((F.CtrlEval(rhs, env), F.FrameLetBody(pat, body, env, sp), frames, ctors, budget, steps, cur_d, max_d))
        C.CExprLetMethod(_, _, bid, bound, rhs, body, _, prov) => push_frame((F.CtrlEval(rhs, env), F.FrameLetBody(C.CPatVar(bid, "$method", bound, prov), body, env, sp), frames, ctors, budget, steps, cur_d, max_d))
        C.CExprLetRec(defs, body, _, _) => {
            let env2 = V.RecursiveEnv(Nil, env, V.recursive_index(defs))
            StepContinue(F.MachineState(F.CtrlEval(body, env2), frames, ctors, budget, steps, cur_d, max_d))
        }
        C.CExprMatch(scrut, arms, _, _) => push_frame((F.CtrlEval(scrut, env), F.FrameMatchArms(arms, env, sp), frames, ctors, budget, steps, cur_d, max_d))
        C.CExprScope(nid, body, _, _) => {
            // The shared step counter increases before every transition, including
            // global initialization. Its current value is a fresh activation key.
            let scoped_env = V.ScopeEnv(nid, steps, env)
            push_frame((F.CtrlEval(body, scoped_env), F.FrameScopeExit(nid, sp), frames, ctors, budget, steps, cur_d, max_d))
        }
        C.CExprEvidence(_, body, _, _) => StepContinue(F.MachineState(F.CtrlEval(body, env), frames, ctors, budget, steps, cur_d, max_d))
        C.CExprAssume(_, _) => StepContinue(F.MachineState(F.CtrlReturn(V.VUnit), frames, ctors, budget, steps, cur_d, max_d))
        C.CExprHole(name, _, _) => StepFail(V.RuntimeFailure("runtime.hole", sp, name), steps, max_d)
        C.CExprMethodCall(_, _, _, _, _) => StepFail(V.RuntimeFailure("runtime.unsupported-method-call", sp, "Unresolved interface method call in pure evaluator"), steps, max_d)
        C.CExprOp(C.OpNativeInterpret(_, body), _, _) => StepContinue(F.MachineState(F.CtrlEval(body, env), frames, ctors, budget, steps, cur_d, max_d))
        C.CExprOp(_, _, _) => StepFail(V.RuntimeFailure("runtime.unsupported-effect", sp, "Unhandled effect operation in pure evaluator"), steps, max_d)
    }
}

unwind_i32_overflow : (ByteSpan, List<F.Frame>, List<C.CoreCtorSig>, Int, Int, Int, Int) -> StepResult
unwind_i32_overflow (sp, frames, ctors, budget, steps, cur_d, max_d) = match frames {
    Nil => StepFail(V.RuntimeFailure("runtime.unhandled-i32-overflow", sp, "Unhandled checked I32 overflow outside i32_handle"), steps, max_d)
    Cons(frame, rest) => {
        let next_d = sub_int((cur_d, 1))
        match frame {
            F.FrameMachineHandle(_) => {
                let arith_nid = ID.NominalId(ID.ModuleId(104), 17, false)
                let unrep = V.VConstructor(ID.ConstructorId(arith_nid, 2), None)
                StepContinue(F.MachineState(F.CtrlReturn(unrep), rest, ctors, budget, steps, next_d, max_d))
            }
            _ => unwind_i32_overflow((sp, rest, ctors, budget, steps, next_d, max_d))
        }
    }
}

apply_callable : (V.RuntimeValue, V.RuntimeValue, ByteSpan, List<F.Frame>, List<C.CoreCtorSig>, Int, Int, Int, Int) -> StepResult
apply_callable (callee, arg, sp, frames, ctors, budget, steps, cur_d, max_d) = match callee {
    V.VClosure(pbid, _, body, cap_env) => {
        let env2 = V.env_extend((cap_env, pbid, arg))
        StepContinue(F.MachineState(F.CtrlEval(body, env2), frames, ctors, budget, steps, cur_d, max_d))
    }
    V.VCtorFn(cid) => StepContinue(F.MachineState(F.CtrlReturn(V.VConstructor(cid, Some(arg))), frames, ctors, budget, steps, cur_d, max_d))
    V.VBuiltin(op) => match invoke_builtin((op, arg, sp, steps)) {
        BI.PrimOk(rv) => StepContinue(F.MachineState(F.CtrlReturn(rv), frames, ctors, budget, steps, cur_d, max_d))
        BI.PrimErr(err) => StepFail(err, steps, max_d)
        BI.PrimI32Overflow(osp) => unwind_i32_overflow((osp, frames, ctors, budget, steps, cur_d, max_d))
        BI.PrimInvokeThunk(thunk, hsp) => {
            let next_d = I.add((cur_d, 1))
            let next_max = next_frame_high_water((cur_d, next_d, max_d))
            apply_callable((thunk, V.VUnit, hsp, Cons(F.FrameMachineHandle(hsp), frames), ctors, budget, steps, next_d, next_max))
        }
    }
    _ => StepFail(V.RuntimeFailure("runtime.non-callable", sp, "Attempted to apply a non-callable value"), steps, max_d)
}

invoke_builtin : (V.BuiltinOp, V.RuntimeValue, ByteSpan, Int) -> BI.PrimOutcome
invoke_builtin (op, arg, sp, steps) = match op {
    V.BSyntax(ordinal) => BI.apply_syntax((ordinal, arg, sp, steps))
    V.BQuote(ordinal, invocation, mark) => BI.apply_quote((ordinal, arg, invocation, mark))
    _ => BI.apply_builtin((op, arg, sp))
}

step_return : (V.RuntimeValue, List<F.Frame>, List<C.CoreCtorSig>, Int, Int, Int, Int) -> StepResult
step_return (val, frames, ctors, budget, steps, cur_d, max_d) = match frames {
    Nil => StepDone(val, steps, max_d)
    Cons(frame, rest) => {
        let next_d = sub_int((cur_d, 1))
        step_frame((val, frame, rest, ctors, budget, steps, next_d, max_d))
    }
}

step_frame : (V.RuntimeValue, F.Frame, List<F.Frame>, List<C.CoreCtorSig>, Int, Int, Int, Int) -> StepResult
step_frame (val, frame, rest, ctors, budget, steps, cur_d, max_d) = match frame {
    F.FrameAppArg(arg_expr, env, sp) => push_frame((F.CtrlEval(arg_expr, env), F.FrameAppCall(val, sp), rest, ctors, budget, steps, cur_d, max_d))
    F.FrameAppCall(callee_val, sp) => apply_callable((callee_val, val, sp, rest, ctors, budget, steps, cur_d, max_d))
    F.FrameInfixRhs(op, rhs_expr, env, sp) => push_frame((F.CtrlEval(rhs_expr, env), F.FrameInfixApply(op, val, sp), rest, ctors, budget, steps, cur_d, max_d))
    F.FrameInfixApply(op, lhs_val, sp) => match BI.apply_infix((op, lhs_val, val, sp)) {
        BI.PrimOk(rv) => StepContinue(F.MachineState(F.CtrlReturn(rv), rest, ctors, budget, steps, cur_d, max_d))
        BI.PrimErr(err) => StepFail(err, steps, max_d)
        _ => StepFail(V.RuntimeFailure("runtime.unsupported-infix", sp, "Unexpected primitive result in infix op"), steps, max_d)
    }
    F.FrameTupleElem(done_rev, pending, env, sp) => {
        let done2 = Cons(val, done_rev)
        match pending {
            Nil => StepContinue(F.MachineState(F.CtrlReturn(V.VTuple(reverse(done2))), rest, ctors, budget, steps, cur_d, max_d))
            Cons(next_e, more) => push_frame((F.CtrlEval(next_e, env), F.FrameTupleElem(done2, more, env, sp), rest, ctors, budget, steps, cur_d, max_d))
        }
    }
    F.FrameLetBody(pat, body, env, sp) => match match_pattern((pat, val, Nil)) {
        Some(binds) => {
            let env2 = V.env_extend_many((env, binds))
            StepContinue(F.MachineState(F.CtrlEval(body, env2), rest, ctors, budget, steps, cur_d, max_d))
        }
        None => StepFail(V.RuntimeFailure("runtime.match-failure", sp, "Irrefutable let pattern failed to match runtime value"), steps, max_d)
    }
    F.FrameMatchArms(arms, env, sp) => match find_matching_arm((arms, val)) {
        Some((body, binds)) => {
            let env2 = V.env_extend_many((env, binds))
            StepContinue(F.MachineState(F.CtrlEval(body, env2), rest, ctors, budget, steps, cur_d, max_d))
        }
        None => StepFail(V.RuntimeFailure("runtime.match-failure", sp, "Non-exhaustive match failure at runtime"), steps, max_d)
    }
    F.FrameScopeExit(_, _) => StepContinue(F.MachineState(F.CtrlReturn(val), rest, ctors, budget, steps, cur_d, max_d))
    F.FrameMachineHandle(_) => {
        let arith_nid = ID.NominalId(ID.ModuleId(104), 17, false)
        let wrapped = V.VConstructor(ID.ConstructorId(arith_nid, 0), Some(val))
        StepContinue(F.MachineState(F.CtrlReturn(wrapped), rest, ctors, budget, steps, cur_d, max_d))
    }
}

control_span : F.Control -> ByteSpan
control_span (F.CtrlEval(expr, _)) = C.prov_span(C.core_expr_prov(expr))
control_span (F.CtrlReturn(_)) = ByteSpan(0, 0)

run_loop : F.MachineState -> V.EvalOutcome
run_loop st = {
    let F.MachineState(ctrl, _, _, budget, steps, _, max_d) = st
    match compare_int((budget, 0)) {
        Gt => run_budgeted(sub_int((0, 1)))(st)
        _ => exhausted((ctrl, steps, max_d))
    }
}

exhausted : (F.Control, Int, Int) -> V.EvalOutcome
exhausted (ctrl, steps, max_d) = V.EvalFailed(V.RuntimeFailure("runtime.work-budget-exhausted", control_span(ctrl), "Evaluator work budget exhausted"), steps, max_d)

// Only run_loop enters from an arbitrary caller-supplied budget. Each
// subsequent transition consumes one step from a positive budget.
run_budgeted : Int -> F.MachineState -> V.EvalOutcome
run_budgeted negative_one st = {
    let F.MachineState(ctrl, frames, ctors, budget, steps, cur_d, max_d) = st
    match I.equal((budget, 0)) {
        true => exhausted((ctrl, steps, max_d))
        false => {
            let b1 = I.add((budget, negative_one))
            let s1 = I.add((steps, 1))
            let step_res = match ctrl {
                F.CtrlEval(expr, env) => step_eval((expr, env, frames, ctors, b1, s1, cur_d, max_d))
                F.CtrlReturn(val) => step_return((val, frames, ctors, b1, s1, cur_d, max_d))
            }
            match step_res {
                StepContinue(next_st) => run_budgeted negative_one next_st
                StepDone(rv, final_s, final_d) => V.EvalOk(rv, final_s, final_d)
                StepFail(err, final_s, final_d) => V.EvalFailed(err, final_s, final_d)
            }
        }
    }
}

// --- Global environment initialization ---

globals_to_rec_defs : (List<C.CoreGlobal>, List<C.CoreRecDef>) -> List<C.CoreRecDef>
globals_to_rec_defs (gs, acc) = match gs {
    Nil => reverse(acc)
    Cons(g, rest) => {
        let C.GlobalFields(bid, name, sch, body, _, prov) = C.global_fields(g)
        let T.Scheme(_, _, ty) = sch
        globals_to_rec_defs((rest, Cons(C.CoreRecDef(bid, name, ty, body, prov), acc)))
    }
}

type InitEnvOutcome =
    InitEnvOk(V.Env, Int, Int)
    | InitEnvFailed(V.RuntimeFailure, Int, Int)

is_lambda_val : C.CoreValue -> Bool
is_lambda_val v = match v {
    C.CValLambda(_, _, _, _, _, _) => true
    _ => false
}

is_lambda_expr : C.CoreExpr -> Bool
is_lambda_expr e = match e {
    C.CExprVal(v) => is_lambda_val(v)
    _ => false
}

eval_non_lambda_globals : (List<C.CoreGlobal>, Map.IntMap<Map.IntMap<V.RecFunction>>, List<C.CoreCtorSig>, V.Env, Int, Int, Int) -> InitEnvOutcome
eval_non_lambda_globals (gs, recurs, ctors, env, budget, steps, max_d) = match gs {
    Nil => InitEnvOk(V.RecursiveEnv(Nil, env, recurs), steps, max_d)
    Cons(g, rest) => {
        let C.GlobalFields(bid, _, _, body, _, _) = C.global_fields(g)
        match is_lambda_expr(body) {
            true => eval_non_lambda_globals((rest, recurs, ctors, env, budget, steps, max_d))
            false => {
                let eval_env = V.RecursiveEnv(Nil, env, recurs)
                match run_loop(F.MachineState(F.CtrlEval(body, eval_env), Nil, ctors, budget, steps, 0, max_d)) {
                    V.EvalOk(rv, s2, d2) => {
                        let rem = sub_int((budget, sub_int((s2, steps))))
                        eval_non_lambda_globals((rest, recurs, ctors, V.env_extend((env, bid, rv)), rem, s2, d2))
                    }
                    V.EvalFailed(err, s2, d2) => InitEnvFailed(err, s2, d2)
                }
            }
        }
    }
}

init_global_env : (List<C.CoreGlobal>, List<C.CoreCtorSig>, V.Env, Int) -> InitEnvOutcome
init_global_env (globals, ctors, base_env, budget) = {
    let rec_defs = globals_to_rec_defs((globals, Nil))
    eval_non_lambda_globals((globals, V.recursive_index(rec_defs), ctors, base_env, budget, 0, 0))
}

find_module_main : (List<C.CoreGlobal>, ID.ModuleId) -> Option<C.CoreGlobal>
find_module_main (gs, entry_mid) = match gs {
    Nil => None
    Cons(g, rest) => {
        let C.GlobalFields(ID.BinderId(gmid, _), name, _, _, _, _) = C.global_fields(g)
        match S.equal((name, "main")) {
            true => match ID.module_id_equal((gmid, entry_mid)) {
                true => Some(g)
                false => find_module_main((rest, entry_mid))
            }
            false => find_module_main((rest, entry_mid))
        }
    }
}

last_global_module_id : (List<C.CoreGlobal>, ID.ModuleId) -> ID.ModuleId
last_global_module_id (gs, cur) = match gs {
    Nil => cur
    Cons(g, rest) => {
        let C.GlobalFields(ID.BinderId(mid, _), _, _, _, _, _) = C.global_fields(g)
        last_global_module_id((rest, mid))
    }
}

/// Evaluates `expr` inside the initialized global environment of a `ValidatedCore` program with `budget`.
pub eval_validated_expr : (Val.ValidatedCore, C.CoreExpr, Int) -> V.EvalOutcome
eval_validated_expr (validated, expr, budget) = {
    let Val.ValidatedCore(prog) = validated
    let C.CoreProgram(_, ctors, globals, _, _, _) = prog
    let all_ctors = append((ctors, builtin_ctor_sigs ()))
    let builtins = V.global_env(BI.builtin_env_entries ())
    match init_global_env((globals, all_ctors, builtins, budget)) {
        InitEnvFailed(err, s, d) => V.EvalFailed(err, s, d)
        InitEnvOk(env, s0, d0) => {
            let rem = sub_int((budget, s0))
            run_loop(F.MachineState(F.CtrlEval(expr, env), Nil, all_ctors, rem, s0, 0, d0))
        }
    }
}

/// Calls an independently validated transformer with one invocation-owned input.
/// Only this compile-time entry installs the canonical syntax services.
pub eval_transformer : (Val.ValidatedCore, ID.BinderId, V.RuntimeValue, ByteSpan, Int) -> V.EvalOutcome
eval_transformer (validated, binder, input, span, budget) = {
    let Val.ValidatedCore(program) = validated
    let C.CoreProgram(_, ctors, globals, _, _, _) = program
    let all_ctors = append((CS.ctor_sigs (), append((ctors, builtin_ctor_sigs ()))))
    let builtins = V.global_env(append((BI.builtin_env_entries (), append((BI.syntax_env_entries (), BI.quote_env_entries(input))))))
    let initialized = init_global_env((globals, all_ctors, builtins, budget))
    eval_transformer_call((initialized, binder, input, span, all_ctors, budget))
}

eval_transformer_call : (InitEnvOutcome, ID.BinderId, V.RuntimeValue, ByteSpan, List<C.CoreCtorSig>, Int) -> V.EvalOutcome
eval_transformer_call (initialized, binder, input, span, ctors, budget) = match initialized {
    InitEnvFailed(err, steps, depth) => V.EvalFailed(err, steps, depth)
    InitEnvOk(env, steps, depth) => match V.env_lookup((env, binder)) {
        None => V.EvalFailed(V.RuntimeFailure("runtime.unbound-binder", span, "Missing admitted transformer"), steps, depth)
        Some(callee) => {
            let remaining = sub_int((budget, steps))
            let step = apply_callable((callee, input, span, Nil, ctors, remaining, steps, 0, depth))
            finish_transformer_step(step)
        }
    }
}

finish_transformer_step : StepResult -> V.EvalOutcome
finish_transformer_step step = match step {
    StepContinue(state) => run_loop(state)
    StepDone(value, steps, depth) => V.EvalOk(value, steps, depth)
    StepFail(err, steps, depth) => V.EvalFailed(err, steps, depth)
}

/// Evaluates the `main` global owned by `entry_mid` in a `ValidatedCore` program with bounded work `budget`.
pub eval_entry_main : (Val.ValidatedCore, ID.ModuleId, Int) -> MainEvalOutcome
eval_entry_main (validated, entry_mid, budget) = {
    let Val.ValidatedCore(prog) = validated
    let C.CoreProgram(_, ctors, globals, _, _, _) = prog
    let all_ctors = append((ctors, builtin_ctor_sigs ()))
    match find_module_main((globals, entry_mid)) {
        None => MainMissing
        Some(main_g) => {
            let C.GlobalFields(bid, _, sch, _, _, prov) = C.global_fields(main_g)
            let T.Scheme(_, _, main_ty) = sch
            let builtins = V.Env(BI.builtin_env_entries ())
            match init_global_env((globals, all_ctors, builtins, budget)) {
                InitEnvFailed(err, s, d) => MainEvalFailed(err, s, d)
                InitEnvOk(env, s0, d0) => {
                    let rem = sub_int((budget, s0))
                    let (entry_expr, result_ty) = make_main_call((bid, main_ty, prov))
                    match run_loop(F.MachineState(F.CtrlEval(entry_expr, env), Nil, all_ctors, rem, s0, 0, d0)) {
                        V.EvalOk(rv, s1, d1) => MainEvalOk(rv, result_ty, s1, d1)
                        V.EvalFailed(err, s1, d1) => MainEvalFailed(err, s1, d1)
                    }
                }
            }
        }
    }
}

/// Evaluates the entry `main` global of a `ValidatedCore` program with bounded work `budget`.
pub eval_main : (Val.ValidatedCore, Int) -> MainEvalOutcome
eval_main (validated, budget) = {
    let Val.ValidatedCore(prog) = validated
    let C.CoreProgram(_, _, globals, _, _, _) = prog
    let entry_mid = last_global_module_id((globals, ID.ModuleId(1)))
    eval_entry_main((validated, entry_mid, budget))
}

is_unit_ty : T.Ty -> Bool
is_unit_ty ty = match ty {
    T.TyPrim(A.PrimUnit) => true
    _ => false
}

make_main_call : (ID.BinderId, T.Ty, C.CoreProvenance) -> (C.CoreExpr, T.Ty)
make_main_call (bid, main_ty, prov) = {
    let main_ref = C.CExprVal(C.CValVar(bid, main_ty, prov))
    match main_ty {
        T.TyFun(dom, cod, _, _) => match is_unit_ty(dom) {
            true => {
                let unit_arg = C.CExprVal(C.CValUnit(T.ty_unit (), prov))
                (C.CExprApp(main_ref, unit_arg, cod, prov), cod)
            }
            false => (main_ref, main_ty)
        }
        _ => (main_ref, main_ty)
    }
}

/// Evaluates `entry_mid`'s `main` with the default Stage-1 work budget (`200000` steps).
pub eval_entry_main_default : (Val.ValidatedCore, ID.ModuleId) -> MainEvalOutcome
eval_entry_main_default (validated, entry_mid) = eval_entry_main((validated, entry_mid, 200000))

/// Evaluates `main` with the default Stage-1 work budget (`200000` steps).
pub eval_program_default : Val.ValidatedCore -> MainEvalOutcome
eval_program_default validated = eval_main((validated, 200000))

builtin_ctor_sigs : Unit -> List<C.CoreCtorSig>
builtin_ctor_sigs () = {
    let int_t = T.ty_int ()
    let str_t = T.ty_string ()
    let bytes_t = T.ty_bytes ()
    let int_pair = T.TyTuple(Cons(int_t, Cons(int_t, Nil)))
    let split_nid = ID.NominalId(ID.ModuleId(100), 1, false)
    let split_ty = T.TyNominal(split_nid, Nil)
    let app_nid = ID.NominalId(ID.ModuleId(101), 1, false)
    let app_ty = T.TyNominal(app_nid, Nil)
    let rd_nid = ID.NominalId(ID.ModuleId(101), 2, false)
    let rd_ty = T.TyNominal(rd_nid, Nil)
    let dec_nid = ID.NominalId(ID.ModuleId(102), 1, false)
    let dec_ty = T.TyNominal(dec_nid, Nil)
    let m_mid = ID.ModuleId(104)
    let i32_t = T.TyNominal(ID.NominalId(m_mid, 5, false), Nil)
    let conv_nid = ID.NominalId(m_mid, 16, false)
    let conv_ty = T.TyNominal(conv_nid, Nil)
    let arith_nid = ID.NominalId(m_mid, 17, false)
    let arith_ty = T.TyNominal(arith_nid, Nil)
    let m_ctors = Cons(
        C.CoreCtorSig(ID.ConstructorId(conv_nid, 0), conv_nid, Some(i32_t), conv_ty),
        Cons(
        C.CoreCtorSig(ID.ConstructorId(conv_nid, 1), conv_nid, None, conv_ty),
        Cons(
        C.CoreCtorSig(ID.ConstructorId(arith_nid, 0), arith_nid, Some(i32_t), arith_ty),
        Cons(
        C.CoreCtorSig(ID.ConstructorId(arith_nid, 1), arith_nid, None, arith_ty),
        Cons(C.CoreCtorSig(ID.ConstructorId(arith_nid, 2), arith_nid, None, arith_ty), U32.ctor_sigs ())
        )
        )
        )
    )
    Cons(
        C.CoreCtorSig(ID.ConstructorId(split_nid, 0), split_nid, Some(int_pair), split_ty),
        Cons(
        C.CoreCtorSig(ID.ConstructorId(split_nid, 1), split_nid, None, split_ty),
        Cons(
        C.CoreCtorSig(ID.ConstructorId(app_nid, 0), app_nid, Some(bytes_t), app_ty),
        Cons(
        C.CoreCtorSig(ID.ConstructorId(app_nid, 1), app_nid, None, app_ty),
        Cons(
        C.CoreCtorSig(ID.ConstructorId(rd_nid, 0), rd_nid, Some(int_t), rd_ty),
        Cons(
        C.CoreCtorSig(ID.ConstructorId(rd_nid, 1), rd_nid, None, rd_ty),
        Cons(
        C.CoreCtorSig(ID.ConstructorId(dec_nid, 0), dec_nid, Some(str_t), dec_ty),
        Cons(
        C.CoreCtorSig(ID.ConstructorId(dec_nid, 1), dec_nid, None, dec_ty),
        m_ctors
        )
        )
        )
        )
        )
        )
        )
    )
}
