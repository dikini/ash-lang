//! Pure Core-to-LLVM-IR lowering pipeline for Stage-1 standalone executables (TASK-0116, AD-0018).
import @builtin.bytes as B
import @builtin.integer as I
import @builtin.string as S
import @std.core.option (Option, None, Some)
import @std.core.ord (Ordering, Lt, compare_int)
import @std.data.list (List, Nil, Cons, append, length, reverse)
import @std.text.format (int_to_string, parse_int)
import @std.text.string (concat, join)
import @stage1.surface.ast as A
import @stage1.resolve.ids as ID
import @stage1.types.ty as T
import @stage1.core.core as C
import @stage1.eval.format as FM
import @stage1.emit.ir as IR

s3 : (String, String, String) -> String
s3 (a, b, c) = concat((a, concat((b, c))))

s5 : (String, String, String, String, String) -> String
s5 (a, b, c, d, e) = concat((s3((a, b, c)), concat((d, e))))

type LocalSlot =
    SlotReg(String)
    | SlotCell(String)

/// Threaded pure emission state: `(next_id, consts, funcs, body_lines, foreigns)`.
type EmitState = EmitState(Int, List<String>, List<String>, List<String>, List<C.CoreForeignSymbol>)

fresh_id : EmitState -> (Int, EmitState)
fresh_id (EmitState(n, cs, fs, bs, fgs)) = (n, EmitState(I.add((n, 1)), cs, fs, bs, fgs))

fresh_reg : EmitState -> (String, EmitState)
fresh_reg st = {
    let (n, st1) = fresh_id(st)
    (IR.reg_name(n), st1)
}

fresh_lbl : EmitState -> (String, EmitState)
fresh_lbl st = {
    let (n, st1) = fresh_id(st)
    (IR.label_name(n), st1)
}

emit_line : (EmitState, String) -> EmitState
emit_line (EmitState(n, cs, fs, bs, fgs), line) = EmitState(n, cs, fs, Cons(line, bs), fgs)

emit_reg : (EmitState, String) -> (String, EmitState)
emit_reg (st, rhs) = {
    let (r, st1) = fresh_reg(st)
    (r, emit_line((st1, s5(("  ", r, " = ", rhs, "\n")))))
}

emit_call : (EmitState, String) -> (String, EmitState)
emit_call (st, sig) = emit_reg((st, concat(("call ", sig))))

state_foreigns : EmitState -> List<C.CoreForeignSymbol>
state_foreigns (EmitState(_, _, _, _, fgs)) = fgs

intern_string : (EmitState, String) -> (String, Int, EmitState)
intern_string (EmitState(n, cs, fs, bs, fgs), s) = {
    let raw = S.to_utf8(s)
    let len = B.length(raw)
    let gname = concat(("@.str.", int_to_string(n)))
    let decl = s5((gname, " = private unnamed_addr constant [", int_to_string(I.add((len, 1))), " x i8] c\"", concat((IR.escape_bytes_llvm(raw), "\\00\"\n"))))
    (gname, len, EmitState(I.add((n, 1)), Cons(decl, cs), fs, bs, fgs))
}

lookup_local : (ID.BinderId, List<(ID.BinderId, LocalSlot)>) -> Option<LocalSlot>
lookup_local (bid, env) = match env {
    Nil => None
    Cons((k, slot), rest) => match ID.binder_id_equal((bid, k)) {
        true => Some(slot)
        false => lookup_local((bid, rest))
    }
}

binder_in : (ID.BinderId, List<ID.BinderId>) -> Bool
binder_in (bid, xs) = match xs {
    Nil => false
    Cons(x, rest) => match ID.binder_id_equal((bid, x)) {
        true => true
        false => binder_in((bid, rest))
    }
}

cap_in : (ID.BinderId, List<(ID.BinderId, LocalSlot)>) -> Bool
cap_in (bid, xs) = match xs {
    Nil => false
    Cons((k, _), rest) => match ID.binder_id_equal((bid, k)) {
        true => true
        false => cap_in((bid, rest))
    }
}

pat_binders : (C.CorePattern, List<ID.BinderId>) -> List<ID.BinderId>
pat_binders (pat, acc) = match pat {
    C.CPatVar(bid, _, _, _) => Cons(bid, acc)
    C.CPatTuple(ps, _, _) => pat_list_binders((ps, acc))
    C.CPatConstructor(_, ps, _, _) => pat_list_binders((ps, acc))
    _ => acc
}

pat_list_binders : (List<C.CorePattern>, List<ID.BinderId>) -> List<ID.BinderId>
pat_list_binders (ps, acc) = match ps {
    Nil => acc
    Cons(p, rest) => pat_list_binders((rest, pat_binders((p, acc))))
}

fv_binder : (ID.BinderId, List<(ID.BinderId, LocalSlot)>, List<ID.BinderId>, List<(ID.BinderId, LocalSlot)>) -> List<(ID.BinderId, LocalSlot)>
fv_binder (bid, outer, bound, acc) = match binder_in((bid, bound)) {
    true => acc
    false => match cap_in((bid, acc)) {
        true => acc
        false => match lookup_local((bid, outer)) {
            Some(slot) => Cons((bid, slot), acc)
            None => acc
        }
    }
}

fv_list : (List<C.CoreExpr>, List<(ID.BinderId, LocalSlot)>, List<ID.BinderId>, List<(ID.BinderId, LocalSlot)>) -> List<(ID.BinderId, LocalSlot)>
fv_list (es, outer, bound, acc) = match es {
    Nil => acc
    Cons(e, rest) => fv_list((rest, outer, bound, fv_expr((e, outer, bound, acc))))
}

fv_arms : (List<C.CoreMatchArm>, List<(ID.BinderId, LocalSlot)>, List<ID.BinderId>, List<(ID.BinderId, LocalSlot)>) -> List<(ID.BinderId, LocalSlot)>
fv_arms (arms, outer, bound, acc) = match arms {
    Nil => acc
    Cons(C.CoreMatchArm(pat, body, _), rest) => fv_arms((rest, outer, bound, fv_expr((body, outer, pat_binders((pat, bound)), acc))))
}

rec_binders : (List<C.CoreRecDef>, List<ID.BinderId>) -> List<ID.BinderId>
rec_binders (defs, acc) = match defs {
    Nil => acc
    Cons(C.CoreRecDef(bid, _, _, _, _), rest) => rec_binders((rest, Cons(bid, acc)))
}

fv_rec : (List<C.CoreRecDef>, List<(ID.BinderId, LocalSlot)>, List<ID.BinderId>, List<(ID.BinderId, LocalSlot)>) -> List<(ID.BinderId, LocalSlot)>
fv_rec (defs, outer, bound, acc) = match defs {
    Nil => acc
    Cons(C.CoreRecDef(_, _, _, rhs, _), rest) => fv_rec((rest, outer, bound, fv_expr((rhs, outer, bound, acc))))
}

fv_op : (C.CoreOpFamily, List<(ID.BinderId, LocalSlot)>, List<ID.BinderId>, List<(ID.BinderId, LocalSlot)>) -> List<(ID.BinderId, LocalSlot)>
fv_op (op, outer, bound, acc) = match op {
    C.OpEffectRequest(_, _, _, arg_opt) => match arg_opt {
        None => acc
        Some(arg) => fv_expr((arg, outer, bound, acc))
    }
    C.OpForeignRequest(_, _, arg) => fv_expr((arg, outer, bound, acc))
}

fv_expr : (C.CoreExpr, List<(ID.BinderId, LocalSlot)>, List<ID.BinderId>, List<(ID.BinderId, LocalSlot)>) -> List<(ID.BinderId, LocalSlot)>
fv_expr (expr, outer, bound, acc) = match expr {
    C.CExprVal(C.CValVar(bid, _, _)) => fv_binder((bid, outer, bound, acc))
    C.CExprVal(C.CValLambda(pbid, _, _, body, _, _)) => fv_expr((body, outer, Cons(pbid, bound), acc))
    C.CExprVal(_) => acc
    C.CExprTuple(es, _, _) => fv_list((es, outer, bound, acc))
    C.CExprApp(f, a, _, _) => fv_expr((a, outer, bound, fv_expr((f, outer, bound, acc))))
    C.CExprEvidence(_, e, _, _) => fv_expr((e, outer, bound, acc))
    C.CExprInfix(_, l, r, _, _) => fv_expr((r, outer, bound, fv_expr((l, outer, bound, acc))))
    C.CExprLet(pat, rhs, body, _, _) => fv_expr((body, outer, pat_binders((pat, bound)), fv_expr((rhs, outer, bound, acc))))
    C.CExprLetMethod(_, _, bid, _, rhs, body, _, _) => fv_expr((body, outer, Cons(bid, bound), fv_expr((rhs, outer, bound, acc))))
    C.CExprLetRec(defs, body, _, _) => {
        let b2 = rec_binders((defs, bound))
        fv_expr((body, outer, b2, fv_rec((defs, outer, b2, acc))))
    }
    C.CExprMatch(sc, arms, _, _) => fv_arms((arms, outer, bound, fv_expr((sc, outer, bound, acc))))
    C.CExprScope(_, body, _, _) => fv_expr((body, outer, bound, acc))
    C.CExprMethodCall(_, _, args, _, _) => fv_list((args, outer, bound, acc))
    C.CExprHole(_, _, _) => acc
    C.CExprAssume(_, _) => acc
    C.CExprOp(op, _, _) => fv_op((op, outer, bound, acc))
}

strip_us_byte : (Bytes, Int) -> Bytes
strip_us_byte (acc, b) = match I.equal((b, 95)) {
    true => acc
    false => match B.append_byte((acc, b)) {
        B.BytesAppended(next) => next
        B.InvalidByte => acc
    }
}

strip_us : (Bytes, Int, Int, Bytes) -> Bytes
strip_us (raw, idx, len, acc) = match compare_int((idx, len)) {
    Lt => match B.at((raw, idx)) {
        B.ByteAt(b) => strip_us((raw, I.add((idx, 1)), len, strip_us_byte((acc, b))))
        B.InvalidIndex => acc
    }
    _ => acc
}

parse_int_lit : String -> String
parse_int_lit lex = {
    let raw = S.to_utf8(lex)
    match S.from_utf8(strip_us((raw, 0, B.length(raw), B.empty ()))) {
        S.Decoded(s) => match parse_int(s) {
            Some(n) => int_to_string(n)
            None => "0"
        }
        S.InvalidUtf8 => "0"
    }
}

slot_reg : LocalSlot -> String
slot_reg s = match s {
    SlotReg(r) => r
    SlotCell(r) => r
}

is_syntax_builtin : ID.BinderId -> Bool
is_syntax_builtin (ID.BinderId(ID.ModuleId(mid), _)) = I.equal((mid, 105))

lower_var : (ID.BinderId, List<(ID.BinderId, LocalSlot)>, EmitState) -> (String, EmitState)
lower_var (bid, lenv, st) = match lookup_local((bid, lenv)) {
    Some(SlotReg(r)) => (r, st)
    Some(SlotCell(cr)) => emit_call((st, s3(("ptr @ash_rt_cell_get(ptr ", cr, ")"))))
    None => match IR.is_runtime_builtin(bid) {
        true => emit_call((st, s3(("ptr @ash_rt_closure(ptr ", IR.mangle_builtin(bid), ", ptr null)"))))
        false => match is_syntax_builtin(bid) {
            true => emit_call((st, "ptr @ash_rt_unit()"))
            false => emit_reg((st, concat(("load ptr, ptr ", IR.mangle_global(bid)))))
        }
    }
}

emit_env_stores : (String, List<(ID.BinderId, LocalSlot)>, Int, EmitState) -> EmitState
emit_env_stores (env_r, caps, idx, st) = match caps {
    Nil => st
    Cons((_, slot), rest) => {
        let line = s5(("  call void @ash_rt_env_set(ptr ", env_r, ", i64 ", int_to_string(idx), s3((", ptr ", slot_reg(slot), ")\n"))))
        emit_env_stores((env_r, rest, I.add((idx, 1)), emit_line((st, line))))
    }
}

unpack_caps : (List<(ID.BinderId, LocalSlot)>, Int, List<(ID.BinderId, LocalSlot)>, EmitState) -> (List<(ID.BinderId, LocalSlot)>, EmitState)
unpack_caps (caps, idx, acc, st) = match caps {
    Nil => (acc, st)
    Cons((bid, orig), rest) => {
        let (r, st1) = emit_call((st, s3(("ptr @ash_rt_env_get(ptr %env, i64 ", int_to_string(idx), ")"))))
        let slot = match orig {
            SlotReg(_) => SlotReg(r)
            SlotCell(_) => SlotCell(r)
        }
        unpack_caps((rest, I.add((idx, 1)), Cons((bid, slot), acc), st1))
    }
}

lower_lambda : (ID.BinderId, C.CoreExpr, List<(ID.BinderId, LocalSlot)>, EmitState) -> (String, EmitState)
lower_lambda (pbid, body, lenv, st) = {
    let caps = reverse(fv_expr((body, lenv, Cons(pbid, Nil), Nil)))
    let (lam_id, st1) = fresh_id(st)
    let lam_name = IR.mangle_lambda(lam_id)
    let EmitState(n, cs, fs, saved, fgs) = st1
    let (lam_env, lst1) = unpack_caps((caps, 0, Cons((pbid, SlotReg("%arg")), Nil), EmitState(n, cs, fs, Nil, fgs)))
    let (res_r, EmitState(n2, cs2, fs2, lines, fgs2)) = lower_expr((body, lam_env, true, lst1))
    let hdr = s3(("define internal ptr ", lam_name, "(ptr %env, ptr %arg) {\nentry:\n"))
    let ftr = s3(("  ret ptr ", res_r, "\n}\n\n"))
    let fs3 = Cons(ftr, append((lines, Cons(hdr, fs2))))
    let st2 = EmitState(n2, cs2, fs3, saved, fgs2)
    match caps {
        Nil => emit_call((st2, s3(("ptr @ash_rt_closure(ptr ", lam_name, ", ptr null)"))))
        Cons(_, _) => {
            let (er, st3) = emit_call((st2, s3(("ptr @ash_rt_env_new(i64 ", int_to_string(length(caps)), ")"))))
            let st4 = emit_env_stores((er, caps, 0, st3))
            emit_call((st4, s5(("ptr @ash_rt_closure(ptr ", lam_name, ", ptr ", er, ")"))))
        }
    }
}

lower_val : (C.CoreValue, List<(ID.BinderId, LocalSlot)>, EmitState) -> (String, EmitState)
lower_val (cv, lenv, st) = match cv {
    C.CValUnit(_, _) => emit_call((st, "ptr @ash_rt_unit()"))
    C.CValBool(true, _, _) => emit_call((st, "ptr @ash_rt_bool(i32 1)"))
    C.CValBool(false, _, _) => emit_call((st, "ptr @ash_rt_bool(i32 0)"))
    C.CValInt(lex, _, _) => emit_call((st, s3(("ptr @ash_rt_int(i64 ", parse_int_lit(lex), ")"))))
    C.CValFloat(lex, _, _) => emit_call((st, s3(("ptr @ash_rt_float(double ", lex, ")"))))
    C.CValString(s, _, _) => {
        let (gn, len, st1) = intern_string((st, s))
        emit_call((st1, s5(("ptr @ash_rt_string(ptr ", gn, ", i64 ", int_to_string(len), ")"))))
    }
    C.CValVar(bid, _, _) => lower_var((bid, lenv, st))
    C.CValConstructor(cid, T.TyFun(_, _, _), _) => emit_call((st, s3(("ptr @ash_rt_ctor_fn(i64 ", int_to_string(IR.pack_ctor_tag(cid)), ")"))))
    C.CValConstructor(cid, _, _) => emit_call((st, s3(("ptr @ash_rt_ctor0(i64 ", int_to_string(IR.pack_ctor_tag(cid)), ")"))))
    C.CValLambda(pbid, _, _, body, _, _) => lower_lambda((pbid, body, lenv, st))
}

builtin_callee : C.CoreExpr -> Option<ID.BinderId>
builtin_callee expr = match expr {
    C.CExprVal(C.CValVar(bid, _, _)) => match IR.is_runtime_builtin(bid) {
        true => Some(bid)
        false => None
    }
    _ => None
}

lower_app : (C.CoreExpr, C.CoreExpr, List<(ID.BinderId, LocalSlot)>, Bool, EmitState) -> (String, EmitState)
lower_app (f, a, lenv, is_tail, st) = {
    let kw = match is_tail {
        true => "tail call "
        false => "call "
    }
    match builtin_callee(f) {
        Some(bid) => {
            let (av, st1) = lower_expr((a, lenv, false, st))
            emit_reg((st1, s5((kw, "ptr ", IR.mangle_builtin(bid), "(ptr null, ptr ", concat((av, ")"))))))
        }
        None => {
            let (fv, st1) = lower_expr((f, lenv, false, st))
            let (av, st2) = lower_expr((a, lenv, false, st1))
            emit_reg((st2, s5((kw, "ptr @ash_rt_apply(ptr ", fv, ", ptr ", concat((av, ")"))))))
        }
    }
}

lower_tuple_elems : (List<C.CoreExpr>, List<(ID.BinderId, LocalSlot)>, List<String>, EmitState) -> (List<String>, EmitState)
lower_tuple_elems (es, lenv, acc, st) = match es {
    Nil => (reverse(acc), st)
    Cons(e, rest) => {
        let (r, st1) = lower_expr((e, lenv, false, st))
        lower_tuple_elems((rest, lenv, Cons(r, acc), st1))
    }
}

emit_tuple_stores : (String, List<String>, Int, EmitState) -> EmitState
emit_tuple_stores (tr, regs, idx, st) = match regs {
    Nil => st
    Cons(r, rest) => {
        let line = s5(("  call void @ash_rt_tuple_set(ptr ", tr, ", i64 ", int_to_string(idx), s3((", ptr ", r, ")\n"))))
        emit_tuple_stores((tr, rest, I.add((idx, 1)), emit_line((st, line))))
    }
}

lower_infix : (A.InfixOp, C.CoreExpr, C.CoreExpr, List<(ID.BinderId, LocalSlot)>, Bool, EmitState) -> (String, EmitState)
lower_infix (op, l, r, lenv, is_tail, st) = {
    let (lv, st1) = lower_expr((l, lenv, false, st))
    let (rv, st2) = lower_expr((r, lenv, false, st1))
    match op {
        A.OpPipeForward => {
            let kw = match is_tail {
                true => "tail call "
                false => "call "
            }
            emit_reg((st2, s5((kw, "ptr @ash_rt_apply(ptr ", rv, ", ptr ", concat((lv, ")"))))))
        }
        A.OpEq => emit_call((st2, s5(("ptr @ash_rt_infix_eq(ptr ", lv, ", ptr ", rv, ")"))))
        A.OpAdd => emit_call((st2, s5(("ptr @ash_rt_infix_add(ptr ", lv, ", ptr ", rv, ")"))))
        A.OpMul => emit_call((st2, s5(("ptr @ash_rt_infix_mul(ptr ", lv, ", ptr ", rv, ")"))))
        A.OpDiv => emit_call((st2, s5(("ptr @ash_rt_infix_div(ptr ", lv, ", ptr ", rv, ")"))))
        _ => emit_call((st2, "ptr @ash_rt_unit()"))
    }
}

branch_i32 : (String, String, EmitState) -> EmitState
branch_i32 (i32_r, fail_lbl, st) = {
    let (cond_r, st1) = emit_reg((st, s3(("icmp ne i32 ", i32_r, ", 0"))))
    let (ok_lbl, st2) = fresh_lbl(st1)
    let st3 = emit_line((st2, s5(("  br i1 ", cond_r, ", label %", ok_lbl, s3((", label %", fail_lbl, "\n"))))))
    emit_line((st3, concat((ok_lbl, ":\n"))))
}

lower_pat_tuple : (String, List<C.CorePattern>, Int, String, List<(ID.BinderId, LocalSlot)>, EmitState) -> (List<(ID.BinderId, LocalSlot)>, EmitState)
lower_pat_tuple (tr, ps, idx, fail_lbl, lenv, st) = match ps {
    Nil => (lenv, st)
    Cons(p, rest) => {
        let (el_r, st1) = emit_call((st, s5(("ptr @ash_rt_tuple_get(ptr ", tr, ", i64 ", int_to_string(idx), ")"))))
        let (lenv2, st2) = lower_pat((el_r, p, fail_lbl, lenv, st1))
        lower_pat_tuple((tr, rest, I.add((idx, 1)), fail_lbl, lenv2, st2))
    }
}

lower_pat_ctor : (String, List<C.CorePattern>, String, List<(ID.BinderId, LocalSlot)>, EmitState) -> (List<(ID.BinderId, LocalSlot)>, EmitState)
lower_pat_ctor (sc, subps, fail_lbl, lenv, st) = match subps {
    Nil => (lenv, st)
    Cons(p, rest) => {
        let (pay, st1) = emit_call((st, s3(("ptr @ash_rt_ctor_payload(ptr ", sc, ")"))))
        match rest {
            Nil => lower_pat((pay, p, fail_lbl, lenv, st1))
            Cons(_, _) => lower_pat_tuple((pay, subps, 0, fail_lbl, lenv, st1))
        }
    }
}

lower_pat : (String, C.CorePattern, String, List<(ID.BinderId, LocalSlot)>, EmitState) -> (List<(ID.BinderId, LocalSlot)>, EmitState)
lower_pat (sc, pat, fail_lbl, lenv, st) = match pat {
    C.CPatWildcard(_, _) => (lenv, st)
    C.CPatUnit(_, _) => (lenv, st)
    C.CPatVar(bid, _, _, _) => (Cons((bid, SlotReg(sc)), lenv), st)
    C.CPatBool(true, _, _) => {
        let (ok, st1) = emit_call((st, s3(("i32 @ash_rt_is_bool(ptr ", sc, ", i32 1)"))))
        (lenv, branch_i32((ok, fail_lbl, st1)))
    }
    C.CPatBool(false, _, _) => {
        let (ok, st1) = emit_call((st, s3(("i32 @ash_rt_is_bool(ptr ", sc, ", i32 0)"))))
        (lenv, branch_i32((ok, fail_lbl, st1)))
    }
    C.CPatTuple(ps, _, _) => {
        let (ok, st1) = emit_call((st, s5(("i32 @ash_rt_is_tuple(ptr ", sc, ", i64 ", int_to_string(length(ps)), ")"))))
        lower_pat_tuple((sc, ps, 0, fail_lbl, lenv, branch_i32((ok, fail_lbl, st1))))
    }
    C.CPatConstructor(cid, subps, _, _) => {
        let (ok, st1) = emit_call((st, s5(("i32 @ash_rt_is_ctor(ptr ", sc, ", i64 ", int_to_string(IR.pack_ctor_tag(cid)), ")"))))
        lower_pat_ctor((sc, subps, fail_lbl, lenv, branch_i32((ok, fail_lbl, st1))))
    }
}

lower_let : (C.CorePattern, C.CoreExpr, C.CoreExpr, List<(ID.BinderId, LocalSlot)>, Bool, EmitState) -> (String, EmitState)
lower_let (pat, rhs, body, lenv, is_tail, st) = {
    let (rr, st1) = lower_expr((rhs, lenv, false, st))
    match pat {
        C.CPatWildcard(_, _) => lower_expr((body, lenv, is_tail, st1))
        C.CPatUnit(_, _) => lower_expr((body, lenv, is_tail, st1))
        C.CPatVar(bid, _, _, _) => lower_expr((body, Cons((bid, SlotReg(rr)), lenv), is_tail, st1))
        _ => {
            let (fail_lbl, st2) = fresh_lbl(st1)
            let (done_lbl, st3) = fresh_lbl(st2)
            let (slot, st4) = emit_reg((st3, "alloca ptr"))
            let (lenv2, st5) = lower_pat((rr, pat, fail_lbl, lenv, st4))
            let (br, st6) = lower_expr((body, lenv2, false, st5))
            let st7 = emit_line((st6, s5(("  store ptr ", br, ", ptr ", slot, s3(("\n  br label %", done_lbl, "\n"))))))
            let st8 = emit_line((st7, s3((fail_lbl, ":\n  call void @ash_rt_panic_match()\n  unreachable\n", concat((done_lbl, ":\n"))))))
            emit_reg((st8, concat(("load ptr, ptr ", slot))))
        }
    }
}

alloc_rec_cells : (List<C.CoreRecDef>, List<(ID.BinderId, LocalSlot)>, List<String>, EmitState) -> (List<(ID.BinderId, LocalSlot)>, List<String>, EmitState)
alloc_rec_cells (defs, lenv, cells, st) = match defs {
    Nil => (lenv, reverse(cells), st)
    Cons(C.CoreRecDef(bid, _, _, _, _), rest) => {
        let (cr, st1) = emit_call((st, "ptr @ash_rt_cell_new()"))
        alloc_rec_cells((rest, Cons((bid, SlotCell(cr)), lenv), Cons(cr, cells), st1))
    }
}

init_rec_cells : (List<C.CoreRecDef>, List<String>, List<(ID.BinderId, LocalSlot)>, EmitState) -> EmitState
init_rec_cells (defs, cells, lenv, st) = match defs {
    Nil => st
    Cons(C.CoreRecDef(_, _, _, rhs, _), dr) => match cells {
        Nil => st
        Cons(cr, cs) => {
            let (vr, st1) = lower_expr((rhs, lenv, false, st))
            init_rec_cells((dr, cs, lenv, emit_line((st1, s5(("  call void @ash_rt_cell_set(ptr ", cr, ", ptr ", vr, ")\n"))))))
        }
    }
}

lower_match_arms : (String, List<C.CoreMatchArm>, String, String, List<(ID.BinderId, LocalSlot)>, EmitState) -> EmitState
lower_match_arms (sc, arms, slot, done_lbl, lenv, st) = match arms {
    Nil => emit_line((st, "  call void @ash_rt_panic_match()\n  unreachable\n"))
    Cons(C.CoreMatchArm(pat, body, _), rest) => {
        let (next_lbl, st1) = fresh_lbl(st)
        let (lenv2, st2) = lower_pat((sc, pat, next_lbl, lenv, st1))
        let (br, st3) = lower_expr((body, lenv2, false, st2))
        let st4 = emit_line((st3, s5(("  store ptr ", br, ", ptr ", slot, s5(("\n  br label %", done_lbl, "\n", next_lbl, ":\n"))))))
        lower_match_arms((sc, rest, slot, done_lbl, lenv, st4))
    }
}

lookup_foreign : (ID.EffectId, List<C.CoreForeignSymbol>) -> Option<C.CoreForeignSymbol>
lookup_foreign (eid, syms) = match syms {
    Nil => None
    Cons(sym, rest) => {
        let C.CoreForeignSymbol(seid, _, _, _, _, _, _) = sym
        match ID.effect_id_equal((eid, seid)) {
            true => Some(sym)
            false => lookup_foreign((eid, rest))
        }
    }
}

unbox_foreign_one : (String, IR.CAbiTy, EmitState) -> (String, EmitState)
unbox_foreign_one (vr, abi, st) = {
    let fn_sig = match abi {
        IR.AbiI8 => "i8 @ash_rt_unbox_i8"
        IR.AbiU8 => "i8 @ash_rt_unbox_i8"
        IR.AbiI16 => "i16 @ash_rt_unbox_i16"
        IR.AbiU16 => "i16 @ash_rt_unbox_i16"
        IR.AbiI32 => "i32 @ash_rt_unbox_i32"
        IR.AbiU32 => "i32 @ash_rt_unbox_i32"
        IR.AbiI64 => "i64 @ash_rt_unbox_i64"
        IR.AbiU64 => "i64 @ash_rt_unbox_u64"
        IR.AbiF32 => "float @ash_rt_unbox_f32"
        IR.AbiF64 => "double @ash_rt_unbox_f64"
        IR.AbiBytesArg => "ptr @ash_rt_bytes_ptr"
        _ => "ptr @ash_rt_unbox_addr"
    }
    let (r, st1) = emit_call((st, s3((fn_sig, "(ptr ", concat((vr, ")"))))))
    (s3((IR.abi_ty_llvm(abi), " ", r)), st1)
}

unbox_foreign_tuple : (String, List<T.Ty>, Int, List<String>, EmitState) -> (List<String>, EmitState)
unbox_foreign_tuple (tr, tys, idx, acc, st) = match tys {
    Nil => (reverse(acc), st)
    Cons(t, rest) => {
        let (el, st1) = emit_call((st, s5(("ptr @ash_rt_tuple_get(ptr ", tr, ", i64 ", int_to_string(idx), ")"))))
        let (a, st2) = unbox_foreign_one((el, IR.classify_foreign_ty((t, false)), st1))
        unbox_foreign_tuple((tr, rest, I.add((idx, 1)), Cons(a, acc), st2))
    }
}

unbox_foreign_args : (String, T.Ty, EmitState) -> (String, EmitState)
unbox_foreign_args (ar, dom, st) = match dom {
    T.TyPrim(A.PrimUnit) => ("", st)
    T.TyTuple(es) => {
        let (args, st1) = unbox_foreign_tuple((ar, es, 0, Nil, st))
        (join((", ", args)), st1)
    }
    _ => unbox_foreign_one((ar, IR.classify_foreign_ty((dom, false)), st))
}

box_signed : (String, String, String, EmitState) -> (String, EmitState)
box_signed (rr, ty_s, kind, st) = {
    let (ext, st1) = emit_reg((st, s5(("sext ", ty_s, " ", rr, " to i64"))))
    emit_call((st1, s5(("ptr @ash_rt_scalar_i64(i32 ", kind, ", i64 ", ext, ")"))))
}

box_unsigned : (String, String, String, EmitState) -> (String, EmitState)
box_unsigned (rr, ty_s, kind, st) = {
    let (ext, st1) = emit_reg((st, s5(("zext ", ty_s, " ", rr, " to i64"))))
    emit_call((st1, s5(("ptr @ash_rt_scalar_u64(i32 ", kind, ", i64 ", ext, ")"))))
}

foreign_scalar_kind : T.Ty -> String
foreign_scalar_kind ty = match ty {
    T.TyNominal(ID.NominalId(ID.ModuleId(mid), ord, _), _) => match I.equal((mid, 104)) {
        true => int_to_string(ord)
        false => "7"
    }
    _ => "7"
}

box_foreign_ret : (String, IR.CAbiTy, String, EmitState) -> (String, EmitState)
box_foreign_ret (rr, abi, kind, st) = match abi {
    IR.AbiI8 => box_signed((rr, "i8", kind, st))
    IR.AbiU8 => box_unsigned((rr, "i8", kind, st))
    IR.AbiI16 => box_signed((rr, "i16", kind, st))
    IR.AbiU16 => box_unsigned((rr, "i16", kind, st))
    IR.AbiI32 => box_signed((rr, "i32", kind, st))
    IR.AbiU32 => box_unsigned((rr, "i32", kind, st))
    IR.AbiI64 => emit_call((st, s5(("ptr @ash_rt_scalar_i64(i32 ", kind, ", i64 ", rr, ")"))))
    IR.AbiU64 => emit_call((st, s5(("ptr @ash_rt_scalar_u64(i32 ", kind, ", i64 ", rr, ")"))))
    IR.AbiF32 => {
        let (ext, st1) = emit_reg((st, s3(("fpext float ", rr, " to double"))))
        emit_call((st1, s3(("ptr @ash_rt_float(double ", ext, ")"))))
    }
    IR.AbiF64 => emit_call((st, s3(("ptr @ash_rt_float(double ", rr, ")"))))
    IR.AbiBytesRet => emit_call((st, s3(("ptr @ash_rt_bytes_from_slice({ ptr, i64 } ", rr, ")"))))
    _ => emit_call((st, s3(("ptr @ash_rt_addr(ptr ", rr, ")"))))
}

invoke_foreign : (String, String, IR.CAbiTy, String, EmitState) -> (String, EmitState)
invoke_foreign (sym, args, ret_abi, kind, st) = match ret_abi {
    IR.AbiVoid => emit_call((emit_line((st, s5(("  call void @", sym, "(", args, ")\n")))), "ptr @ash_rt_unit()"))
    _ => {
        let (rr, st1) = emit_call((st, s5((IR.abi_ty_llvm(ret_abi), " @", sym, "(", concat((args, ")"))))))
        box_foreign_ret((rr, ret_abi, kind, st1))
    }
}

lower_foreign : (ID.EffectId, C.CoreExpr, List<(ID.BinderId, LocalSlot)>, EmitState) -> (String, EmitState)
lower_foreign (eid, arg, lenv, st) = {
    let (ar, st1) = lower_expr((arg, lenv, false, st))
    match lookup_foreign((eid, state_foreigns(st1))) {
        None => emit_call((st1, "ptr @ash_rt_unit()"))
        Some(C.CoreForeignSymbol(_, _, _, sym, dom, cod, _)) => {
            let (args, st2) = unbox_foreign_args((ar, dom, st1))
            invoke_foreign((sym, args, IR.classify_foreign_ty((cod, true)), foreign_scalar_kind(cod), st2))
        }
    }
}

lower_expr : (C.CoreExpr, List<(ID.BinderId, LocalSlot)>, Bool, EmitState) -> (String, EmitState)
lower_expr (expr, lenv, is_tail, st) = match expr {
    C.CExprVal(cv) => lower_val((cv, lenv, st))
    C.CExprTuple(es, _, _) => {
        let (regs, st1) = lower_tuple_elems((es, lenv, Nil, st))
        let (tr, st2) = emit_call((st1, s3(("ptr @ash_rt_tuple_new(i64 ", int_to_string(length(regs)), ")"))))
        (tr, emit_tuple_stores((tr, regs, 0, st2)))
    }
    C.CExprApp(f, a, _, _) => lower_app((f, a, lenv, is_tail, st))
    C.CExprEvidence(_, e, _, _) => lower_expr((e, lenv, is_tail, st))
    C.CExprInfix(op, l, r, _, _) => lower_infix((op, l, r, lenv, is_tail, st))
    C.CExprLet(pat, rhs, body, _, _) => lower_let((pat, rhs, body, lenv, is_tail, st))
    C.CExprLetMethod(_, _, bid, _, rhs, body, _, _) => {
        let (rr, st1) = lower_expr((rhs, lenv, false, st))
        lower_expr((body, Cons((bid, SlotReg(rr)), lenv), is_tail, st1))
    }
    C.CExprLetRec(defs, body, _, _) => {
        let (lenv2, cells, st1) = alloc_rec_cells((defs, lenv, Nil, st))
        lower_expr((body, lenv2, is_tail, init_rec_cells((defs, cells, lenv2, st1))))
    }
    C.CExprMatch(sc, arms, _, _) => {
        let (sr, st1) = lower_expr((sc, lenv, false, st))
        let (slot, st2) = emit_reg((st1, "alloca ptr"))
        let (done_lbl, st3) = fresh_lbl(st2)
        let st4 = lower_match_arms((sr, arms, slot, done_lbl, lenv, st3))
        emit_reg((emit_line((st4, concat((done_lbl, ":\n")))), concat(("load ptr, ptr ", slot))))
    }
    C.CExprScope(_, body, _, _) => lower_expr((body, lenv, is_tail, st))
    C.CExprHole(_, _, _) => emit_call((emit_line((st, "  call void @ash_rt_panic_hole()\n")), "ptr @ash_rt_unit()"))
    C.CExprOp(C.OpForeignRequest(eid, _, arg), _, _) => lower_foreign((eid, arg, lenv, st))
    _ => emit_call((st, "ptr @ash_rt_unit()"))
}

foreign_arg_tys : T.Ty -> String
foreign_arg_tys dom = match dom {
    T.TyPrim(A.PrimUnit) => ""
    T.TyTuple(es) => join((", ", foreign_arg_list(es)))
    _ => IR.abi_ty_llvm(IR.classify_foreign_ty((dom, false)))
}

foreign_arg_list : List<T.Ty> -> List<String>
foreign_arg_list tys = match tys {
    Nil => Nil
    Cons(t, rest) => Cons(IR.abi_ty_llvm(IR.classify_foreign_ty((t, false))), foreign_arg_list(rest))
}

str_in : (String, List<String>) -> Bool
str_in (s, xs) = match xs {
    Nil => false
    Cons(x, rest) => match S.equal((s, x)) {
        true => true
        false => str_in((s, rest))
    }
}

emit_foreign_decls : (List<C.CoreForeignSymbol>, List<String>, List<String>) -> List<String>
emit_foreign_decls (syms, seen, acc) = match syms {
    Nil => acc
    Cons(C.CoreForeignSymbol(_, _, _, sym, dom, cod, _), rest) => match str_in((sym, seen)) {
        true => emit_foreign_decls((rest, seen, acc))
        false => {
            let d = s5(("declare ", IR.abi_ty_llvm(IR.classify_foreign_ty((cod, true))), " @", sym, s3(("(", foreign_arg_tys(dom), ")\n"))))
            emit_foreign_decls((rest, Cons(sym, seen), Cons(d, acc)))
        }
    }
}

emit_global_slots : (List<C.CoreGlobal>, List<String>) -> List<String>
emit_global_slots (gs, acc) = match gs {
    Nil => acc
    Cons(g, rest) => {
        let C.GlobalFields(bid, _, _, _, _, _) = C.global_fields(g)
        emit_global_slots((rest, Cons(concat((IR.mangle_global(bid), " = internal global ptr null\n")), acc)))
    }
}

lower_globals : (List<C.CoreGlobal>, EmitState) -> EmitState
lower_globals (gs, st) = match gs {
    Nil => st
    Cons(g, rest) => {
        let C.GlobalFields(bid, _, _, body, _, _) = C.global_fields(g)
        let (r, st1) = lower_expr((body, Nil, false, st))
        lower_globals((rest, emit_line((st1, s5(("  store ptr ", r, ", ptr ", IR.mangle_global(bid), "\n"))))))
    }
}

scheme_ret_ty : T.Scheme -> T.Ty
scheme_ret_ty (T.Scheme(_, _, ty)) = match ty {
    T.TyFun(_, cod, _) => cod
    _ => ty
}

find_main : (List<C.CoreGlobal>, ID.ModuleId) -> Option<(ID.BinderId, T.Ty)>
find_main (gs, entry_mid) = match gs {
    Nil => None
    Cons(g, rest) => {
        let C.GlobalFields(bid, name, sch, _, _, _) = C.global_fields(g)
        let ID.BinderId(owner, _) = bid
        match ID.module_id_equal((owner, entry_mid)) {
            true => match S.equal((name, "main")) {
                true => Some((bid, scheme_ret_ty(sch)))
                false => find_main((rest, entry_mid))
            }
            false => find_main((rest, entry_mid))
        }
    }
}

emit_ctor_meta : (List<(ID.ConstructorId, String, Bool)>, List<String>, EmitState) -> (List<String>, EmitState)
emit_ctor_meta (ctors, acc, st) = match ctors {
    Nil => (reverse(acc), st)
    Cons((cid, name, is_nt), rest) => {
        let (gn, _, st1) = intern_string((st, name))
        let nt_s = match is_nt {
            true => ", i32 1 }"
            false => ", i32 0 }"
        }
        let item = s5(("%AshCtorMeta { i64 ", int_to_string(IR.pack_ctor_tag(cid)), ", ptr ", gn, nt_s))
        emit_ctor_meta((rest, Cons(item, acc), st1))
    }
}

build_entry_ir : (Option<ID.BinderId>, Int, String, List<String>, List<String>) -> List<String>
build_entry_ir (mbid, cnt, ty_g, init_ls, f_rev) = {
    let init_rev = Cons("  ret void\n}\n\n", append((init_ls, Cons("define internal void @ash_init_globals() {\nentry:\n", f_rev))))
    let entry_fn = match mbid {
        Some(b) => s3(("define internal ptr @ash_main_entry() {\nentry:\n  call void @ash_init_globals()\n  %m = load ptr, ptr ", IR.mangle_global(b), "\n  %u = call ptr @ash_rt_unit()\n  %r = call ptr @ash_rt_apply(ptr %m, ptr %u)\n  ret ptr %r\n}\n\n"))
        None => "define internal ptr @ash_main_entry() {\nentry:\n  call void @ash_init_globals()\n  %u = call ptr @ash_rt_unit()\n  ret ptr %u\n}\n\n"
    }
    let main_fn = s5(("define i32 @main(i32 %argc, ptr %argv) {\nentry:\n  %rc = call i32 @ash_rt_run_main(i32 %argc, ptr %argv, ptr @ash_main_entry, ptr @ash_ctor_meta, i64 ", int_to_string(cnt), ", ptr ", ty_g, ")\n  ret i32 %rc\n}\n"))
    Cons(main_fn, Cons(entry_fn, init_rev))
}

join_rev_sep : (List<String>, String, List<String>) -> List<String>
join_rev_sep (items, sep, acc) = match items {
    Nil => acc
    Cons(x, Nil) => Cons(x, acc)
    Cons(x, rest) => join_rev_sep((rest, sep, Cons(sep, Cons(x, acc))))
}

/// Lowers a validated `CoreProgram`, `NameTable`, and `entry_mid` into deterministic chunked LLVM IR UTF-8 bytes.
pub emit_llvm_ir_chunks : (C.CoreProgram, FM.NameTable, ID.ModuleId) -> List<Bytes>
emit_llvm_ir_chunks (prog, nt, entry_mid) = {
    let C.CoreProgram(_, _, gs, _, fgs) = prog
    let FM.NameTable(_, ctors) = nt
    let st1 = lower_globals((gs, EmitState(1, Nil, Nil, Nil, fgs)))
    let (mbid, rty_s) = match find_main((gs, entry_mid)) {
        Some((b, rty)) => (Some(b), FM.format_ty((nt, rty)))
        None => (None, "Unit")
    }
    let (ty_g, _, st2) = intern_string((st1, rty_s))
    let (citems, EmitState(_, cs, fs, init_ls, _)) = emit_ctor_meta((ctors, Nil, st2))
    let cnt = length(citems)
    let hdr = emit_global_slots((gs, Cons("\n", emit_foreign_decls((fgs, Nil, IR.runtime_header_lines ())))))
    let c_base = append((cs, Cons("\n", hdr)))
    let c_rev = match I.equal((cnt, 0)) {
        true => Cons("@ash_ctor_meta = private constant [1 x %AshCtorMeta] [%AshCtorMeta { i64 0, ptr null, i32 0 }]\n\n", c_base)
        false => Cons("]\n\n", join_rev_sep((citems, ", ", Cons(s3(("@ash_ctor_meta = private constant [", int_to_string(cnt), " x %AshCtorMeta] [")), c_base))))
    }
    let f_rev = append((fs, c_rev))
    IR.lines_to_chunks(build_entry_ir((mbid, cnt, ty_g, init_ls, f_rev)))
}
