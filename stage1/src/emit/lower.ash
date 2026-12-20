//! Pure Core-to-LLVM-IR lowering pipeline for Stage-1 standalone executables (TASK-0116, AD-0018).
import @builtin.bytes as B
import @builtin.integer as I
import @builtin.string as S
import @std.core.option (Option, None, Some)
import @std.core.ord (Ordering, Lt, compare_int)
import @std.data.list (List, Nil, Cons, length, reverse)
import @std.text.string (concat, join)
import @stage1.surface.ast as A
import @stage1.resolve.ids as ID
import @stage1.types.ty as T
import @stage1.core.core as C
import @stage1.eval.format as FM
import @stage1.types.float_literal as Float
import @stage1.emit.ir as IR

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

rev_app : (List<String>, List<String>) -> List<String>
rev_app (Nil, acc) = acc
rev_app (Cons(x, r), acc) = rev_app((r, Cons(x, acc)))

e5 : (EmitState, String, String, String, String, String) -> EmitState
e5 (EmitState(n, cs, fs, bs, fgs), a, b, c, d, e) = EmitState(n, cs, fs, Cons(e, Cons(d, Cons(c, Cons(b, Cons(a, bs))))), fgs)

emit_call : (EmitState, String) -> (String, EmitState)
emit_call (st, sig) = {
    let (r, st1) = fresh_reg(st)
    (r, e5((st1, "  ", r, " = call ", sig, "\n")))
}

c5 : (EmitState, String, String, String, String, String) -> (String, EmitState)
c5 (st, a, b, c, d, e) = {
    let (r, st1) = fresh_reg(st)
    (r, e5((e5((st1, "  ", r, " = call ", a, b)), c, d, e, "\n", "")))
}

intern_string : (EmitState, String) -> (String, Int, EmitState)
intern_string (EmitState(n, cs, fs, bs, fgs), s) = {
    let raw = S.to_utf8(s)
    let len = B.length(raw)
    let gname = concat(("@.str.", IR.int_s(n)))
    let cs0 = Cons(" x i8] c\"", Cons(IR.int_s(I.add((len, 1))), Cons(" = private unnamed_addr constant [", Cons(gname, cs))))
    let cs1 = Cons("\\00\"\n", IR.push_esc_rev((raw, cs0)))
    (gname, len, EmitState(I.add((n, 1)), cs1, fs, bs, fgs))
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
binder_in (_, Nil) = false
binder_in (bid, Cons(x, rest)) = match ID.binder_id_equal((bid, x)) {
    true => true
    false => binder_in((bid, rest))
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
    false => match lookup_local((bid, acc)) {
        Some(_) => acc
        None => match lookup_local((bid, outer)) {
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
    C.CExprOp(C.OpEffectRequest(_, _, _, Some(arg)), _, _) => fv_expr((arg, outer, bound, acc))
    C.CExprOp(C.OpForeignRequest(_, _, _, arg), _, _) => fv_expr((arg, outer, bound, acc))
    C.CExprOp(C.OpNativeInterpret(_, body), _, _) => fv_expr((body, outer, bound, acc))
    _ => acc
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
        S.Decoded(s) => s
        S.InvalidUtf8 => "0"
    }
}

lower_var : (ID.BinderId, List<(ID.BinderId, LocalSlot)>, EmitState) -> (String, EmitState)
lower_var (bid, lenv, st) = match lookup_local((bid, lenv)) {
    Some(SlotReg(r)) => (r, st)
    Some(SlotCell(cr)) => c5((st, "ptr @ash_rt_cell_get(ptr ", cr, ")", "", ""))
    None => match IR.is_runtime_builtin(bid) {
        true => c5((st, "ptr @ash_rt_closure(ptr ", IR.mangle_builtin(bid), ", ptr null)", "", ""))
        false => {
            let ID.BinderId(ID.ModuleId(mid), _) = bid
            match I.equal((mid, 105)) {
                true => emit_call((st, "ptr @ash_rt_unit()"))
                false => {
                    let (r, st1) = fresh_reg(st)
                    (r, e5((st1, "  ", r, " = load ptr, ptr ", IR.mangle_global(bid), "\n")))
                }
            }
        }
    }
}

emit_env_stores : (String, List<(ID.BinderId, LocalSlot)>, Int, EmitState) -> EmitState
emit_env_stores (env_r, caps, idx, st) = match caps {
    Nil => st
    Cons((_, slot), rest) => {
        let sr = match slot {
            SlotReg(r) => r
            SlotCell(r) => r
        }
        emit_env_stores((env_r, rest, I.add((idx, 1)), e5((e5((st, "  call void @ash_rt_env_set(ptr ", env_r, ", i64 ", IR.int_s(idx), ", ptr ")), sr, ")\n", "", "", ""))))
    }
}

unpack_caps : (List<(ID.BinderId, LocalSlot)>, Int, List<(ID.BinderId, LocalSlot)>, EmitState) -> (List<(ID.BinderId, LocalSlot)>, EmitState)
unpack_caps (caps, idx, acc, st) = match caps {
    Nil => (acc, st)
    Cons((bid, orig), rest) => {
        let (r, st1) = c5((st, "ptr @ash_rt_env_get(ptr %env, i64 ", IR.int_s(idx), ")", "", ""))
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
    let fs3 = Cons("\n}\n\n", Cons(res_r, Cons("  ret ptr ", rev_app((reverse(lines), Cons("(ptr %env, ptr %arg) {\nentry:\n", Cons(lam_name, Cons("define internal ptr ", fs2))))))))
    let st2 = EmitState(n2, cs2, fs3, saved, fgs2)
    match caps {
        Nil => c5((st2, "ptr @ash_rt_closure(ptr ", lam_name, ", ptr null)", "", ""))
        Cons(_, _) => {
            let (er, st3) = c5((st2, "ptr @ash_rt_env_new(i64 ", IR.int_s(length(caps)), ")", "", ""))
            let st4 = emit_env_stores((er, caps, 0, st3))
            c5((st4, "ptr @ash_rt_closure(ptr ", lam_name, ", ptr ", er, ")"))
        }
    }
}

lower_int_literal : (String, EmitState) -> (String, EmitState)
lower_int_literal (text, st) = match compare_int((S.byte_length(text), 19)) {
    Lt => c5((st, "ptr @ash_rt_int(i64 ", text, ")", "", ""))
    _ => {
        let (gn, len, st1) = intern_string((st, text))
        c5((st1, "ptr @ash_rt_int_decimal(ptr ", gn, ", i64 ", IR.int_s(len), ")"))
    }
}

lower_val : (C.CoreValue, List<(ID.BinderId, LocalSlot)>, EmitState) -> (String, EmitState)
lower_val (cv, lenv, st) = match cv {
    C.CValUnit(_, _) => emit_call((st, "ptr @ash_rt_unit()"))
    C.CValBool(true, _, _) => emit_call((st, "ptr @ash_rt_bool(i32 1)"))
    C.CValBool(false, _, _) => emit_call((st, "ptr @ash_rt_bool(i32 0)"))
    C.CValInt(lex, _, _) => lower_int_literal((parse_int_lit(lex), st))
    C.CValFloat(bits, ty, _) => match Float.float_tag(ty) {
        Some(tag) => c5((st, "ptr @ash_rt_float_bits(i32 ", IR.int_s(tag), ", i64 ", bits, ")"))
        None => emit_call((st, "ptr @ash_rt_unit()"))
    }
    C.CValString(s, _, _) => {
        let (gn, len, st1) = intern_string((st, s))
        c5((st1, "ptr @ash_rt_string(ptr ", gn, ", i64 ", IR.int_s(len), ")"))
    }
    C.CValVar(bid, _, _) => lower_var((bid, lenv, st))
    C.CValConstructor(cid, T.TyFun(_, _, _, _), _) => c5((st, "ptr @ash_rt_ctor_fn(i64 ", IR.int_s(IR.pack_ctor_tag(cid)), ")", "", ""))
    C.CValConstructor(cid, _, _) => c5((st, "ptr @ash_rt_ctor0(i64 ", IR.int_s(IR.pack_ctor_tag(cid)), ")", "", ""))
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
        true => " = tail call ptr "
        false => " = call ptr "
    }
    match builtin_callee(f) {
        Some(bid) => {
            let (av, st1) = lower_expr((a, lenv, false, st))
            let (r, st2) = fresh_reg(st1)
            (r, e5((e5((st2, "  ", r, kw, IR.mangle_builtin(bid), "(ptr null, ptr ")), av, ")\n", "", "", "")))
        }
        None => {
            let (fv, st1) = lower_expr((f, lenv, false, st))
            let (av, st2) = lower_expr((a, lenv, false, st1))
            let (r, st3) = fresh_reg(st2)
            (r, e5((e5((st3, "  ", r, kw, "@ash_rt_apply(ptr ", fv)), ", ptr ", av, ")\n", "", "")))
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
    Cons(r, rest) => emit_tuple_stores((tr, rest, I.add((idx, 1)), e5((e5((st, "  call void @ash_rt_tuple_set(ptr ", tr, ", i64 ", IR.int_s(idx), ", ptr ")), r, ")\n", "", "", ""))))
}

lower_infix : (A.InfixOp, C.CoreExpr, C.CoreExpr, List<(ID.BinderId, LocalSlot)>, Bool, EmitState) -> (String, EmitState)
lower_infix (op, l, r, lenv, is_tail, st) = {
    let (lv, st1) = lower_expr((l, lenv, false, st))
    let (rv, st2) = lower_expr((r, lenv, false, st1))
    match op {
        A.OpPipeForward => {
            let kw = match is_tail {
                true => " = tail call ptr @ash_rt_apply(ptr "
                false => " = call ptr @ash_rt_apply(ptr "
            }
            let (reg, st3) = fresh_reg(st2)
            (reg, e5((e5((st3, "  ", reg, kw, rv, ", ptr ")), lv, ")\n", "", "", "")))
        }
        A.OpEq => c5((st2, "ptr @ash_rt_infix_eq(ptr ", lv, ", ptr ", rv, ")"))
        A.OpAdd => c5((st2, "ptr @ash_rt_infix_add(ptr ", lv, ", ptr ", rv, ")"))
        A.OpMul => c5((st2, "ptr @ash_rt_infix_mul(ptr ", lv, ", ptr ", rv, ")"))
        A.OpDiv => c5((st2, "ptr @ash_rt_infix_div(ptr ", lv, ", ptr ", rv, ")"))
        _ => emit_call((st2, "ptr @ash_rt_unit()"))
    }
}

branch_i32 : (String, String, EmitState) -> EmitState
branch_i32 (i32_r, fail_lbl, st) = {
    let (cond_r, st1) = fresh_reg(st)
    let st2 = e5((st1, "  ", cond_r, " = icmp ne i32 ", i32_r, ", 0\n"))
    let (ok_lbl, st3) = fresh_lbl(st2)
    e5((e5((st3, "  br i1 ", cond_r, ", label %", ok_lbl, ", label %")), fail_lbl, "\n", ok_lbl, ":\n", ""))
}

lower_pat_tuple : (String, List<C.CorePattern>, Int, String, List<(ID.BinderId, LocalSlot)>, EmitState) -> (List<(ID.BinderId, LocalSlot)>, EmitState)
lower_pat_tuple (tr, ps, idx, fail_lbl, lenv, st) = match ps {
    Nil => (lenv, st)
    Cons(p, rest) => {
        let (el_r, st1) = c5((st, "ptr @ash_rt_tuple_get(ptr ", tr, ", i64 ", IR.int_s(idx), ")"))
        let (lenv2, st2) = lower_pat((el_r, p, fail_lbl, lenv, st1))
        lower_pat_tuple((tr, rest, I.add((idx, 1)), fail_lbl, lenv2, st2))
    }
}

lower_pat_ctor : (String, List<C.CorePattern>, String, List<(ID.BinderId, LocalSlot)>, EmitState) -> (List<(ID.BinderId, LocalSlot)>, EmitState)
lower_pat_ctor (_, Nil, _, lenv, st) = (lenv, st)
lower_pat_ctor (sc, subps, fail_lbl, lenv, st) = {
    let (pay, st1) = c5((st, "ptr @ash_rt_ctor_payload(ptr ", sc, ")", "", ""))
    match subps {
        Cons(p, Nil) => lower_pat((pay, p, fail_lbl, lenv, st1))
        _ => lower_pat_tuple((pay, subps, 0, fail_lbl, lenv, st1))
    }
}

lower_pat : (String, C.CorePattern, String, List<(ID.BinderId, LocalSlot)>, EmitState) -> (List<(ID.BinderId, LocalSlot)>, EmitState)
lower_pat (sc, pat, fail_lbl, lenv, st) = match pat {
    C.CPatWildcard(_, _) => (lenv, st)
    C.CPatUnit(_, _) => (lenv, st)
    C.CPatVar(bid, _, _, _) => (Cons((bid, SlotReg(sc)), lenv), st)
    C.CPatBool(true, _, _) => {
        let (ok, st1) = c5((st, "i32 @ash_rt_is_bool(ptr ", sc, ", i32 1)", "", ""))
        (lenv, branch_i32((ok, fail_lbl, st1)))
    }
    C.CPatBool(false, _, _) => {
        let (ok, st1) = c5((st, "i32 @ash_rt_is_bool(ptr ", sc, ", i32 0)", "", ""))
        (lenv, branch_i32((ok, fail_lbl, st1)))
    }
    C.CPatTuple(ps, _, _) => {
        let (ok, st1) = c5((st, "i32 @ash_rt_is_tuple(ptr ", sc, ", i64 ", IR.int_s(length(ps)), ")"))
        lower_pat_tuple((sc, ps, 0, fail_lbl, lenv, branch_i32((ok, fail_lbl, st1))))
    }
    C.CPatConstructor(cid, subps, _, _) => {
        let (ok, st1) = c5((st, "i32 @ash_rt_is_ctor(ptr ", sc, ", i64 ", IR.int_s(IR.pack_ctor_tag(cid)), ")"))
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
            let (slot, st4) = fresh_reg(st3)
            let (lenv2, st5) = lower_pat((rr, pat, fail_lbl, lenv, e5((st4, "  ", slot, " = alloca ptr\n", "", ""))))
            let (br, st6) = lower_expr((body, lenv2, is_tail, st5))
            let st7 = e5((e5((st6, "  store ptr ", br, ", ptr ", slot, "\n  br label %")), done_lbl, "\n", fail_lbl, ":\n  call void @ash_rt_panic_match()\n  unreachable\n", done_lbl))
            let (lr, st8) = fresh_reg(e5((st7, ":\n", "", "", "", "")))
            (lr, e5((st8, "  ", lr, " = load ptr, ptr ", slot, "\n")))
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
            init_rec_cells((dr, cs, lenv, e5((st1, "  call void @ash_rt_cell_set(ptr ", cr, ", ptr ", vr, ")\n"))))
        }
    }
}

lower_match_arms : (String, List<C.CoreMatchArm>, String, String, List<(ID.BinderId, LocalSlot)>, Bool, EmitState) -> EmitState
lower_match_arms (sc, arms, slot, done_lbl, lenv, is_tail, st) = match arms {
    Nil => e5((st, "  call void @ash_rt_panic_match()\n  unreachable\n", "", "", "", ""))
    Cons(C.CoreMatchArm(pat, body, _), rest) => {
        let (next_lbl, st1) = fresh_lbl(st)
        let (lenv2, st2) = lower_pat((sc, pat, next_lbl, lenv, st1))
        let (br, st3) = lower_expr((body, lenv2, is_tail, st2))
        lower_match_arms((sc, rest, slot, done_lbl, lenv, is_tail, e5((e5((st3, "  store ptr ", br, ", ptr ", slot, "\n  br label %")), done_lbl, "\n", next_lbl, ":\n", ""))))
    }
}

lookup_foreign : (ID.EffectId, List<C.CoreForeignSymbol>) -> Option<C.CoreForeignSymbol>
lookup_foreign (eid, syms) = match syms {
    Nil => None
    Cons(sym, rest) => {
        let C.CoreForeignSymbol(seid, _, _, _, _, _, _, _, _) = sym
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
    let (r, st1) = c5((st, fn_sig, "(ptr ", vr, ")", ""))
    (concat((IR.abi_arg_llvm(abi), concat((" ", r)))), st1)
}

unbox_foreign_tuple : (String, List<T.Ty>, Int, List<String>, EmitState) -> (List<String>, EmitState)
unbox_foreign_tuple (tr, tys, idx, acc, st) = match tys {
    Nil => (reverse(acc), st)
    Cons(t, rest) => {
        let (el, st1) = c5((st, "ptr @ash_rt_tuple_get(ptr ", tr, ", i64 ", IR.int_s(idx), ")"))
        let (a, st2) = unbox_foreign_one((el, IR.classify_foreign_ty((t, false)), st1))
        unbox_foreign_tuple((tr, rest, I.add((idx, 1)), Cons(a, acc), st2))
    }
}

unbox_foreign_args : (String, T.Ty, EmitState) -> (String, EmitState)
unbox_foreign_args (ar, dom, st) = match T.unqualify_ty(dom) {
    T.TyPrim(A.PrimUnit) => ("", st)
    T.TyTuple(es) => {
        let (args, st1) = unbox_foreign_tuple((ar, es, 0, Nil, st))
        (join((", ", args)), st1)
    }
    _ => unbox_foreign_one((ar, IR.classify_foreign_ty((dom, false)), st))
}

box_ext : (String, String, String, String, String, EmitState) -> (String, EmitState)
box_ext (rr, op, ty_s, rt_fn, kind, st) = {
    let (ext, st1) = fresh_reg(st)
    let st2 = e5((e5((st1, "  ", ext, op, ty_s, " ")), rr, " to i64\n", "", "", ""))
    c5((st2, rt_fn, kind, ", i64 ", ext, ")"))
}

box_foreign_ret : (String, IR.CAbiTy, String, EmitState) -> (String, EmitState)
box_foreign_ret (rr, abi, kind, st) = match abi {
    IR.AbiI8 => box_ext((rr, " = sext ", "i8", "ptr @ash_rt_scalar_i64(i32 ", kind, st))
    IR.AbiU8 => box_ext((rr, " = zext ", "i8", "ptr @ash_rt_scalar_u64(i32 ", kind, st))
    IR.AbiI16 => box_ext((rr, " = sext ", "i16", "ptr @ash_rt_scalar_i64(i32 ", kind, st))
    IR.AbiU16 => box_ext((rr, " = zext ", "i16", "ptr @ash_rt_scalar_u64(i32 ", kind, st))
    IR.AbiI32 => box_ext((rr, " = sext ", "i32", "ptr @ash_rt_scalar_i64(i32 ", kind, st))
    IR.AbiU32 => box_ext((rr, " = zext ", "i32", "ptr @ash_rt_scalar_u64(i32 ", kind, st))
    IR.AbiI64 => c5((st, "ptr @ash_rt_scalar_i64(i32 ", kind, ", i64 ", rr, ")"))
    IR.AbiU64 => c5((st, "ptr @ash_rt_scalar_u64(i32 ", kind, ", i64 ", rr, ")"))
    IR.AbiF32 => c5((st, "ptr @ash_rt_box_f32(float ", rr, ")", "", ""))
    IR.AbiF64 => c5((st, "ptr @ash_rt_box_f64(double ", rr, ")", "", ""))
    IR.AbiBytesRet => c5((st, "ptr @ash_rt_bytes_from_slice({ ptr, i64 } ", rr, ")", "", ""))
    IR.AbiAddrPair => {
        let (p0, st1) = fresh_reg(st)
        let st2 = e5((st1, "  ", p0, " = extractvalue { ptr, ptr } ", rr, ", 0\n"))
        let (p1, st3) = fresh_reg(st2)
        let st4 = e5((st3, "  ", p1, " = extractvalue { ptr, ptr } ", rr, ", 1\n"))
        let (b0, st5) = c5((st4, "ptr @ash_rt_addr(ptr ", p0, ")", "", ""))
        let (b1, st6) = c5((st5, "ptr @ash_rt_addr(ptr ", p1, ")", "", ""))
        let (tr, st7) = c5((st6, "ptr @ash_rt_tuple_new(i64 2)", "", "", "", ""))
        let st8 = e5((st7, "  call void @ash_rt_tuple_set(ptr ", tr, ", i64 0, ptr ", b0, ")\n"))
        (tr, e5((st8, "  call void @ash_rt_tuple_set(ptr ", tr, ", i64 1, ptr ", b1, ")\n")))
    }
    _ => c5((st, "ptr @ash_rt_addr(ptr ", rr, ")", "", ""))
}

invoke_foreign : (String, String, IR.CAbiTy, String, EmitState) -> (String, EmitState)
invoke_foreign (sym, args, ret_abi, kind, st) = match ret_abi {
    IR.AbiVoid => emit_call((e5((st, "  call void @", sym, "(", args, ")\n")), "ptr @ash_rt_unit()"))
    _ => {
        let (rr, st1) = c5((st, IR.abi_ret_llvm(ret_abi), " @", sym, "(", concat((args, ")"))))
        box_foreign_ret((rr, ret_abi, kind, st1))
    }
}

lower_foreign : (ID.EffectId, C.CoreExpr, List<(ID.BinderId, LocalSlot)>, EmitState) -> (String, EmitState)
lower_foreign (eid, arg, lenv, st) = {
    let (ar, st1) = lower_expr((arg, lenv, false, st))
    let EmitState(_, _, _, _, fgs) = st1
    match lookup_foreign((eid, fgs)) {
        None => emit_call((st1, "ptr @ash_rt_unit()"))
        Some(C.CoreForeignSymbol(_, _, _, sym, _, dom, cod, _, _)) => {
            let (args, st2) = unbox_foreign_args((ar, dom, st1))
            let sc_kind = match T.unqualify_ty(cod) {
                T.TyNominal(ID.NominalId(ID.ModuleId(mid), ord, _), _) => match I.equal((mid, 104)) {
                    true => IR.int_s(ord)
                    false => "7"
                }
                _ => "7"
            }
            invoke_foreign((sym, args, IR.classify_foreign_ty((cod, true)), sc_kind, st2))
        }
    }
}

lower_expr : (C.CoreExpr, List<(ID.BinderId, LocalSlot)>, Bool, EmitState) -> (String, EmitState)
lower_expr (expr, lenv, is_tail, st) = match expr {
    C.CExprVal(cv) => lower_val((cv, lenv, st))
    C.CExprTuple(es, _, _) => {
        let (regs, st1) = lower_tuple_elems((es, lenv, Nil, st))
        let (tr, st2) = c5((st1, "ptr @ash_rt_tuple_new(i64 ", IR.int_s(length(regs)), ")", "", ""))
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
        let (slot, st2) = fresh_reg(st1)
        let (done_lbl, st3) = fresh_lbl(e5((st2, "  ", slot, " = alloca ptr\n", "", "")))
        let st4 = lower_match_arms((sr, arms, slot, done_lbl, lenv, is_tail, st3))
        let (lr, st5) = fresh_reg(e5((st4, done_lbl, ":\n", "", "", "")))
        (lr, e5((st5, "  ", lr, " = load ptr, ptr ", slot, "\n")))
    }
    C.CExprScope(_, body, _, _) => lower_expr((body, lenv, is_tail, st))
    C.CExprHole(_, _, _) => emit_call((e5((st, "  call void @ash_rt_panic_hole()\n", "", "", "", "")), "ptr @ash_rt_unit()"))
    C.CExprOp(C.OpForeignRequest(eid, _, _, arg), _, _) => lower_foreign((eid, arg, lenv, st))
    C.CExprOp(C.OpNativeInterpret(_, body), _, _) => lower_expr((body, lenv, is_tail, st))
    _ => emit_call((st, "ptr @ash_rt_unit()"))
}

foreign_arg_tys : T.Ty -> String
foreign_arg_tys dom = match T.unqualify_ty(dom) {
    T.TyPrim(A.PrimUnit) => ""
    T.TyTuple(es) => join((", ", foreign_arg_list(es)))
    _ => IR.abi_arg_llvm(IR.classify_foreign_ty((dom, false)))
}

foreign_arg_list : List<T.Ty> -> List<String>
foreign_arg_list Nil = Nil
foreign_arg_list (Cons(t, rest)) = Cons(IR.abi_arg_llvm(IR.classify_foreign_ty((t, false))), foreign_arg_list(rest))

str_in : (String, List<String>) -> Bool
str_in (_, Nil) = false
str_in (s, Cons(x, rest)) = match S.equal((s, x)) {
    true => true
    false => str_in((s, rest))
}

emit_foreign_decls : (List<C.CoreForeignSymbol>, List<String>, List<String>) -> List<String>
emit_foreign_decls (Nil, _, acc) = acc
emit_foreign_decls (Cons(C.CoreForeignSymbol(_, _, _, sym, _, dom, cod, _, _), rest), seen, acc) = match str_in((sym, seen)) {
    true => emit_foreign_decls((rest, seen, acc))
    false => {
        let acc1 = Cons(")\n", Cons(foreign_arg_tys(dom), Cons("(", Cons(sym, Cons(" @", Cons(IR.abi_ret_llvm(IR.classify_foreign_ty((cod, true))), Cons("declare ", acc)))))))
        emit_foreign_decls((rest, Cons(sym, seen), acc1))
    }
}

emit_global_slots : (List<C.CoreGlobal>, List<String>) -> List<String>
emit_global_slots (Nil, acc) = acc
emit_global_slots (Cons(g, rest), acc) = {
    let C.GlobalFields(bid, _, _, _, _, _) = C.global_fields(g)
    emit_global_slots((rest, Cons(" = internal global ptr null\n", Cons(IR.mangle_global(bid), acc))))
}

lower_globals : (List<C.CoreGlobal>, EmitState) -> EmitState
lower_globals (Nil, st) = st
lower_globals (Cons(g, rest), st) = {
    let C.GlobalFields(bid, _, _, body, _, _) = C.global_fields(g)
    let (r, st1) = lower_expr((body, Nil, false, st))
    lower_globals((rest, e5((st1, "  store ptr ", r, ", ptr ", IR.mangle_global(bid), "\n"))))
}

find_main : (List<C.CoreGlobal>, ID.ModuleId) -> Option<(ID.BinderId, T.Ty)>
find_main (Nil, _) = None
find_main (Cons(g, rest), entry_mid) = {
    let C.GlobalFields(bid, name, T.Scheme(_, _, ty), _, _, _) = C.global_fields(g)
    let ID.BinderId(owner, _) = bid
    match (ID.module_id_equal((owner, entry_mid)), S.equal((name, "main"))) {
        (true, true) => match ty {
            T.TyFun(_, cod, _, _) => Some((bid, cod))
            _ => Some((bid, ty))
        }
        _ => find_main((rest, entry_mid))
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
        let item = concat(("%AshCtorMeta { i64 ", concat((IR.int_s(IR.pack_ctor_tag(cid)), concat((", ptr ", concat((gn, nt_s))))))))
        emit_ctor_meta((rest, Cons(item, acc), st1))
    }
}

build_entry_ir : (Option<ID.BinderId>, Int, String, List<String>, List<String>) -> List<String>
build_entry_ir (mbid, cnt, ty_g, init_ls, f_rev) = {
    let init_rev = Cons("  ret void\n}\n\n", rev_app((reverse(init_ls), Cons("define internal void @ash_init_globals() {\nentry:\n", f_rev))))
    let entry_rev = match mbid {
        Some(b) => Cons("\n  %u = call ptr @ash_rt_unit()\n  %r = call ptr @ash_rt_apply(ptr %m, ptr %u)\n  ret ptr %r\n}\n\n", Cons(IR.mangle_global(b), Cons("define internal ptr @ash_main_entry() {\nentry:\n  call void @ash_init_globals()\n  %m = load ptr, ptr ", init_rev)))
        None => Cons("define internal ptr @ash_main_entry() {\nentry:\n  call void @ash_init_globals()\n  %u = call ptr @ash_rt_unit()\n  ret ptr %u\n}\n\n", init_rev)
    }
    Cons(")\n  ret i32 %rc\n}\n", Cons(ty_g, Cons(", ptr ", Cons(IR.int_s(cnt), Cons("define i32 @main(i32 %argc, ptr %argv) {\nentry:\n  %rc = call i32 @ash_rt_run_main(i32 %argc, ptr %argv, ptr @ash_main_entry, ptr @ash_ctor_meta, i64 ", entry_rev)))))
}

join_rev_sep : (List<String>, String, List<String>) -> List<String>
join_rev_sep (items, sep, acc) = match items {
    Nil => acc
    Cons(x, Nil) => Cons(x, acc)
    Cons(x, rest) => join_rev_sep((rest, sep, Cons(sep, Cons(x, acc))))
}

/// Lowers a validated `CoreProgram`, `NameTable`, and `entry_mid` into deterministic chunked LLVM IR UTF-8 bytes.
pub emit_llvm_ir_chunks : (C.CoreProgram, FM.NameTable, ID.ModuleId) -> List<Bytes>
emit_llvm_ir_chunks (C.CoreProgram(_, _, gs, _, fgs, _, _), nt, entry_mid) = {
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
    let c_base = rev_app((reverse(cs), Cons("\n", hdr)))
    let c_rev = match I.equal((cnt, 0)) {
        true => Cons("@ash_ctor_meta = private constant [1 x %AshCtorMeta] [%AshCtorMeta { i64 0, ptr null, i32 0 }]\n\n", c_base)
        false => Cons("]\n\n", join_rev_sep((citems, ", ", Cons(" x %AshCtorMeta] [", Cons(IR.int_s(cnt), Cons("@ash_ctor_meta = private constant [", c_base))))))
    }
    IR.lines_to_chunks(build_entry_ir((mbid, cnt, ty_g, init_ls, rev_app((reverse(fs), c_rev)))))
}
