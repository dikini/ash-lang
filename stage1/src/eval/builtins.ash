//! Canonical `@builtin.{integer,bytes,string,machine}` and infix primitive evaluation (AD-0004, AD-0008).
import @builtin.bytes as B
import @builtin.integer as I
import @builtin.machine as M
import @builtin.string as S
import @std.core.option (Option, None, Some)
import @std.core.ord (Ordering, Lt, EqOrd, Gt, compare_int, sub_int, negate_int)
import @std.data.list (List, Nil, Cons, append)
import @std.text.format (parse_int)
import @stage1.source (ByteSpan)
import @stage1.surface.ast as A
import @stage1.resolve.ids as ID
import @stage1.eval.value as V
import @stage1.eval.machine_ops as MO
import @stage1.expand.host as SH

/// Outcome of applying one builtin or infix primitive.
pub type PrimOutcome =
    PrimOk(V.RuntimeValue)
    | PrimErr(V.RuntimeFailure)
    | PrimI32Overflow(ByteSpan)
    | PrimI32ZeroDivisor(ByteSpan)
    | PrimInvokeThunk(V.RuntimeValue, ByteSpan)

/// Syntax operations are present only in a compile-time evaluator environment.
pub syntax_env_entries : Unit -> List<(ID.BinderId, V.RuntimeValue)>
syntax_env_entries () = syntax_entries_from(19)

syntax_entries_from : Int -> List<(ID.BinderId, V.RuntimeValue)>
syntax_entries_from ordinal = match I.equal((ordinal, 0)) {
    true => Nil
    false => Cons((ID.syntax_binder(ordinal), V.VBuiltin(V.BSyntax(ordinal))), syntax_entries_from(sub_int((ordinal, 1))))
}

/// Dispatches one checked syntax service using the current invocation step.
pub apply_syntax : (Int, V.RuntimeValue, ByteSpan, Int) -> PrimOutcome
apply_syntax (ordinal, arg, sp, step) = match SH.apply_service((ordinal, arg, step)) {
    SH.ServiceOk(value) => PrimOk(value)
    SH.ServiceFailed(reason) => PrimErr(V.RuntimeFailure(reason, sp, "Compiler syntax service rejected its argument"))
}

pub quote_env_entries : V.RuntimeValue -> List<(ID.BinderId, V.RuntimeValue)>
quote_env_entries input = match input {
    V.VSyntaxInput(_, span, _, A.DefinitionContext(_, mark, _), _, _) => {
        let literal = (ID.syntax_binder(20), V.VBuiltin(V.BQuote(20, span, mark)))
        let join = (ID.syntax_binder(21), V.VBuiltin(V.BQuote(21, span, mark)))
        let protect = (ID.syntax_binder(22), V.VBuiltin(V.BQuote(22, span, mark)))
        Cons(literal, Cons(join, Cons(protect, Nil)))
    }
    _ => Nil
}

pub apply_quote : (Int, V.RuntimeValue, ByteSpan, Int) -> PrimOutcome
apply_quote (ordinal, arg, span, mark) = match SH.apply_quote((ordinal, arg, span, mark)) {
    SH.ServiceOk(value) => PrimOk(value)
    SH.ServiceFailed(reason) => PrimErr(V.RuntimeFailure(reason, span, "Compiler quotation construction failed"))
}

machine_env_entries : Unit -> List<(ID.BinderId, V.RuntimeValue)>
machine_env_entries () = {
    let mm = ID.ModuleId(104)
    let t = Cons(
        (ID.BinderId(mm, 6), V.VBuiltin(V.BMachineI32Eq)),
        Cons(
        (ID.BinderId(mm, 7), V.VBuiltin(V.BMachineI32CheckedAdd)),
        Cons(
        (ID.BinderId(mm, 8), V.VBuiltin(V.BMachineI32CheckedSub)),
        Cons(
        (ID.BinderId(mm, 9), V.VBuiltin(V.BMachineI32CheckedMul)),
        Cons((ID.BinderId(mm, 10), V.VBuiltin(V.BMachineI32Handle)), append((u32_env_entries (), additional_machine_entries(ID.additional_machine_operations ()))))
        )
        )
        )
    )
    Cons(
        (ID.BinderId(mm, 1), V.VBuiltin(V.BMachineI32FromInt)),
        Cons(
        (ID.BinderId(mm, 2), V.VBuiltin(V.BMachineI32ToInt)),
        Cons(
        (ID.BinderId(mm, 3), V.VBuiltin(V.BMachineI32Add)),
        Cons(
        (ID.BinderId(mm, 4), V.VBuiltin(V.BMachineI32Sub)),
        Cons((ID.BinderId(mm, 5), V.VBuiltin(V.BMachineI32Mul)), t)
        )
        )
        )
    )
}

u32_env_entries : Unit -> List<(ID.BinderId, V.RuntimeValue)>
u32_env_entries () = {
    let (from_int, to_int, div, rem, add, sub, mul, eq, ne, lt, le, gt, ge) = ID.u32_binders ()
    let a = (from_int, V.VBuiltin(V.BMachineU32FromInt))
    let b = (to_int, V.VBuiltin(V.BMachineU32ToInt))
    let c = (div, V.VBuiltin(V.BMachineU32Div))
    let d = (rem, V.VBuiltin(V.BMachineU32Rem))
    let e = (add, V.VBuiltin(V.BMachineU32Add))
    let f = (sub, V.VBuiltin(V.BMachineU32Sub))
    let g = (mul, V.VBuiltin(V.BMachineU32Mul))
    let h = (eq, V.VBuiltin(V.BMachineU32Eq))
    let i = (ne, V.VBuiltin(V.BMachineU32Ne))
    let j = (lt, V.VBuiltin(V.BMachineU32Lt))
    let k = (le, V.VBuiltin(V.BMachineU32Le))
    let l = (gt, V.VBuiltin(V.BMachineU32Gt))
    let m = (ge, V.VBuiltin(V.BMachineU32Ge))
    let comparisons = Cons(h, Cons(i, Cons(j, Cons(k, Cons(l, Cons(m, Nil))))))
    let operations = Cons(e, Cons(f, Cons(g, Cons(c, Cons(d, comparisons)))))
    Cons(a, Cons(b, append((operations, append((extra_scalar_env_entries (), foreign_env_entries ()))))))
}

foreign_env_entries : Unit -> List<(ID.BinderId, V.RuntimeValue)>
foreign_env_entries () = {
    let fm = ID.ModuleId(103)
    Cons((ID.BinderId(fm, 1), V.VBuiltin(V.BForeignNull)), Cons((ID.BinderId(fm, 2), V.VBuiltin(V.BForeignIsNull)), Cons((ID.BinderId(fm, 3), V.VBuiltin(V.BForeignEqual)), Nil)))
}

mk_scalar_env_pair : (Int, Int, Int, Int) -> List<(ID.BinderId, V.RuntimeValue)>
mk_scalar_env_pair (scalar_ord, conv_ord, from_ord, to_ord) = {
    let mm = ID.ModuleId(104)
    Cons((ID.BinderId(mm, from_ord), V.VBuiltin(V.BMachineScalarFromInt(scalar_ord, conv_ord))), Cons((ID.BinderId(mm, to_ord), V.VBuiltin(V.BMachineScalarToInt(scalar_ord))), Nil))
}

extra_scalar_env_entries : Unit -> List<(ID.BinderId, V.RuntimeValue)>
extra_scalar_env_entries () = {
    let s1 = append((mk_scalar_env_pair((1, 20, 24, 25)), mk_scalar_env_pair((2, 21, 26, 27))))
    let s2 = append((mk_scalar_env_pair((3, 22, 28, 29)), mk_scalar_env_pair((4, 23, 30, 31))))
    let s3 = append((mk_scalar_env_pair((7, 24, 32, 33)), mk_scalar_env_pair((8, 25, 34, 35))))
    let s4 = append((mk_scalar_env_pair((9, 26, 36, 37)), mk_scalar_env_pair((10, 27, 38, 39))))
    let s5 = append((mk_scalar_env_pair((13, 28, 40, 41)), mk_scalar_env_pair((14, 29, 42, 43))))
    append((append((append((s1, s2)), append((s3, s4)))), append((s5, mk_scalar_env_pair((15, 30, 44, 45))))))
}

/// Returns the initial binder environment mapping `@builtin.{integer,bytes,string,machine}` IDs to `VBuiltin`.
pub builtin_env_entries : Unit -> List<(ID.BinderId, V.RuntimeValue)>
builtin_env_entries () = {
    let im = ID.ModuleId(100)
    let bm = ID.ModuleId(101)
    let sm = ID.ModuleId(102)
    let str_e = Cons(
        (ID.BinderId(sm, 1), V.VBuiltin(V.BStringToUtf8)),
        Cons(
        (ID.BinderId(sm, 2), V.VBuiltin(V.BStringFromUtf8)),
        Cons(
        (ID.BinderId(sm, 3), V.VBuiltin(V.BStringByteLength)),
        Cons((ID.BinderId(sm, 4), V.VBuiltin(V.BStringEqual)), machine_env_entries ())
        )
        )
    )
    let bytes_e = Cons(
        (ID.BinderId(bm, 1), V.VBuiltin(V.BBytesEmpty)),
        Cons(
        (ID.BinderId(bm, 2), V.VBuiltin(V.BBytesLength)),
        Cons(
        (ID.BinderId(bm, 3), V.VBuiltin(V.BBytesEqual)),
        Cons(
        (ID.BinderId(bm, 4), V.VBuiltin(V.BBytesAppendByte)),
        Cons((ID.BinderId(bm, 5), V.VBuiltin(V.BBytesAt)), str_e)
        )
        )
        )
    )
    Cons(
        (ID.BinderId(im, 1), V.VBuiltin(V.BIntSplitBase256)),
        Cons(
        (ID.BinderId(im, 2), V.VBuiltin(V.BIntAdd)),
        Cons(
        (ID.BinderId(im, 3), V.VBuiltin(V.BIntMul)),
        Cons((ID.BinderId(im, 4), V.VBuiltin(V.BIntEqual)), bytes_e)
        )
        )
    )
}

// --- Integer literal parsing (decimal with optional `_` separators) ---

append_non_underscore : (Bytes, Int) -> Bytes
append_non_underscore (acc, b) = match I.equal((b, 95)) {
    true => acc
    false => match B.append_byte((acc, b)) {
        B.BytesAppended(next_acc) => next_acc
        B.InvalidByte => acc
    }
}

strip_underscores_loop : (Bytes, Int, Int, Bytes) -> Bytes
strip_underscores_loop (raw, idx, len, acc) = match compare_int((idx, len)) {
    Lt => match B.at((raw, idx)) {
        B.ByteAt(b) => strip_underscores_loop((raw, I.add((idx, 1)), len, append_non_underscore((acc, b))))
        B.InvalidIndex => acc
    }
    _ => acc
}

/// Parses an integer literal lexeme into an exact `Int`.
pub parse_int_literal : String -> Option<Int>
parse_int_literal lex = match I.equal((S.byte_length(lex), 1)) {
    true => parse_single_digit(S.to_utf8(lex))
    false => parse_decimal_literal(lex)
}

parse_single_digit : Bytes -> Option<Int>
parse_single_digit raw = match B.at((raw, 0)) {
    B.InvalidIndex => None
    B.ByteAt(byte) => match (compare_int((byte, 48)), compare_int((byte, 58))) {
        (Lt, _) => None
        (_, Lt) => Some(sub_int((byte, 48)))
        _ => None
    }
}

parse_decimal_literal : String -> Option<Int>
parse_decimal_literal lex = {
    let raw = S.to_utf8(lex)
    let cleaned_bytes = strip_underscores_loop((raw, 0, B.length(raw), B.empty ()))
    match S.from_utf8(cleaned_bytes) {
        S.Decoded(s) => parse_int(s)
        S.InvalidUtf8 => None
    }
}

// --- Integer division (O(log(a / b)) binary long division, truncating toward zero) ---

build_div_table : (Int, Int, Int, List<(Int, Int)>) -> List<(Int, Int)>
build_div_table (rem, cur_d, cur_bit, acc) = match compare_int((rem, cur_d)) {
    Lt => acc
    _ => build_div_table((rem, I.add((cur_d, cur_d)), I.add((cur_bit, cur_bit)), Cons((cur_d, cur_bit), acc)))
}

apply_div_table : (Int, Int, List<(Int, Int)>) -> Int
apply_div_table (rem, q, table) = match table {
    Nil => q
    Cons(pair, rest) => {
        let (d, bit) = pair
        match compare_int((rem, d)) {
            Lt => apply_div_table((rem, q, rest))
            _ => apply_div_table((sub_int((rem, d)), I.add((q, bit)), rest))
        }
    }
}

div_pos : (Int, Int) -> Int
div_pos (a, b) = apply_div_table((a, 0, build_div_table((a, b, 1, Nil))))

int_div_trunc : (Int, Int, ByteSpan) -> PrimOutcome
int_div_trunc (a, b, sp) = match I.equal((b, 0)) {
    true => PrimErr(V.RuntimeFailure("runtime.division-by-zero", sp, "Integer division by zero"))
    false => {
        let neg_a = match compare_int((a, 0)) {
            Lt => true
            _ => false
        }
        let neg_b = match compare_int((b, 0)) {
            Lt => true
            _ => false
        }
        let abs_a = match neg_a {
            true => negate_int(a)
            false => a
        }
        let abs_b = match neg_b {
            true => negate_int(b)
            false => b
        }
        let q = div_pos((abs_a, abs_b))
        let res = match neg_a {
            true => match neg_b {
                true => q
                false => negate_int(q)
            }
            false => match neg_b {
                true => negate_int(q)
                false => q
            }
        }
        PrimOk(V.VInt(res))
    }
}

/// Evaluates a Core infix operator on already-evaluated left and right values.
pub apply_infix : (A.InfixOp, V.RuntimeValue, V.RuntimeValue, ByteSpan) -> PrimOutcome
apply_infix (op, lhs, rhs, sp) = match op {
    A.OpEq => PrimOk(V.VBool(V.value_equal((lhs, rhs))))
    A.OpAdd => apply_int_binop((0, lhs, rhs, sp))
    A.OpMul => apply_int_binop((1, lhs, rhs, sp))
    A.OpDiv => apply_int_binop((2, lhs, rhs, sp))
    _ => PrimErr(V.RuntimeFailure("runtime.unsupported-infix", sp, "Unsupported infix operator in pure Core evaluator"))
}

apply_int_binop_values : (Int, Int, Int, ByteSpan) -> PrimOutcome
apply_int_binop_values (tag, a, b, sp) = match I.equal((tag, 0)) {
    true => PrimOk(V.VInt(I.add((a, b))))
    false => match I.equal((tag, 1)) {
        true => PrimOk(V.VInt(I.mul((a, b))))
        false => int_div_trunc((a, b, sp))
    }
}

apply_int_binop : (Int, V.RuntimeValue, V.RuntimeValue, ByteSpan) -> PrimOutcome
apply_int_binop (tag, lhs, rhs, sp) = match lhs {
    V.VInt(a) => match rhs {
        V.VInt(b) => apply_int_binop_values((tag, a, b, sp))
        _ => PrimErr(V.RuntimeFailure("runtime.type-error", sp, "Expected Int right operand"))
    }
    _ => PrimErr(V.RuntimeFailure("runtime.type-error", sp, "Expected Int left operand"))
}

// --- Builtin primitive dispatch ---

unpack_pair : (V.RuntimeValue, ByteSpan) -> Option<(V.RuntimeValue, V.RuntimeValue)>
unpack_pair (val, _) = match val {
    V.VTuple(Cons(a, Cons(b, Nil))) => Some((a, b))
    _ => None
}

apply_int_builtin : (V.BuiltinOp, V.RuntimeValue, ByteSpan) -> PrimOutcome
apply_int_builtin (op, arg, sp) = match op {
    V.BIntSplitBase256 => match arg {
        V.VInt(n) => {
            let split_nid = ID.NominalId(ID.ModuleId(100), 1, false)
            match I.split_base256(n) {
                I.Parts((q, r)) => PrimOk(V.VConstructor(ID.ConstructorId(split_nid, 0), Some(V.VTuple(Cons(V.VInt(q), Cons(V.VInt(r), Nil))))))
                I.Negative => PrimOk(V.VConstructor(ID.ConstructorId(split_nid, 1), None))
            }
        }
        _ => PrimErr(V.RuntimeFailure("runtime.type-error", sp, "@builtin.integer.split_base256 expects Int"))
    }
    V.BIntAdd => match unpack_pair((arg, sp)) {
        Some((V.VInt(a), V.VInt(b))) => PrimOk(V.VInt(I.add((a, b))))
        _ => PrimErr(V.RuntimeFailure("runtime.type-error", sp, "@builtin.integer.add expects (Int, Int)"))
    }
    V.BIntMul => match unpack_pair((arg, sp)) {
        Some((V.VInt(a), V.VInt(b))) => PrimOk(V.VInt(I.mul((a, b))))
        _ => PrimErr(V.RuntimeFailure("runtime.type-error", sp, "@builtin.integer.mul expects (Int, Int)"))
    }
    _ => match unpack_pair((arg, sp)) {
        Some((V.VInt(a), V.VInt(b))) => PrimOk(V.VBool(I.equal((a, b))))
        _ => PrimErr(V.RuntimeFailure("runtime.type-error", sp, "@builtin.integer.equal expects (Int, Int)"))
    }
}

apply_bytes_builtin : (V.BuiltinOp, V.RuntimeValue, ByteSpan) -> PrimOutcome
apply_bytes_builtin (op, arg, sp) = match op {
    V.BBytesEmpty => match arg {
        V.VUnit => PrimOk(V.VBytes(B.empty ()))
        _ => PrimErr(V.RuntimeFailure("runtime.type-error", sp, "@builtin.bytes.empty expects Unit"))
    }
    V.BBytesLength => match arg {
        V.VBytes(bs) => PrimOk(V.VInt(B.length(bs)))
        _ => PrimErr(V.RuntimeFailure("runtime.type-error", sp, "@builtin.bytes.length expects Bytes"))
    }
    V.BBytesEqual => match unpack_pair((arg, sp)) {
        Some((V.VBytes(a), V.VBytes(b))) => PrimOk(V.VBool(B.equal((a, b))))
        _ => PrimErr(V.RuntimeFailure("runtime.type-error", sp, "@builtin.bytes.equal expects (Bytes, Bytes)"))
    }
    V.BBytesAppendByte => match unpack_pair((arg, sp)) {
        Some((V.VBytes(bs), V.VInt(byte))) => {
            let app_nid = ID.NominalId(ID.ModuleId(101), 1, false)
            match B.append_byte((bs, byte)) {
                B.BytesAppended(out) => PrimOk(V.VConstructor(ID.ConstructorId(app_nid, 0), Some(V.VBytes(out))))
                B.InvalidByte => PrimOk(V.VConstructor(ID.ConstructorId(app_nid, 1), None))
            }
        }
        _ => PrimErr(V.RuntimeFailure("runtime.type-error", sp, "@builtin.bytes.append_byte expects (Bytes, Int)"))
    }
    _ => match unpack_pair((arg, sp)) {
        Some((V.VBytes(bs), V.VInt(idx))) => {
            let rd_nid = ID.NominalId(ID.ModuleId(101), 2, false)
            match B.at((bs, idx)) {
                B.ByteAt(b) => PrimOk(V.VConstructor(ID.ConstructorId(rd_nid, 0), Some(V.VInt(b))))
                B.InvalidIndex => PrimOk(V.VConstructor(ID.ConstructorId(rd_nid, 1), None))
            }
        }
        _ => PrimErr(V.RuntimeFailure("runtime.type-error", sp, "@builtin.bytes.at expects (Bytes, Int)"))
    }
}

apply_string_builtin : (V.BuiltinOp, V.RuntimeValue, ByteSpan) -> PrimOutcome
apply_string_builtin (op, arg, sp) = match op {
    V.BStringToUtf8 => match arg {
        V.VString(s) => PrimOk(V.VBytes(S.to_utf8(s)))
        _ => PrimErr(V.RuntimeFailure("runtime.type-error", sp, "@builtin.string.to_utf8 expects String"))
    }
    V.BStringFromUtf8 => match arg {
        V.VBytes(bs) => {
            let dec_nid = ID.NominalId(ID.ModuleId(102), 1, false)
            match S.from_utf8(bs) {
                S.Decoded(s) => PrimOk(V.VConstructor(ID.ConstructorId(dec_nid, 0), Some(V.VString(s))))
                S.InvalidUtf8 => PrimOk(V.VConstructor(ID.ConstructorId(dec_nid, 1), None))
            }
        }
        _ => PrimErr(V.RuntimeFailure("runtime.type-error", sp, "@builtin.string.from_utf8 expects Bytes"))
    }
    V.BStringByteLength => match arg {
        V.VString(s) => PrimOk(V.VInt(S.byte_length(s)))
        _ => PrimErr(V.RuntimeFailure("runtime.type-error", sp, "@builtin.string.byte_length expects String"))
    }
    _ => match unpack_pair((arg, sp)) {
        Some((V.VString(a), V.VString(b))) => PrimOk(V.VBool(S.equal((a, b))))
        _ => PrimErr(V.RuntimeFailure("runtime.type-error", sp, "@builtin.string.equal expects (String, String)"))
    }
}

// --- `@builtin.machine` I32 operations ---

pub classify_i32_range : Int -> V.I32RangeClass
classify_i32_range n = {
    let min_i32 = sub_int((0, 2147483648))
    let max_i32 = 2147483647
    match compare_int((n, min_i32)) {
        Lt => V.RangeNegOverflow
        _ => match compare_int((n, max_i32)) {
            Gt => V.RangePosOverflow
            _ => V.RangeInBounds
        }
    }
}

wrap_i32_arith : Int -> PrimOutcome
wrap_i32_arith n = {
    let arith_nid = ID.NominalId(ID.ModuleId(104), 17, false)
    match V.range_class_to_status(classify_i32_range(n)) {
        V.ArithOk => PrimOk(V.VConstructor(ID.ConstructorId(arith_nid, 0), Some(V.VMachineI32(n))))
        V.ArithOverflow => PrimOk(V.VConstructor(ID.ConstructorId(arith_nid, 2), None))
    }
}

wrap_i32_checked : (Int, ByteSpan) -> PrimOutcome
wrap_i32_checked (n, sp) = match V.range_class_to_status(classify_i32_range(n)) {
    V.ArithOk => PrimOk(V.VMachineI32(n))
    V.ArithOverflow => PrimI32Overflow(sp)
}

unpack_i32_pair : V.RuntimeValue -> Option<(Int, Int)>
unpack_i32_pair val = match val {
    V.VTuple(Cons(a, Cons(b, Nil))) => unpack_i32_two((a, b))
    _ => None
}

unpack_i32_two : (V.RuntimeValue, V.RuntimeValue) -> Option<(Int, Int)>
unpack_i32_two (a, b) = match a {
    V.VMachineI32(x) => match b {
        V.VMachineI32(y) => Some((x, y))
        _ => None
    }
    _ => None
}

apply_machine_arith_op : (Int, Bool, V.RuntimeValue, ByteSpan) -> PrimOutcome
apply_machine_arith_op (kind, checked, arg, sp) = match unpack_i32_pair(arg) {
    None => PrimErr(V.RuntimeFailure("runtime.type-error", sp, "@builtin.machine I32 binary op expects (I32, I32)"))
    Some((a, b)) => {
        let res = match I.equal((kind, 0)) {
            true => I.add((a, b))
            false => match I.equal((kind, 1)) {
                true => sub_int((a, b))
                false => I.mul((a, b))
            }
        }
        match checked {
            true => wrap_i32_checked((res, sp))
            false => wrap_i32_arith(res)
        }
    }
}

apply_machine_builtin : (V.BuiltinOp, V.RuntimeValue, ByteSpan) -> PrimOutcome
apply_machine_builtin (op, arg, sp) = match op {
    V.BMachineU32FromInt => match arg {
        V.VInt(n) => convert_u32(n)
        _ => PrimErr(V.RuntimeFailure("runtime.type-error", sp, "@builtin.machine.u32_from_int expects Int"))
    }
    V.BMachineU32ToInt => match arg {
        V.VMachineU32(n) => PrimOk(V.VInt(M.u32_to_int(n)))
        _ => PrimErr(V.RuntimeFailure("runtime.type-error", sp, "@builtin.machine.u32_to_int expects U32"))
    }
    V.BMachineU32Div => apply_u32_arithmetic((3, arg, sp))
    V.BMachineU32Rem => apply_u32_arithmetic((4, arg, sp))
    V.BMachineU32Add => apply_u32_arithmetic((0, arg, sp))
    V.BMachineU32Sub => apply_u32_arithmetic((1, arg, sp))
    V.BMachineU32Mul => apply_u32_arithmetic((2, arg, sp))
    V.BMachineU32Eq => apply_u32_comparison((0, arg, sp))
    V.BMachineU32Ne => apply_u32_comparison((1, arg, sp))
    V.BMachineU32Lt => apply_u32_comparison((2, arg, sp))
    V.BMachineU32Le => apply_u32_comparison((3, arg, sp))
    V.BMachineU32Gt => apply_u32_comparison((4, arg, sp))
    V.BMachineU32Ge => apply_u32_comparison((5, arg, sp))
    V.BMachineI32FromInt => match arg {
        V.VInt(n) => {
            let conv_nid = ID.NominalId(ID.ModuleId(104), 16, false)
            match classify_i32_range(n) {
                V.RangeInBounds => PrimOk(V.VConstructor(ID.ConstructorId(conv_nid, 0), Some(V.VMachineI32(n))))
                _ => PrimOk(V.VConstructor(ID.ConstructorId(conv_nid, 1), None))
            }
        }
        _ => PrimErr(V.RuntimeFailure("runtime.type-error", sp, "@builtin.machine.i32_from_int expects Int"))
    }
    V.BMachineI32ToInt => match arg {
        V.VMachineI32(n) => PrimOk(V.VInt(n))
        _ => PrimErr(V.RuntimeFailure("runtime.type-error", sp, "@builtin.machine.i32_to_int expects I32"))
    }
    V.BMachineI32Add => apply_machine_arith_op((0, false, arg, sp))
    V.BMachineI32Sub => apply_machine_arith_op((1, false, arg, sp))
    V.BMachineI32Mul => apply_machine_arith_op((2, false, arg, sp))
    V.BMachineI32Eq => match unpack_i32_pair(arg) {
        Some((a, b)) => match I.equal((a, b)) {
            true => PrimOk(V.VMachineI32(1))
            false => PrimOk(V.VMachineI32(0))
        }
        None => PrimErr(V.RuntimeFailure("runtime.type-error", sp, "@builtin.machine.i32_eq expects (I32, I32)"))
    }
    V.BMachineI32CheckedAdd => apply_machine_arith_op((0, true, arg, sp))
    V.BMachineI32CheckedSub => apply_machine_arith_op((1, true, arg, sp))
    V.BMachineI32CheckedMul => apply_machine_arith_op((2, true, arg, sp))
    _ => PrimInvokeThunk(arg, sp)
}

convert_u32 : Int -> PrimOutcome
convert_u32 n = {
    let (_, conv, _) = ID.u32_nominals ()
    match M.u32_from_int(n) {
        M.U32Converted(value) => PrimOk(V.VConstructor(ID.ConstructorId(conv, 0), Some(V.VMachineU32(value))))
        M.U32OutOfRange => PrimOk(V.VConstructor(ID.ConstructorId(conv, 1), None))
    }
}

unpack_u32_pair : V.RuntimeValue -> Option<(M.U32, M.U32)>
unpack_u32_pair arg = match arg {
    V.VTuple(Cons(a, Cons(b, Nil))) => unpack_u32_values((a, b))
    _ => None
}

unpack_u32_values : (V.RuntimeValue, V.RuntimeValue) -> Option<(M.U32, M.U32)>
unpack_u32_values (V.VMachineU32(a), V.VMachineU32(b)) = Some((a, b))
unpack_u32_values _ = None

apply_u32_arithmetic : (Int, V.RuntimeValue, ByteSpan) -> PrimOutcome
apply_u32_arithmetic (kind, arg, sp) = match unpack_u32_pair(arg) {
    None => PrimErr(V.RuntimeFailure("runtime.type-error", sp, "@builtin.machine U32 arithmetic expects (U32, U32)"))
    Some(pair) => wrap_u32_arithmetic(u32_arithmetic_result((kind, pair)))
}

u32_arithmetic_result : (Int, (M.U32, M.U32)) -> M.U32Arithmetic
u32_arithmetic_result (kind, pair) = match compare_int((kind, 3)) {
    Lt => u32_arithmetic_low((kind, pair))
    _ => match I.equal((kind, 3)) {
        true => M.u32_div(pair)
        false => M.u32_rem(pair)
    }
}

u32_arithmetic_low : (Int, (M.U32, M.U32)) -> M.U32Arithmetic
u32_arithmetic_low (kind, pair) = match I.equal((kind, 0)) {
    true => M.u32_add(pair)
    false => match I.equal((kind, 1)) {
        true => M.u32_sub(pair)
        false => M.u32_mul(pair)
    }
}

apply_u32_comparison : (Int, V.RuntimeValue, ByteSpan) -> PrimOutcome
apply_u32_comparison (kind, arg, sp) = match unpack_u32_pair(arg) {
    None => PrimErr(V.RuntimeFailure("runtime.type-error", sp, "@builtin.machine U32 comparison expects (U32, U32)"))
    Some(pair) => PrimOk(V.VMachineI32(M.i32_to_int(u32_comparison_result((kind, pair)))))
}

u32_comparison_result : (Int, (M.U32, M.U32)) -> M.I32
u32_comparison_result (kind, pair) = match compare_int((kind, 3)) {
    Lt => u32_comparison_low((kind, pair))
    _ => u32_comparison_high((kind, pair))
}

u32_comparison_low : (Int, (M.U32, M.U32)) -> M.I32
u32_comparison_low (kind, pair) = match I.equal((kind, 0)) {
    true => M.u32_eq(pair)
    false => match I.equal((kind, 1)) {
        true => M.u32_ne(pair)
        false => M.u32_lt(pair)
    }
}

u32_comparison_high : (Int, (M.U32, M.U32)) -> M.I32
u32_comparison_high (kind, pair) = match I.equal((kind, 3)) {
    true => M.u32_le(pair)
    false => match I.equal((kind, 4)) {
        true => M.u32_gt(pair)
        false => M.u32_ge(pair)
    }
}

wrap_u32_arithmetic : M.U32Arithmetic -> PrimOutcome
wrap_u32_arithmetic result = {
    let (_, _, arith) = ID.u32_nominals ()
    match result {
        M.U32Value(value) => PrimOk(V.VConstructor(ID.ConstructorId(arith, 0), Some(V.VMachineU32(value))))
        M.U32ZeroDivisor => PrimOk(V.VConstructor(ID.ConstructorId(arith, 1), None))
        M.U32Unrepresentable => PrimOk(V.VConstructor(ID.ConstructorId(arith, 2), None))
    }
}

/// Applies a canonical `@builtin.{integer,bytes,string,machine}` operation to its evaluated argument.
pub apply_builtin : (V.BuiltinOp, V.RuntimeValue, ByteSpan) -> PrimOutcome
apply_builtin (op, arg, sp) = match op {
    V.BIntSplitBase256 => apply_int_builtin((op, arg, sp))
    V.BIntAdd => apply_int_builtin((op, arg, sp))
    V.BIntMul => apply_int_builtin((op, arg, sp))
    V.BIntEqual => apply_int_builtin((op, arg, sp))
    V.BBytesEmpty => apply_bytes_builtin((op, arg, sp))
    V.BBytesLength => apply_bytes_builtin((op, arg, sp))
    V.BBytesEqual => apply_bytes_builtin((op, arg, sp))
    V.BBytesAppendByte => apply_bytes_builtin((op, arg, sp))
    V.BBytesAt => apply_bytes_builtin((op, arg, sp))
    V.BStringToUtf8 => apply_string_builtin((op, arg, sp))
    V.BStringFromUtf8 => apply_string_builtin((op, arg, sp))
    V.BStringByteLength => apply_string_builtin((op, arg, sp))
    V.BStringEqual => apply_string_builtin((op, arg, sp))
    V.BSyntax(_) => PrimErr(V.RuntimeFailure("runtime.unhandled-syntax-operation", sp, "Syntax services require a transformer invocation"))
    V.BQuote(_, _, _) => PrimErr(V.RuntimeFailure("runtime.foreign-binding", sp, "Quotation requires a syntax transformer invocation"))
    V.BForeignNull => apply_foreign_builtin((op, arg, sp))
    V.BForeignIsNull => apply_foreign_builtin((op, arg, sp))
    V.BForeignEqual => apply_foreign_builtin((op, arg, sp))
    V.BMachineOperation(tag, result, kind) => apply_additional_machine((tag, result, kind, arg, sp))
    V.BMachineScalarFromInt(tag, conv_ord) => apply_scalar_from_int((tag, conv_ord, arg, sp))
    V.BMachineScalarToInt(tag) => apply_scalar_to_int((tag, arg, sp))
    _ => apply_machine_builtin((op, arg, sp))
}

apply_foreign_builtin : (V.BuiltinOp, V.RuntimeValue, ByteSpan) -> PrimOutcome
apply_foreign_builtin (op, arg, sp) = match op {
    V.BForeignNull => match arg {
        V.VUnit => PrimOk(V.VAddress(0))
        _ => PrimErr(V.RuntimeFailure("runtime.type-mismatch", sp, "foreign.null expects Unit"))
    }
    V.BForeignIsNull => match arg {
        V.VAddress(n) => PrimOk(V.VBool(I.equal((n, 0))))
        _ => PrimErr(V.RuntimeFailure("runtime.type-mismatch", sp, "foreign.is_null expects Address"))
    }
    V.BForeignEqual => match arg {
        V.VTuple(Cons(V.VAddress(a), Cons(V.VAddress(b), Nil))) => PrimOk(V.VBool(I.equal((a, b))))
        _ => PrimErr(V.RuntimeFailure("runtime.type-mismatch", sp, "foreign.equal expects (Address, Address)"))
    }
    _ => PrimErr(V.RuntimeFailure("runtime.type-mismatch", sp, "unexpected foreign builtin"))
}

scalar_bounds_low : Int -> (Int, Int)
scalar_bounds_low tag = match I.equal((tag, 1)) {
    true => (negate_int(128), 127)
    false => match I.equal((tag, 2)) {
        true => (0, 255)
        false => match I.equal((tag, 3)) {
            true => (negate_int(32768), 32767)
            false => (0, 65535)
        }
    }
}

scalar_bounds_wide : Int -> (Int, Int)
scalar_bounds_wide tag = match (I.equal((tag, 7)), I.equal((tag, 9)), I.equal((tag, 14))) {
    (false, false, false) => (0, 18446744073709551615)
    _ => (negate_int(9223372036854775808), 9223372036854775807)
}

scalar_bounds : Int -> (Int, Int)
scalar_bounds tag = match (I.equal((tag, 11)), I.equal((tag, 12))) {
    (true, _) => (0, 4294967295)
    (_, true) => (0, 18446744073709551615)
    _ => integer_scalar_bounds(tag)
}

integer_scalar_bounds : Int -> (Int, Int)
integer_scalar_bounds tag = match I.equal((tag, 13)) {
    true => scalar_bounds_low(1)
    false => match compare_int((tag, 5)) {
        Lt => scalar_bounds_low(tag)
        _ => scalar_bounds_wide(tag)
    }
}

in_scalar_bounds : (Int, Int, Int) -> Bool
in_scalar_bounds (n, lo, hi) = match compare_int((n, lo)) {
    Lt => false
    _ => match compare_int((n, hi)) {
        Gt => false
        _ => true
    }
}

apply_scalar_from_int : (Int, Int, V.RuntimeValue, ByteSpan) -> PrimOutcome
apply_scalar_from_int (tag, conv_ord, arg, sp) = match arg {
    V.VInt(n) => {
        let conv_nid = ID.NominalId(ID.ModuleId(104), conv_ord, false)
        let (lo, hi) = scalar_bounds(tag)
        match in_scalar_bounds((n, lo, hi)) {
            true => PrimOk(V.VConstructor(ID.ConstructorId(conv_nid, 0), Some(V.VMachineScalar(tag, n))))
            false => PrimOk(V.VConstructor(ID.ConstructorId(conv_nid, 1), None))
        }
    }
    _ => PrimErr(V.RuntimeFailure("runtime.type-mismatch", sp, "scalar_from_int expects Int"))
}

apply_scalar_to_int : (Int, V.RuntimeValue, ByteSpan) -> PrimOutcome
apply_scalar_to_int (tag, arg, sp) = match arg {
    V.VMachineScalar(actual, n) => match I.equal((actual, tag)) {
        true => PrimOk(V.VInt(n))
        false => PrimErr(V.RuntimeFailure("runtime.type-mismatch", sp, "scalar_to_int tag mismatch"))
    }
    _ => PrimErr(V.RuntimeFailure("runtime.type-mismatch", sp, "scalar_to_int expects machine scalar"))
}

additional_machine_entries : List<ID.MachineOperation> -> List<(ID.BinderId, V.RuntimeValue)>
additional_machine_entries operations = match operations {
    Nil => Nil
    Cons(ID.MachineOperation(ord, _, scalar, result, kind), rest) => Cons((ID.BinderId(ID.ModuleId(104), ord), V.VBuiltin(V.BMachineOperation(scalar, result, kind))), additional_machine_entries(rest))
}

apply_additional_machine : (Int, Int, ID.MachineOperationKind, V.RuntimeValue, ByteSpan) -> PrimOutcome
apply_additional_machine (tag, result, kind, arg, sp) = match kind {
    ID.MachineFromBits => apply_scalar_from_int((tag, result, arg, sp))
    ID.MachineToBits => apply_scalar_to_int((tag, arg, sp))
    _ => match MO.apply((tag, result, kind, arg, sp)) {
        MO.MachineOk(v) => PrimOk(v)
        MO.MachineError(error) => PrimErr(error)
        MO.MachineOverflow(span) => PrimI32Overflow(span)
        MO.MachineZeroDivisor(span) => PrimI32ZeroDivisor(span)
    }
}
