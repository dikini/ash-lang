//! Canonical `@builtin.{integer,bytes,string}` and infix primitive evaluation (AD-0004, AD-0008).
import @builtin.bytes as B
import @builtin.integer as I
import @builtin.string as S
import @std.core.option (Option, None, Some)
import @std.core.ord (Ordering, Lt, EqOrd, Gt, compare_int, sub_int, negate_int)
import @std.data.list (List, Nil, Cons)
import @std.text.format (parse_int)
import @stage1.source (ByteSpan)
import @stage1.surface.ast as A
import @stage1.resolve.ids as ID
import @stage1.eval.value as V

/// Outcome of applying one builtin or infix primitive.
pub type PrimOutcome =
    PrimOk(V.RuntimeValue)
    | PrimErr(V.RuntimeFailure)

/// Returns the initial binder environment mapping `@builtin.{integer,bytes,string}` IDs to `VBuiltin`.
pub builtin_env_entries : Unit -> List<(ID.BinderId, V.RuntimeValue)>
builtin_env_entries () = {
    let im = ID.ModuleId(100)
    let bm = ID.ModuleId(101)
    let sm = ID.ModuleId(102)
    Cons(
        (ID.BinderId(im, 1), V.VBuiltin(V.BIntSplitBase256)),
        Cons(
        (ID.BinderId(im, 2), V.VBuiltin(V.BIntAdd)),
        Cons(
        (ID.BinderId(im, 3), V.VBuiltin(V.BIntMul)),
        Cons(
        (ID.BinderId(im, 4), V.VBuiltin(V.BIntEqual)),
        Cons(
        (ID.BinderId(bm, 1), V.VBuiltin(V.BBytesEmpty)),
        Cons(
        (ID.BinderId(bm, 2), V.VBuiltin(V.BBytesLength)),
        Cons(
        (ID.BinderId(bm, 3), V.VBuiltin(V.BBytesEqual)),
        Cons(
        (ID.BinderId(bm, 4), V.VBuiltin(V.BBytesAppendByte)),
        Cons(
        (ID.BinderId(bm, 5), V.VBuiltin(V.BBytesAt)),
        Cons(
        (ID.BinderId(sm, 1), V.VBuiltin(V.BStringToUtf8)),
        Cons(
        (ID.BinderId(sm, 2), V.VBuiltin(V.BStringFromUtf8)),
        Cons(
        (ID.BinderId(sm, 3), V.VBuiltin(V.BStringByteLength)),
        Cons(
        (ID.BinderId(sm, 4), V.VBuiltin(V.BStringEqual)),
        Nil
        )
        )
        )
        )
        )
        )
        )
        )
        )
        )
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
parse_int_literal lex = {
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

/// Applies a canonical `@builtin.{integer,bytes,string}` operation to its evaluated argument.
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
    _ => apply_string_builtin((op, arg, sp))
}
