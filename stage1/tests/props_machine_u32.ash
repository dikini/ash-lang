//! Seeded runtime properties for the Stage-1 U32 primitive paths.
import @builtin.integer as I
import @std.core.option (Option, None, Some)
import @std.core.ord (Ordering, Lt, compare_int, sub_int)
import @std.data.list (Cons, Nil)
import @stage1.source (ByteSpan)
import @stage1.resolve.ids as ID
import @stage1.eval.builtins as B
import @stage1.eval.value as V

apply : (V.BuiltinOp, V.RuntimeValue) -> B.PrimOutcome
apply (op, value) = B.apply_builtin((op, value, ByteSpan(0, 1)))

expect_ctor : (B.PrimOutcome, ID.ConstructorId) -> Bool
expect_ctor (outcome, id) = match outcome {
    B.PrimOk(V.VConstructor(actual, None)) => ID.constructor_id_equal((actual, id))
    _ => false
}

construct : Int -> Option<V.RuntimeValue>
construct n = match apply((V.BMachineU32FromInt, V.VInt(n))) {
    B.PrimOk(V.VConstructor(_, Some(value))) => Some(value)
    _ => None
}

widen : V.RuntimeValue -> Option<Int>
widen value = match apply((V.BMachineU32ToInt, value)) {
    B.PrimOk(V.VInt(n)) => Some(n)
    _ => None
}

arithmetic_word : B.PrimOutcome -> Option<Int>
arithmetic_word outcome = match outcome {
    B.PrimOk(V.VConstructor(_, Some(value))) => widen(value)
    _ => None
}

check_result : (Int, Int, Int, Int) -> Bool
check_result (a, b, q, r) = match compare_int((r, b)) {
    Lt => I.equal((a, I.add((I.mul((q, b)), r))))
    _ => false
}

check_division : (Int, Int, V.RuntimeValue, V.RuntimeValue) -> Bool
check_division (a, b, x, y) = {
    let args = V.VTuple(Cons(x, Cons(y, Nil)))
    let q = arithmetic_word(apply((V.BMachineU32Div, args)))
    let r = arithmetic_word(apply((V.BMachineU32Rem, args)))
    match (q, r) {
        (Some(quotient), Some(remainder)) => check_result((a, b, quotient, remainder))
        _ => false
    }
}

check_pair : (Int, Int, Option<V.RuntimeValue>, Option<V.RuntimeValue>) -> Bool
check_pair (a, b, m, n) = match (m, n) {
    (Some(x), Some(y)) => match widen(x) {
        Some(back) => match I.equal((a, back)) {
            true => check_division((a, b, x, y))
            false => false
        }
        None => false
    }
    _ => false
}

mod_251 : Int -> Int
mod_251 n = match compare_int((n, 251)) {
    Lt => n
    _ => mod_251(sub_int((n, 251)))
}

trials : (Int, Int) -> Bool
trials (remaining, seed) = match I.equal((remaining, 0)) {
    true => true
    false => {
        let next = mod_251(I.add((I.mul((seed, 37)), 13)))
        let a = I.add((I.mul((seed, 16777216)), next))
        let b = I.add((1, next))
        match check_pair((a, b, construct(a), construct(b))) {
            true => trials((sub_int((remaining, 1)), next))
            false => false
        }
    }
}

check_zero_divisor : (Option<V.RuntimeValue>, Option<V.RuntimeValue>) -> Bool
check_zero_divisor (m, n) = match (m, n) {
    (Some(x), Some(zero)) => {
        let (_, _, arith) = ID.u32_nominals ()
        let id = ID.ConstructorId(arith, 1)
        let args = V.VTuple(Cons(x, Cons(zero, Nil)))
        match expect_ctor((apply((V.BMachineU32Div, args)), id)) {
            true => expect_ctor((apply((V.BMachineU32Rem, args)), id))
            false => false
        }
    }
    _ => false
}

check_bounds : Unit -> Bool
check_bounds () = {
    let (_, conv, _) = ID.u32_nominals ()
    let id = ID.ConstructorId(conv, 1)
    match expect_ctor((apply((V.BMachineU32FromInt, V.VInt(sub_int((0, 1))))), id)) {
        true => expect_ctor((apply((V.BMachineU32FromInt, V.VInt(4294967296))), id))
        false => false
    }
}

main : Unit -> Bool
main () = {
    let max = 4294967295
    let pair_ok = check_pair((max, 2, construct(max), construct(2)))
    let zero_ok = check_zero_divisor((construct(max), construct(0)))
    match (pair_ok, zero_ok, check_bounds ()) {
        (true, true, true) => trials((48, 73))
        _ => false
    }
}
