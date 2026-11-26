no prelude
import @builtin.machine as M

chain : (M.I32, M.I32, M.I32) -> M.I32Arithmetic
chain (a, b, c) = M.i32_handle (fn(_) {
    M.i32_checked_mul (M.i32_checked_add (a, b), c)
})

word : Int -> M.I32
word value = match M.i32_from_int value {
    M.I32Converted(number) => number
    M.I32OutOfRange => word value
}

negative : M.I32 -> M.I32
negative magnitude_minus_one = match M.i32_sub (word 0, magnitude_minus_one) {
    M.I32Value(value) => match M.i32_sub (value, word 1) {
        M.I32Value(result) => result
        _ => word 0
    }
    _ => word 0
}

byte : Int -> M.U8
byte value = match M.u8_from_int value {
    M.U8Converted(number) => number
    M.U8OutOfRange => byte value
}

widen_byte : M.U8 -> M.I32
widen_byte value = match M.i32_from_int (M.u8_to_int value) {
    M.I32Converted(number) => number
    M.I32OutOfRange => word 0
}

chain_bytes : (M.U8, M.U8, M.U8) -> M.I32Arithmetic
chain_bytes (a, b, c) = M.i32_handle (fn(_) {
    M.i32_checked_mul (M.i32_checked_add (widen_byte a, widen_byte b), widen_byte c)
})
