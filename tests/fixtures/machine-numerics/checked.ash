import @builtin.machine as M
import @lib.machine_integer as A
import @lib.machine_integer (add_then, div_then, impl CheckedAdd, impl CheckedDiv)

word : Int -> M.I32
word x = match M.i32_from_int x {
    M.I32Converted(value) => value
    M.I32OutOfRange => word x
}

subtract : (M.I32, M.I32) -> M.I32
subtract (a, b) = match M.i32_sub(a, b) {
    M.I32Value(value) => value
    _ => subtract(a, b)
}

compute : (M.I32, M.I32, M.I32, M.I32, M.I32) -> A.ArithmeticResult<M.I32>
compute (a, b, c, d, e) = A.checked_arithmetic(fn((finish, fail)) {
    let after_left : M.I32 -> A.ArithmeticResult<M.I32> = fn(left) {
        let after_inner : M.I32 -> A.ArithmeticResult<M.I32> = fn(inner) {
            let after_div : M.I32 -> A.ArithmeticResult<M.I32> = fn(right) {
                add_then(left, right, finish, fail)
            }
            div_then(inner, e, after_div, fail)
        }
        add_then(c, d, after_inner, fail)
    }
    add_then(a, b, after_left, fail)
})

main : Unit -> (A.ArithmeticResult<M.I32>, A.ArithmeticResult<M.I32>, A.ArithmeticResult<M.I32>, A.ArithmeticResult<M.I32>, A.ArithmeticResult<M.I32>, M.I32Arithmetic)
main () = {
    let zero = word 0
    let one = word 1
    let max = word 2147483647
    let min = subtract(subtract(zero, max), one)
    let minus_one = subtract(zero, one)
    (
        compute(word 8, word 7, word 8, word 7, word 3),
        compute(max, one, zero, zero, zero),
        compute(zero, zero, min, zero, minus_one),
        compute(zero, zero, one, zero, zero),
        compute(max, zero, one, zero, one),
        M.i32_rem(min, minus_one)
    )
}
