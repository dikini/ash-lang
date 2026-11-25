no prelude
import @builtin.machine as M
import @builtin.machine (i32_checked_add as add, i32_checked_mul as mul)

word : Int -> M.I32
word value = match M.i32_from_int value {
    M.I32Converted(number) => number
    M.I32OutOfRange => word value
}

code : M.I32Arithmetic -> Int
code M.I32Value(value) = M.i32_to_int value
code M.I32ZeroDivisor = 1
code M.I32Unrepresentable = 2

main : Unit -> (Int, Int, Int, Int, Int, Int)
main () = {
    let zero = word 0
    let one = word 1
    let two = word 2
    let max = word 2147483647
    let pair = (two, two)
    let success = M.i32_handle (fn(_) {
        add(mul(two, two), one)
    })
    let overflow_first = M.i32_handle (fn(_) {
        add(add(max, one), M.i32_checked_div(one, zero))
    })
    let division_first = M.i32_handle (fn(_) {
        mul(M.i32_checked_div(one, zero), add(max, one))
    })
    let overflow_mul = M.i32_handle (fn(_) {
        mul(max, two)
    })
    let existing_pair = M.i32_handle (fn(_) {
        add pair
    })
    let nested = M.i32_handle (fn(_) {
        let inner = M.i32_handle (fn(_) {
            mul(max, two)
        })
        add(two, word (code inner))
    })
    (code success, code overflow_first, code division_first, code overflow_mul, code existing_pair, code nested)
}
