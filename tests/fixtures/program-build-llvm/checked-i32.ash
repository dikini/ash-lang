no prelude
import @builtin.integer as I
import @builtin.machine as M

check : (M.I32Arithmetic, Int) -> Bool
check (M.I32Value(value), expected) = I.equal(M.i32_to_int value, expected)
check (_, _) = false

overflowed : M.I32Arithmetic -> Bool
overflowed M.I32Unrepresentable = true
overflowed _ = false

main : Unit -> Bool
main () = match (M.i32_from_int 2147483647, M.i32_from_int 0, M.i32_from_int 1, M.i32_from_int 2) {
    (M.I32Converted(max), M.I32Converted(zero), M.I32Converted(one), M.I32Converted(two)) => {
        match M.i32_sub(zero, max) {
            M.I32Value(negative_max) => match M.i32_sub(negative_max, one) {
                M.I32Value(min) => exercise(max, min, zero, one, two)
                _ => false
            }
            _ => false
        }
    }
    _ => false
}

exercise : (M.I32, M.I32, M.I32, M.I32, M.I32) -> Bool
exercise (max, min, zero, one, two) = {
    let success = M.i32_handle (fn(_) {
        M.i32_checked_mul(M.i32_checked_add(two, one), two)
    })
    let high = M.i32_handle (fn(_) {
        M.i32_checked_mul(M.i32_checked_add(max, zero), one)
    })
    let low = M.i32_handle (fn(_) {
        M.i32_checked_mul(M.i32_checked_add(min, zero), one)
    })
    let add = M.i32_handle (fn(_) {
        M.i32_checked_mul(M.i32_checked_add(max, one), two)
    })
    let mul = M.i32_handle (fn(_) {
        M.i32_checked_mul(M.i32_checked_add(max, zero), two)
    })
    let nested = M.i32_handle (fn(_) {
        match M.i32_handle (fn(_) {
        M.i32_checked_add(max, one)
    }) {
            M.I32Unrepresentable => M.i32_checked_add(two, two)
            _ => zero
        }
    })
    match (check(success, 6), check(high, 2147483647), check(low, M.i32_to_int min), overflowed add, overflowed mul, check(nested, 4)) {
        (true, true, true, true, true, true) => true
        _ => false
    }
}
