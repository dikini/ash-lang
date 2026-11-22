import @builtin.machine as M
import @lib.machine_checked as Checked
import @lib.machine_checked (add, div, syntax checked)
import @lib.machine_integer as Integer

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

sum_and_divide : (M.I32, M.I32, M.I32, M.I32, M.I32) -> M.I32 ! {Checked.ArithmeticFailure}
sum_and_divide (a, b, c, d, e) = add(add(a, b), div(add(c, d), e))

classify : Integer.ArithmeticError -> Int
classify Integer.ZeroDivisor = 10
classify Integer.Unrepresentable = 20

main : Unit -> (Checked.CheckedResult<M.I32, Int>, Checked.CheckedResult<M.I32, Int>, Checked.CheckedResult<M.I32, Int>, Checked.CheckedResult<M.I32, Int>, Checked.CheckedResult<M.I32, Int>)
main () = {
    let zero = word 0
    let one = word 1
    let max = word 2147483647
    let min = subtract(subtract(zero, max), one)
    let neg_one = subtract(zero, one)
    let on_error : Integer.ArithmeticError -> Int = fn(problem) {
        classify problem
    }
    let inner_outcome = fn(_) {
        match (div(one, zero) !!! on_error) {
            Checked.Ok(value) => value
            Checked.Err(code) => word code
        }
    }
    (
        sum_and_divide(word 8, word 7, word 8, word 7, word 3) !!! on_error,
        sum_and_divide(max, one, zero, zero, zero) !!! on_error,
        sum_and_divide(zero, zero, min, zero, neg_one) !!! on_error,
        sum_and_divide(zero, zero, one, zero, zero) !!! on_error,
        add(one, inner_outcome ()) !!! on_error
    )
}
