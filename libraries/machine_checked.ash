no prelude
import @builtin.machine as M
import machine_integer as Integer

pub import @builtin.machine (
    I32Failure as ArithmeticFailure,
    i32_checked_add as add,
    i32_checked_sub as sub,
    i32_checked_mul as mul,
    i32_checked_div as div,
    i32_checked_rem as rem
)

pub type CheckedResult<A, E> = Ok(A)
    | Err(E)

pub syntax infix (checked) $body:expr !!! $on_error:expr => {
    match M.i32_handle (fn(_) {
        $body
    }) {
        M.I32Value(value) => Ok(value)
        M.I32ZeroDivisor => Err($on_error(Integer.ZeroDivisor))
        M.I32Unrepresentable => Err($on_error(Integer.Unrepresentable))
    }
}
