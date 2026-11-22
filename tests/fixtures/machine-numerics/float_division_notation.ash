import @builtin.machine as M
import @cabi.float_status as F
import @cabi.float_status (syntax division, impl Div)

type Calculation<A> = Calculated(A, Bool, Bool)
    | Unavailable

report<A> : F.Outcome<A> -> Calculation<A>
report (F.Value(value, flags)) = Calculated(value, F.raised(flags, F.Inexact), F.raised(flags, F.DivideByZero))
report F.StatusUnavailable = Unavailable

divide<A> : (A, A) -> F.Outcome<A> ! {F.Compute32, F.Compute64, F.ReadStatus} where F.Div<A>
divide (left, right) = left / right

main : Unit -> (Calculation<M.F32>, Calculation<M.F64>, Calculation<M.F32>, Calculation<M.F64>) ! {F.Compute32, F.Compute64, F.ReadStatus}
main () = {
    let single : F.Outcome<M.F32> = 1.0 / 10.0
    let double : F.Outcome<M.F64> = 1.0 / 10.0
    let other : (F.Outcome<M.F32>, F.Outcome<M.F64>) = (1.0 / 0.0, divide(1.0, 2.0))
    let (zero, exact) = other
    (report single, report double, report zero, report exact)
}
