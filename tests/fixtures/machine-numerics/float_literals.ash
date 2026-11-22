import @builtin.machine as M
import @cabi.float_status as F

type Calculation<A> = Calculated(A, Bool)
    | Unavailable

report<A> : F.Outcome<A> -> Calculation<A>
report (F.Value(value, flags)) = Calculated(value, F.raised(flags, F.Inexact))
report F.StatusUnavailable = Unavailable

main : Unit -> (Calculation<M.F32>, Calculation<M.F64>) ! {F.Compute32, F.Compute64, F.ReadStatus}
main () = (report (F.binary32(F.Div, 1.0, 10.0)), report (F.binary64(F.Div, 1.0, 10.0)))
