import @builtin.machine as M
import @cabi.float_status as F
import @cabi.scalar as C

foreign library Environment {
    profile "x86_64-unknown-linux-gnu"
    symbol Seed : Unit -> Unit { name "seed_environment" callable seed }
    symbol Check : Unit -> C.SignedInt { name "check_environment" callable check }
}

double : Int -> M.F64
double bits = match M.f64_from_bits bits {
    M.F64Converted(value) => value
    _ => double 0
}

float : Int -> M.F32
float bits = match M.f32_from_bits bits {
    M.F32Converted(value) => value
    _ => float 0
}

summary : F.Outcome<M.F64> -> (Int, Bool, Bool, Bool, Bool, Bool)
summary result = match result {
    F.Value(value, flags) => (M.f64_to_bits value, F.raised(flags, F.Invalid), F.raised(flags, F.DivideByZero), F.raised(flags, F.Overflow), F.raised(flags, F.Underflow), F.raised(flags, F.Inexact))
    F.StatusUnavailable => (0, false, false, false, false, false)
}

invalid : F.Outcome<M.F64> -> Bool
invalid result = match result {
    F.Value(_, flags) => F.raised(flags, F.Invalid)
    F.StatusUnavailable => false
}

signed_zero : F.Outcome<M.F32> -> (Int, Bool)
signed_zero result = match result {
    F.Value(value, flags) => (M.f32_to_bits value, F.raised(flags, F.Inexact))
    F.StatusUnavailable => (0, true)
}

main : Unit -> ((Int, Bool, Bool, Bool, Bool, Bool), Bool, (Int, Bool, Bool, Bool, Bool, Bool), (Int, Bool, Bool, Bool, Bool, Bool), (Int, Bool, Bool, Bool, Bool, Bool), (Int, Bool), Int) ! {Seed, Check, F.Compute32, F.Compute64, F.ReadStatus}
main () = {
    let _ = seed ()
    let zero = double 0
    let one = double 4607182418800017408
    let two = double 4611686018427387904
    let half = double 4602678819172646912
    let max = double 9218868437227405311
    let tiny = double 1
    let half_ulp = double 4368491638549381120
    (
        summary (F.binary64(F.Div, one, zero)),
        invalid (F.binary64(F.Div, zero, zero)),
        summary (F.binary64(F.Mul, max, two)),
        summary (F.binary64(F.Mul, tiny, half)),
        summary (F.binary64(F.Add, one, half_ulp)),
        signed_zero (F.sin32 (float 2147483648)),
        M.i32_to_int (check ())
    )
}
