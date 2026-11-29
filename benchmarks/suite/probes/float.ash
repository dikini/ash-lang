import @builtin.machine as M

foreign library Arithmetic {
    profile "x86_64-unknown-linux-gnu"
    symbol Compute : (M.U32, M.F64, M.F64) -> M.F64 {
        name "ash_float_status_compute64"
        callable compute
    }
}

main : Unit -> M.F64 ! {Compute}
main () = match M.u32_from_int 3 {
    M.U32Converted(divide) => compute (divide, 1.0, 10.0)
    _ => 0.0
}
