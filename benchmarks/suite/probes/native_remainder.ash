import @builtin.machine as M

foreign library Arithmetic {
    profile "x86_64-unknown-linux-gnu"
    symbol Remainder : (M.U32, M.U32) -> M.U32 {
        name "suite_probe_remainder"
        callable remainder
    }
}

main : Unit -> Int ! {Remainder}
main () = match (M.u32_from_int 4294967295, M.u32_from_int 7) {
    (M.U32Converted(left), M.U32Converted(right)) => M.u32_to_int (remainder (left, right))
    _ => 0
}
