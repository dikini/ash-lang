import @builtin.machine as M

foreign library Input {
    profile "x86_64-unknown-linux-gnu"
    symbol ArgByte : Unit -> M.U32 {
        name "suite_probe_first_argument_byte"
        callable first_argument_byte
    }
}

main : Unit -> Int ! {ArgByte}
main () = M.u32_to_int (first_argument_byte ())
