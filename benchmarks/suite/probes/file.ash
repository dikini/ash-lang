import @builtin.machine as M

foreign library Input {
    profile "x86_64-unknown-linux-gnu"
    symbol FileByte : Unit -> M.U32 {
        name "suite_probe_read_file_byte"
        callable read_file_byte
    }
}

main : Unit -> Int ! {FileByte}
main () = M.u32_to_int (read_file_byte ())
