import @builtin.foreign as F
import @builtin.machine as M

foreign library Buffer {
    profile "x86_64-unknown-linux-gnu"
    symbol Allocate : M.U64 -> F.Address { name "suite_probe_allocate" callable allocate }
    symbol Store : (F.Address, M.U64, M.U32) -> Unit { name "suite_probe_store" callable store }
    symbol Load : (F.Address, M.U64) -> M.U32 { name "suite_probe_load" callable load }
    symbol Release : F.Address -> Unit { name "suite_probe_release" callable release }
}

main : Unit -> Int ! {Allocate, Store, Load, Release}
main () = match (M.u64_from_int 40960000, M.u64_from_int 40959999, M.u32_from_int 173) {
    (M.U64Converted(length), M.U64Converted(index), M.U32Converted(value)) => {
        let buffer = allocate length
        match F.is_null buffer {
            true => 0
            false => {
                let before = M.u32_to_int (load (buffer, index))
                let _ = store (buffer, index, value)
                let after = M.u32_to_int (load (buffer, index))
                let _ = release buffer
                before + after
            }
        }
    }
    _ => 0
}
