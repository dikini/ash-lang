import @builtin.machine as M
import @builtin.string as S

foreign library Output {
    profile "x86_64-unknown-linux-gnu"
    symbol Write : (Bytes, M.U64) -> Unit {
        name "suite_probe_write"
        callable write
    }
}

main : Unit -> Unit ! {Write}
main () = match M.u64_from_int 2 {
    M.U64Converted(length) => write (S.to_utf8 "ab", length)
    _ => ()
}
