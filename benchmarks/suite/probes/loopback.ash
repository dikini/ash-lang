import @builtin.machine as M

foreign library Socket {
    profile "x86_64-unknown-linux-gnu"
    symbol Listen : Unit -> M.U32 { name "suite_probe_listen_loopback" callable listen }
    symbol Port : M.U32 -> M.U32 { name "suite_probe_listener_port" callable port }
    symbol Close : M.U32 -> M.I32 { name "suite_probe_close" callable close }
}

main : Unit -> (Bool, Bool) ! {Listen, Port, Close}
main () = {
    let fd = listen ()
    match M.u32_to_int fd == 0 {
        true => (false, false)
        false => {
            let assigned = M.u32_to_int (port fd)
            let closed = M.i32_to_int (close fd)
            match assigned == 0 {
                true => (false, closed == 0)
                false => (true, closed == 0)
            }
        }
    }
}
