import @builtin.machine as M

main : Unit -> Int
main () = match (M.u32_from_int 4294967295, M.u32_from_int 7) {
    (M.U32Converted(left), M.U32Converted(right)) => match M.u32_rem (left, right) {
        M.U32Value(result) => M.u32_to_int result
        _ => 0
    }
    _ => 0
}
