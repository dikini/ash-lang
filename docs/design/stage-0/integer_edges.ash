main : Unit -> Int
main () = {
    let promoted = 4611686018427387903 + 1
    match promoted == 4611686018427387904 {
        true => (promoted * 3) + 2
        false => 0
    }
}
