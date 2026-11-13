import state (K, Host, enter, start, settle, impl Step)
main : Unit -> Int
main () = {
    let initial = start(())
    let (first, left) = enter(Host, initial, true)
    let (second, right) = enter(Host, first, false)
    let done = settle(second)
    left + right
}
