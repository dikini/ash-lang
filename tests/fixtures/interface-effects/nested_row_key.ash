import row_keys (Pass, outer, impl IPass)

pure : Unit -> Unit
pure () = ()

finish : Int -> Int
finish value = value

run : (((Unit -> Unit), Int -> Int) -> Int) -> Int
run body = body (pure, finish)

main : Unit -> Int
main () = handle (Pass<Unit -> Unit>) using (run) {
    outer pure
}
