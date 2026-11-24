import grouped (syntax bracketed)

main : Unit -> Int
main () = bracketed (Int) of { 40 } then 2
