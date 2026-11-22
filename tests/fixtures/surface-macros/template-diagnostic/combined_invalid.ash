import combined_forms (syntax combined_bad)
main : Unit -> Int
main () = need_int (combined_bad 0)

need_int : Int -> Int
need_int value = value
