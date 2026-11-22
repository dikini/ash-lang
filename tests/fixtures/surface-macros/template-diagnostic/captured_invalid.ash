import forms (syntax identity)
main : Unit -> Int
main () = identity (need_int true)

need_int : Int -> Int
need_int value = value
