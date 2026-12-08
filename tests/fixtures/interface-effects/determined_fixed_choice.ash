import fixed_choice (choose)
import @std.effects.exception (Exception, impl IException)

interface Convert<From, To> where From -> To {
    convert : From -> To
}

impl Convert<Int, Bool> {
    convert _ = true
}

integer : Int -> Int
integer value = value

boolean : Bool -> Int
boolean value = match value {
    true => 41
    false => 0
}

run : ((Bool -> Int, Int -> Int, Int -> Int) -> Int) -> Int
run body = body (boolean, integer, integer)

run_reversed : ((Int -> Int, Bool -> Int, Int -> Int) -> Int) -> Int
run_reversed body = body (integer, boolean, integer)

main : Unit -> (Int, Int)
main () = {
    let first = handle (Exception<Bool>, Exception<Int>) using (run) {
        choose (true, convert (1), 42)
    }
    let reversed = fn (_) {
        handle (Exception<Int>, Exception<Bool>) using (run_reversed) {
            choose (true, convert (1), 42)
        }
    }
    (first, reversed ())
}
