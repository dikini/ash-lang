import fixed_choice (choose)
import @std.effects.exception (IException, impl IException)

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
    true => 40
    false => 0
}

run_inner : (Int -> Int) -> ((Int -> Int, Int -> Int) -> Int) -> Int
run_inner finish body = body (integer, finish)

run_outer : ((Bool -> Int, Int -> Int) -> Int) -> Int
run_outer body = body (boolean, integer)

bare : Unit -> Int
bare () = handle matching (IException.raise) using (run_outer) {
    choose (true, convert (1), true)
}

nested : Bool -> Int
nested branch = handle matching (IException.raise) using (run_outer) {
    handle matching (IException.raise : Int) using continuation (run_inner) {
        choose (branch, convert (1), 42)
    }
}

main : Unit -> (Int, Int, Int)
main () = (bare (), nested true, nested false)
