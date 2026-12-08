import fixed_choice (choose)
import @std.effects.exception (IException, impl IException)

integer : Int -> Int
integer value = value

boolean : Bool -> Int
boolean value = match value {
    true => 40
    false => 0
}

run_inner : (Int -> Int) -> ((Int -> Int, Int -> Int) -> Int) -> Int
run_inner finish body = body (integer, finish)

run_closed : ((Int -> Int, Int -> Int) -> Int) -> Int
run_closed body = body (integer, integer)

run_outer : ((Bool -> Int, Int -> Int) -> Int) -> Int
run_outer body = body (boolean, integer)

select : Bool -> Int
select branch = handle matching (IException.raise) using (run_outer) {
    handle matching (IException.raise : Int) using continuation (run_inner) {
        choose (branch, true, 42)
    }
}

main : Unit -> (Int, Int)
main () = (select true, select false)
