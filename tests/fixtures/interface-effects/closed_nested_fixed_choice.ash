import fixed_choice (choose)
import @std.effects.exception (IException, impl IException)

effect Other handler<H, A> uses IException<H, Unit, A>

integer : Int -> Int
integer value = value

boolean : Bool -> Int
boolean _ = 40

run_inner : (Int -> Int) -> ((Bool -> Int, Int -> Int, Int -> Int) -> Int) -> Int
run_inner finish body = body (boolean, integer, finish)

unit : Unit -> Int
unit () = 50

run_outer : ((Unit -> Int, Int -> Int) -> Int) -> Int
run_outer body = body (unit, integer)

closed : Unit -> Int
closed () = handle (Other) using (run_outer) {
    let inside : Unit -> Int = fn (_) {
        handle matching (IException.raise : Bool, IException.raise : Int)
            using continuation (run_inner) {
            choose (false, true, 42)
        }
    }
    match inside () == 42 {
        true => perform Other.raise (())
        false => 0
    }
}

forwarded : Bool -> Int
forwarded branch = handle (Other) using (run_outer) {
    handle matching (IException.raise : Bool, IException.raise : Int)
        using continuation (run_inner) {
        match branch {
            true => perform Other.raise (())
            false => choose (false, true, 42)
        }
    }
}

main : Unit -> (Int, Int, Int)
main () = (closed (), forwarded true, forwarded false)
