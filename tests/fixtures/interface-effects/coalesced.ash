import fixed_choice (choose)
import @std.effects.exception (Exception, impl IException)

identity : Int -> Int
identity value = value

run : ((Int -> Int, Int -> Int) -> Int) -> Int
run body = body (identity, identity)

main : Unit -> (Int, Int)
main () = (
    handle (Exception<Int>) using (run) {
    choose (true, 42, 0)
    },
    handle (Exception<Int>) using (run) {
    choose (false, 0, 42)
    }
)
