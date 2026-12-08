import @std.effects.exception (Exception, Outcome, impl IException, syntax try, syntax catch)

nonzero : Int -> Int ! {Exception<Int>} using (Exception<Int> : Int -> Outcome<Int, Int>) answering Outcome<Int, Int>
nonzero divisor = match divisor == 0 {
    true => perform Exception<Int>.raise (40)
    false => divisor
}

recover : Int -> Int
recover problem = problem + 2

main : Unit -> (Outcome<Int, Int>, Outcome<Int, Int>, Outcome<Int, Int>)
main () = (
    try Exception<Int> {
    nonzero 0 + 2
    } catch problem {
    recover problem
    },
    nonzero 40 + 2 catch,
    nonzero 0 + 2 catch recover
)
