import @std.effects.exception (IException, Exception, Outcome, impl IException, run_exception_to)

effect InputFailure handler<H, A> uses IException<H, Int, A>

main : Unit -> Outcome<Int, Int>
main () = handle (InputFailure, Exception<Int>) matching (IException.raise : Int)
using continuation (run_exception_to) {
    match false {
        true => perform InputFailure.raise (0)
        false => perform Exception<Int>.raise (42)
    }
}
