import @std.effects.exception (IException, Exception, Outcome, impl IException, run_exception_to)

effect InputFailure handler<H, A> uses IException<H, Int, A>

main : Unit -> Outcome<Outcome<Int, Bool>, Int>
main () = handle (InputFailure) using continuation (run_exception_to) {
    handle matching (IException.raise : Bool) using continuation (run_exception_to) {
        match true {
            true => perform InputFailure.raise (42)
            false => perform Exception<Bool>.raise (false)
        }
    }
}
