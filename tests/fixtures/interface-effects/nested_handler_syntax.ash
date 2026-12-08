import @std.effects.handler (syntax with)
import @std.effects.exception (IException, Exception, Outcome, impl IException, run_exception_to, syntax try)

effect InputFailure handler<H, A> uses IException<H, Bool, A>

outer_with : Unit -> Outcome<Outcome<Int, Int>, Bool>
outer_with () = with matching (IException.raise : Bool) using continuation run_exception_to {
    try {
        perform Exception<Int>.raise (40)
    } catch problem : Int {
        perform InputFailure.raise (problem == 40)
    }
}

outer_try : Unit -> Outcome<Int, Outcome<Int, Bool>>
outer_try () = try {
    perform Exception<Int>.raise (40)
} catch problem : Int {
    with matching (IException.raise : Bool) using continuation run_exception_to {
        perform InputFailure.raise (problem == 40)
    }
}

main : Unit -> (Outcome<Outcome<Int, Int>, Bool>, Outcome<Int, Outcome<Int, Bool>>)
main () = (outer_with (), outer_try ())
