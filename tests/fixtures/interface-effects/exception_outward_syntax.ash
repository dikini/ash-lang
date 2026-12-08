import @std.effects.exception (IException, Exception, Outcome, impl IException, syntax try, syntax catch)

effect InputFailure handler<H, A> uses IException<H, Bool, A>

block_form : Unit -> Outcome<Outcome<Int, Int>, Bool>
block_form () = try {
    perform Exception<Int>.raise (40)
} catch problem : Int {
    perform InputFailure.raise (problem == 40)
} catch

recover : Int -> Int ! {InputFailure} using (InputFailure : Bool -> Outcome<Outcome<Int, Int>, Bool>) answering Outcome<Outcome<Int, Int>, Bool>
recover problem = perform InputFailure.raise (problem == 40)

short_form : Unit -> Outcome<Outcome<Int, Int>, Bool>
short_form () = perform Exception<Int>.raise (40) + 2 catch recover catch

main : Unit -> (Outcome<Outcome<Int, Int>, Bool>, Outcome<Outcome<Int, Int>, Bool>)
main () = (block_form (), short_form ())
