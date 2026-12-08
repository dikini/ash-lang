import @std.effects.exception (IException, Exception, Outcome, impl IException, syntax try)

effect ConversionFailure handler<H, A> uses IException<H, Int, A>

calculate : Int -> Outcome<Int, Int>
calculate divisor = try (ConversionFailure, Exception<Int>) {
    match divisor == 0 {
        true => perform ConversionFailure.raise (40)
        false => perform Exception<Int>.raise (divisor)
    }
} catch problem : Int {
    problem + 2
}

main : Unit -> (Outcome<Int, Int>, Outcome<Int, Int>)
main () = (calculate 0, calculate 41)
