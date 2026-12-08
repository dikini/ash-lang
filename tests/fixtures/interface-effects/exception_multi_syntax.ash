import @std.effects.exception (IException, Exception, Outcome, impl IException, syntax try)

type InputError = Missing
type LimitError = TooLarge
type Input = NoInput
    | Zero
    | OverLimit
    | Divisor(Int)
type CalculationError = InputProblem(InputError)
    | ArithmeticProblem(Int)
    | LimitProblem(LimitError)

effect InputFailure handler<H, A> uses IException<H, InputError, A>
effect LimitFailure handler<H, A> uses IException<H, LimitError, A>

calculate : Input -> Outcome<Int, CalculationError>
calculate input = {
    let raw = 2
    try (LimitFailure, Exception<Int>, InputFailure) {
        match input {
            NoInput => perform InputFailure.raise (Missing)
            Zero => perform Exception<Int>.raise (0)
            OverLimit => perform LimitFailure.raise (TooLarge)
            Divisor(value) => value + raw
        }
    } catch problem : InputError {
        InputProblem problem
    } catch problem : Int {
        ArithmeticProblem problem
    } catch problem : LimitError {
        LimitProblem problem
    }
}

main : Unit -> (Outcome<Int, CalculationError>, Outcome<Int, CalculationError>, Outcome<Int, CalculationError>, Outcome<Int, CalculationError>)
main () = (calculate NoInput, calculate Zero, calculate OverLimit, calculate (Divisor 40))
