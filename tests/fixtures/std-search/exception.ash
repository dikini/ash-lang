import @std.effects.exception (Outcome, Ok, Err, raise, run_exception_to, impl IException)

type Problem = Missing

read : (Bool, Problem -> Int, Int -> Int) -> Int
read (present, fail, next) = match present {
    true => next 5
    false => raise (fail, Missing)
}

finish : Outcome<Int, Problem> -> Int
finish result = match result {
    Ok(value) => value + 1
    Err(Missing) => 10
}

attempt : Bool -> Int
attempt present = run_exception_to finish (fn(fail, next) {
    read (present, fail, next)
})

main : Unit -> (Int, Int)
main () = (attempt true, attempt false)
