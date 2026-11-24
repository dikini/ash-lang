pub interface IException<H, E, A> {
    raise : (H, E) -> A
}

pub effect Exception<E> handler<H, A> uses IException<H, E, A>

pub impl IException<E -> A, E, A> {
    raise (on_error, problem) = on_error problem
}

pub type Outcome<T, E> = Ok(T)
    | Err(E)

pub run_exception_to<T, E, A> : (Outcome<T, E> -> A) -> (
    (E -> A, T -> A) -> A
) -> A
run_exception_to finish body = {
    let on_error : E -> A = fn(problem) {
        finish (Err problem)
    }
    let on_success : T -> A = fn(value) {
        finish (Ok value)
    }
    body (on_error, on_success)
}
