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

pub syntax try $( $effect:type )? $body:block catch $problem:ident $( : $payload:type )? $recover:block => {
    let raw = handle $( ($effect) )* matching (IException.raise $( : $payload )*) using continuation (run_exception_to) {
        $body
    }
    match raw {
        Ok(value) => Ok value
        Err($problem) => Err $recover
    }
}

pub syntax suffix (catch) $body:expr $( $mapper:expr )? => {
    let raw = handle matching (IException.raise) using continuation (run_exception_to) {
        $body
    }
    match raw {
        Ok(value) => Ok value
        Err(problem) => Err ($( $mapper )* problem)
    }
}
