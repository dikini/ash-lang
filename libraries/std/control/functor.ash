import @std.core.option (Option, None, Some)
import @std.core.result (Result, Err, Ok)

pub interface Functor<F : Type -> Type> {
    map<A, B> : (A -> B, F<A>) -> F<B>
}

pub impl Functor<Option> {
    map (_, None) = None
    map (f, Some(value)) = Some(f(value))
}

pub impl<E> Functor<Result<E>> {
    map (_, Err(error)) = Err(error)
    map (f, Ok(value)) = Ok(f(value))
}
