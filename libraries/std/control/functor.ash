//! Covariant type constructors (`Functor`) with `Option` and `Result<E>` instances.

import @std.core.option (Option, None, Some)
import @std.core.result (Result, Err, Ok)

/// Type constructors supporting structure-preserving mapping over values.
pub interface Functor<F : Type -> Type> {
    map<A, B> : (A -> B, F<A>) -> F<B>
}

/// Maps over the payload of `Option` while preserving `None`.
pub impl Functor<Option> {
    map (_, None) = None
    map (f, Some(value)) = Some(f(value))
}

/// Maps over the `Ok` payload of `Result<E>` while preserving `Err`.
pub impl<E> Functor<Result<E>> {
    map (_, Err(error)) = Err(error)
    map (f, Ok(value)) = Ok(f(value))
}
