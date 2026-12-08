//! Applicative functors (`Applicative`: `pure`, `ap`) with `Option` and `Result<E>` instances.

import @std.core.option (Option, None, Some)
import @std.core.result (Result, Err, Ok)
import functor (Functor, impl Functor)

/// Functors supporting lifting pure values (`pure`) and applying lifted functions (`ap`).
pub interface Applicative<F : Type -> Type> implies Functor<F> {
    pure<A> : A -> F<A>
    lift2<A, B, C> : ((A, B) -> C, F<A>, F<B>) -> F<C>
}

/// Short-circuiting `Applicative` instance for `Option`.
pub impl Applicative<Option> {
    pure value = Some(value)
    lift2 (_, None, _) = None
    lift2 (_, Some(_), None) = None
    lift2 (f, Some(left), Some(right)) = Some(f((left, right)))
}

/// Error-propagating `Applicative` instance for `Result<E>` (leftmost `Err` wins).
pub impl<E> Applicative<Result<E>> {
    pure value = Ok(value)
    lift2 (_, Err(error), _) = Err(error)
    lift2 (_, Ok(_), Err(error)) = Err(error)
    lift2 (f, Ok(left), Ok(right)) = Ok(f((left, right)))
}
