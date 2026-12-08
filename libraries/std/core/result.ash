//! Error-first fallible results (`Result<E, A> = Err(E) | Ok(A)`) and combinators.

pub import eq (Eq)
import eq (eq)
pub import ord (Ord)
import ord (Ordering, Lt, EqOrd, Gt, compare)
import option (Option, None, Some)

/// Represents either failure (`Err(error)`) or success (`Ok(value)`).
/// Error-first parameter order enables left-to-right `Functor<Result<E>>` application.
pub type Result<E, A> =
    Err(E)
    | Ok(A)

/// Returns `true` if the result is `Ok(_)`.
pub is_ok<E, A> : Result<E, A> -> Bool
is_ok (Err(_)) = false
is_ok (Ok(_)) = true

/// Returns `true` if the result is `Err(_)`.
pub is_err<E, A> : Result<E, A> -> Bool
is_err (Err(_)) = true
is_err (Ok(_)) = false

/// Extracts the `Ok` value or returns `fallback` if `Err`.
pub unwrap_or<E, A> : (Result<E, A>, A) -> A
unwrap_or (Err(_), fallback) = fallback
unwrap_or (Ok(value), _) = value

/// Transforms the `Ok` value with `f`, leaving `Err` unchanged.
pub map_ok<E, A, B> : (A -> B, Result<E, A>) -> Result<E, B>
map_ok (_, Err(error)) = Err(error)
map_ok (f, Ok(value)) = Ok(f(value))

/// Transforms the `Err` value with `f`, leaving `Ok` unchanged.
pub map_err<E, F, A> : (E -> F, Result<E, A>) -> Result<F, A>
map_err (f, Err(error)) = Err(f(error))
map_err (_, Ok(value)) = Ok(value)

/// Chains a fallible function `f` on `Ok(value)`, propagating `Err`.
pub and_then<E, A, B> : (Result<E, A>, A -> Result<E, B>) -> Result<E, B>
and_then (Err(error), _) = Err(error)
and_then (Ok(value), f) = f(value)

/// Converts `Ok(value)` to `Some(value)` and discards `Err(_)` as `None`.
pub to_option<E, A> : Result<E, A> -> Option<A>
to_option (Err(_)) = None
to_option (Ok(value)) = Some(value)

/// Structural equality for `Result<E, A>` when `E` and `A` implement `Eq`.
pub impl<E, A> Eq<Result<E, A>> where Eq<E>, Eq<A> {
    eq (Err(left), Err(right)) = eq((left, right))
    eq (Ok(left), Ok(right)) = eq((left, right))
    eq (_, _) = false
}

/// Total ordering for `Result<E, A>` (`Err(_) < Ok(_)`).
pub impl<E, A> Ord<Result<E, A>> where Ord<E>, Ord<A> {
    compare (Err(left), Err(right)) = compare((left, right))
    compare (Err(_), Ok(_)) = Lt
    compare (Ok(_), Err(_)) = Gt
    compare (Ok(left), Ok(right)) = compare((left, right))
}
