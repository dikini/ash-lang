//! Optional values (`Option<A> = None | Some(A)`) and combinators.

pub import eq (Eq)
import eq (eq)
pub import ord (Ord)
import ord (Ordering, Lt, EqOrd, Gt, compare)

/// Represents an optional value: either `None` (absent) or `Some(value)`.
pub type Option<A> =
    None
    | Some(A)

/// Returns `true` if the option is `Some(_)`.
pub is_some<A> : Option<A> -> Bool
is_some None = false
is_some (Some(_)) = true

/// Returns `true` if the option is `None`.
pub is_none<A> : Option<A> -> Bool
is_none None = true
is_none (Some(_)) = false

/// Extracts the contained value or returns `fallback` if `None`.
pub unwrap_or<A> : (Option<A>, A) -> A
unwrap_or (None, fallback) = fallback
unwrap_or (Some(value), _) = value

/// Transforms the contained value with `f`, leaving `None` unchanged.
pub map_option<A, B> : (A -> B, Option<A>) -> Option<B>
map_option (_, None) = None
map_option (f, Some(value)) = Some(f(value))

/// Applies a fallible function `f` to `Some(value)`, propagating `None`.
pub and_then<A, B> : (Option<A>, A -> Option<B>) -> Option<B>
and_then (None, _) = None
and_then (Some(value), f) = f(value)

/// Returns the option if `Some`, otherwise evaluates the `fallback` thunk.
pub or_else<A> : (Option<A>, Unit -> Option<A>) -> Option<A>
or_else (None, fallback) = fallback(())
or_else (Some(value), _) = Some(value)

/// Structural equality for `Option<A>` when `A` implements `Eq`.
pub impl<A> Eq<Option<A>> where Eq<A> {
    eq (None, None) = true
    eq (Some(left), Some(right)) = eq((left, right))
    eq (_, _) = false
}

/// Total ordering for `Option<A>` (`None < Some(_)`).
pub impl<A> Ord<Option<A>> where Ord<A> {
    compare (None, None) = EqOrd
    compare (None, Some(_)) = Lt
    compare (Some(_), None) = Gt
    compare (Some(left), Some(right)) = compare((left, right))
}
