//! Data structures that can be reduced to a summary value (`Foldable`, `fold_map`).

import @std.core.option (Option, None, Some)
import @std.algebra.semigroup (Semigroup, combine)
import @std.algebra.monoid (Monoid, identity)

/// Containers supporting right-associative folding (`fold_right`).
pub interface Foldable<T : Type -> Type> {
    fold_right<A, B> : ((A, B) -> B, B, T<A>) -> B
}

/// Maps each element to a monoid `M` and combines the results right-to-left.
pub fold_map<T : Type -> Type, A, M> : (A -> M, T<A>) -> M where Foldable<T>, Monoid<M>
fold_map (to_monoid, container) = {
    let step : (A, M) -> M = fn(pair) {
        match pair {
            (item, acc) => combine((to_monoid(item), acc))
        }
    }
    fold_right((step, identity(()), container))
}

/// Folds `None` to the initial accumulator and `Some(value)` via `step`.
pub impl Foldable<Option> {
    fold_right (_, acc, None) = acc
    fold_right (step, acc, Some(value)) = step((value, acc))
}
