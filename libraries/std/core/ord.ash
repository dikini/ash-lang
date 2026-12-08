//! Total ordering (`Ord`), `Ordering`, and exact arbitrary-precision `Int` arithmetic helpers (`negate_int`, `sub_int`, `compare_int`).

import @builtin.integer as I
import @builtin.machine as M
import eq (Eq, eq, impl Eq)

/// Result of comparing two values in a total order.
pub type Ordering =
    Lt
    | EqOrd
    | Gt

/// Structural equality for `Ordering`.
pub impl Eq<Ordering> {
    eq (Lt, Lt) = true
    eq (EqOrd, EqOrd) = true
    eq (Gt, Gt) = true
    eq (_, _) = false
}

/// Types with a total ordering consistent with `Eq`.
pub interface Ord<A> implies Eq<A> {
    compare : (A, A) -> Ordering
}

/// Returns `true` if `left < right`.
pub lt<A> : (A, A) -> Bool where Ord<A>
lt (left, right) = match compare((left, right)) {
    Lt => true
    _ => false
}

/// Returns `true` if `left <= right`.
pub le<A> : (A, A) -> Bool where Ord<A>
le (left, right) = match compare((left, right)) {
    Gt => false
    _ => true
}

/// Returns `true` if `left > right`.
pub gt<A> : (A, A) -> Bool where Ord<A>
gt (left, right) = match compare((left, right)) {
    Gt => true
    _ => false
}

/// Returns `true` if `left >= right`.
pub ge<A> : (A, A) -> Bool where Ord<A>
ge (left, right) = match compare((left, right)) {
    Lt => false
    _ => true
}

/// Returns the smaller of two values (preferring `left` when equal).
pub min<A> : (A, A) -> A where Ord<A>
min (left, right) = match compare((left, right)) {
    Gt => right
    _ => left
}

/// Returns the larger of two values (preferring `left` when equal).
pub max<A> : (A, A) -> A where Ord<A>
max (left, right) = match compare((left, right)) {
    Lt => right
    _ => left
}

neg_one : Unit -> Int
neg_one () = match (M.i32_from_int(0), M.i32_from_int(1)) {
    (M.I32Converted(zero), M.I32Converted(one)) => match M.i32_sub((zero, one)) {
        M.I32Value(minus_one) => M.i32_to_int(minus_one)
        _ => 0
    }
    _ => 0
}

/// Negates an arbitrary-precision `Int`.
pub negate_int : Int -> Int
negate_int value = I.mul((neg_one(()), value))

/// Subtracts `right` from `left` (`left - right`).
pub sub_int : (Int, Int) -> Int
sub_int (left, right) = I.add((left, negate_int(right)))

/// Compares two arbitrary-precision `Int` values.
pub compare_int : (Int, Int) -> Ordering
compare_int (left, right) = match I.equal((left, right)) {
    true => EqOrd
    false => {
        let diff = sub_int((left, right))
        match I.split_base256(diff) {
            I.Negative => Lt
            I.Parts(_) => Gt
        }
    }
}

/// Trivial total ordering for `Unit` (always `EqOrd`).
pub impl Ord<Unit> {
    compare ((), ()) = EqOrd
}

/// Total ordering for `Bool` (`false < true`).
pub impl Ord<Bool> {
    compare (false, false) = EqOrd
    compare (true, true) = EqOrd
    compare (false, true) = Lt
    compare (true, false) = Gt
}

/// Exact total ordering for arbitrary-precision `Int`.
pub impl Ord<Int> {
    compare pair = compare_int(pair)
}
