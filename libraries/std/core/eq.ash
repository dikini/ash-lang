//! Structural equality interface (`Eq`) and primitive instances.

import @builtin.integer as I
import @builtin.string as S
import @builtin.bytes as B

/// Types with a total structural equality relation.
pub interface Eq<A> {
    eq : (A, A) -> Bool
}

/// Negation of `eq`.
pub neq<A> : (A, A) -> Bool where Eq<A>
neq (left, right) = match eq((left, right)) {
    true => false
    false => true
}

/// Trivial equality for `Unit` (always `true`).
pub impl Eq<Unit> {
    eq ((), ()) = true
}

/// Structural equality for `Bool`.
pub impl Eq<Bool> {
    eq (true, true) = true
    eq (false, false) = true
    eq (_, _) = false
}

/// Exact arbitrary-precision equality for `Int`.
pub impl Eq<Int> {
    eq (left, right) = I.equal((left, right))
}

/// UTF-8 byte equality for `String`.
pub impl Eq<String> {
    eq (left, right) = S.equal((left, right))
}

/// Byte-for-byte equality for `Bytes`.
pub impl Eq<Bytes> {
    eq (left, right) = B.equal((left, right))
}
