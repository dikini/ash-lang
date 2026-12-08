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

pub impl Eq<Unit> {
    eq ((), ()) = true
}

pub impl Eq<Bool> {
    eq (true, true) = true
    eq (false, false) = true
    eq (_, _) = false
}

pub impl Eq<Int> {
    eq (left, right) = I.equal((left, right))
}

pub impl Eq<String> {
    eq (left, right) = S.equal((left, right))
}

pub impl Eq<Bytes> {
    eq (left, right) = B.equal((left, right))
}
