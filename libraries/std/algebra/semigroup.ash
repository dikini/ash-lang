//! Associative binary combination (`Semigroup`) and its associativity law.

/// Associativity law: `op(op(x, y), z) = op(x, op(y, z))`.
pub law Associative<A>(op : (A, A) -> A) = forall (x : A, y : A, z : A). op(op(x, y), z) = op(x, op(y, z))

/// Types with an associative binary `combine` operation.
pub interface Semigroup<A> {
    combine : (A, A) -> A
}

/// Combines three values left-to-right using `Semigroup.combine`.
pub combine3<A> : (A, A, A) -> A where Semigroup<A>
combine3 (a, b, c) = combine((combine((a, b)), c))
