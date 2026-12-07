pub law Associative<A>(op : (A, A) -> A) = forall (x : A, y : A, z : A). op(op(x, y), z) = op(x, op(y, z))

pub interface Semigroup<A> {
    combine : (A, A) -> A
}

pub combine3<A> : (A, A, A) -> A where Semigroup<A>
combine3 (a, b, c) = combine((combine((a, b)), c))
