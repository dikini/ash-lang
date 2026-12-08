//! Unital associative combination (`Monoid`), identity laws, and standard wrappers (`Sum`, `Product`, `First`, `Last`).

import @builtin.integer as I
pub import semigroup (Semigroup)
import semigroup (combine)

/// Left identity law: `op(id(()), x) = x`.
pub law LeftIdentity<A>(op : (A, A) -> A, id : Unit -> A) = forall (x : A). op(id(()), x) = x

pub law RightIdentity<A>(op : (A, A) -> A, id : Unit -> A) = forall (x : A). op(x, id(())) = x

pub interface Monoid<A> implies Semigroup<A> {
    identity : Unit -> A
}

pub type Sum = Sum(Int)

pub unsum : Sum -> Int
unsum (Sum(value)) = value

pub impl Semigroup<Sum> {
    combine pair = match pair {
        (Sum(left), Sum(right)) => Sum(I.add((left, right)))
    }
}

pub impl Monoid<Sum> {
    identity () = Sum(0)
}

pub type Product = Product(Int)

pub unproduct : Product -> Int
unproduct (Product(value)) = value

pub impl Semigroup<Product> {
    combine pair = match pair {
        (Product(left), Product(right)) => Product(I.mul((left, right)))
    }
}

pub impl Monoid<Product> {
    identity () = Product(1)
}

pub type First<A> = First(A)

pub unfirst<A> : First<A> -> A
unfirst (First(value)) = value

pub impl<A> Semigroup<First<A>> {
    combine (First(left), First(_)) = First(left)
}

pub type Last<A> = Last(A)

pub unlast<A> : Last<A> -> A
unlast (Last(value)) = value

pub impl<A> Semigroup<Last<A>> {
    combine (Last(_), Last(right)) = Last(right)
}
