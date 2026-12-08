//! Unital associative combination (`Monoid`), identity laws, and standard wrappers (`Sum`, `Product`, `First`, `Last`).

import @builtin.integer as I
pub import semigroup (Semigroup)
import semigroup (combine)

/// Left identity law: `op(id(()), x) = x`.
pub law LeftIdentity<A>(op : (A, A) -> A, id : Unit -> A) = forall (x : A). op(id(()), x) = x

/// Right identity law: `op(x, id(())) = x`.
pub law RightIdentity<A>(op : (A, A) -> A, id : Unit -> A) = forall (x : A). op(x, id(())) = x

/// Semigroup equipped with an identity element (`identity`).
pub interface Monoid<A> implies Semigroup<A> {
    identity : Unit -> A
}

/// Additive integer monoid wrapper (`0`, `+`).
pub type Sum = Sum(Int)

/// Unwraps the underlying `Int` from a `Sum`.
pub unsum : Sum -> Int
unsum (Sum(value)) = value

/// Combines `Sum` values by integer addition.
pub impl Semigroup<Sum> {
    combine pair = match pair {
        (Sum(left), Sum(right)) => Sum(I.add((left, right)))
    }
}

/// Additive identity `Sum(0)`.
pub impl Monoid<Sum> {
    identity () = Sum(0)
}

/// Multiplicative integer monoid wrapper (`1`, `*`).
pub type Product = Product(Int)

/// Unwraps the underlying `Int` from a `Product`.
pub unproduct : Product -> Int
unproduct (Product(value)) = value

/// Combines `Product` values by integer multiplication.
pub impl Semigroup<Product> {
    combine pair = match pair {
        (Product(left), Product(right)) => Product(I.mul((left, right)))
    }
}

/// Multiplicative identity `Product(1)`.
pub impl Monoid<Product> {
    identity () = Product(1)
}

/// Semigroup wrapper that keeps the leftmost value under `combine`.
pub type First<A> = First(A)

/// Unwraps the underlying value from `First`.
pub unfirst<A> : First<A> -> A
unfirst (First(value)) = value

/// Always returns the left `First` operand.
pub impl<A> Semigroup<First<A>> {
    combine (First(left), First(_)) = First(left)
}

/// Semigroup wrapper that keeps the rightmost value under `combine`.
pub type Last<A> = Last(A)

/// Unwraps the underlying value from `Last`.
pub unlast<A> : Last<A> -> A
unlast (Last(value)) = value

/// Always returns the right `Last` operand.
pub impl<A> Semigroup<Last<A>> {
    combine (Last(_), Last(right)) = Last(right)
}
