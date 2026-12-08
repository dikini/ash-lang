//! Persistent singly-linked lists (`List<A> = Nil | Cons(A, List<A>)`), traversals, and standard instances.

import @builtin.integer as I
pub import @std.core.eq (Eq)
import @std.core.eq (eq)
import @std.core.option (Option, None, Some)
pub import @std.algebra.semigroup (Semigroup)
import @std.algebra.semigroup (combine)
pub import @std.algebra.monoid (Monoid)
import @std.algebra.monoid (identity)
pub import @std.control.functor (Functor)
import @std.control.functor (map)
import @std.control.applicative (Applicative, pure, lift2)
pub import @std.control.foldable (Foldable)
import @std.control.foldable (fold_right)

pub type List<A> =
    Nil
    | Cons(A, List<A>)

pub is_empty<A> : List<A> -> Bool
is_empty Nil = true
is_empty (Cons(_, _)) = false

length_acc<A> : (Int, List<A>) -> Int
length_acc (acc, Nil) = acc
length_acc (acc, Cons(_, tail)) = length_acc((I.add((acc, 1)), tail))

pub length<A> : List<A> -> Int
length xs = length_acc((0, xs))

pub head<A> : List<A> -> Option<A>
head Nil = None
head (Cons(value, _)) = Some(value)

pub tail<A> : List<A> -> Option<List<A>>
tail Nil = None
tail (Cons(_, rest)) = Some(rest)

reverse_acc<A> : (List<A>, List<A>) -> List<A>
reverse_acc (acc, Nil) = acc
reverse_acc (acc, Cons(value, rest)) = reverse_acc((Cons(value, acc), rest))

pub reverse<A> : List<A> -> List<A>
reverse xs = reverse_acc((Nil, xs))

pub append<A> : (List<A>, List<A>) -> List<A>
append (Nil, right) = right
append (Cons(value, rest), right) = Cons(value, append((rest, right)))

pub map_list<A, B> : (A -> B, List<A>) -> List<B>
map_list (_, Nil) = Nil
map_list (f, Cons(value, rest)) = Cons(f(value), map_list((f, rest)))

pub filter<A> : (A -> Bool, List<A>) -> List<A>
filter (_, Nil) = Nil
filter (pred, Cons(value, rest)) = match pred(value) {
    true => Cons(value, filter((pred, rest)))
    false => filter((pred, rest))
}

pub fold_left<A, B> : ((B, A) -> B, B, List<A>) -> B
fold_left (_, acc, Nil) = acc
fold_left (step, acc, Cons(value, rest)) = fold_left((step, step((acc, value)), rest))

pub fold_right_list<A, B> : ((A, B) -> B, B, List<A>) -> B
fold_right_list (_, acc, Nil) = acc
fold_right_list (step, acc, Cons(value, rest)) = step((value, fold_right_list((step, acc, rest))))

pub zip<A, B> : (List<A>, List<B>) -> List<(A, B)>
zip (Cons(a, as_tail), Cons(b, bs_tail)) = Cons((a, b), zip((as_tail, bs_tail)))
zip (_, _) = Nil

pub traverse_list<F : Type -> Type, A, B> : (A -> F<B>, List<A>) -> F<List<B>> where Applicative<F>
traverse_list (_, Nil) = pure(Nil)
traverse_list (visit, Cons(value, rest)) = lift2((Cons, visit(value), traverse_list((visit, rest))))

pub impl<A> Eq<List<A>> where Eq<A> {
    eq (Nil, Nil) = true
    eq (Cons(a, as_tail), Cons(b, bs_tail)) = match eq((a, b)) {
        true => eq((as_tail, bs_tail))
        false => false
    }
    eq (_, _) = false
}

pub impl<A> Semigroup<List<A>> {
    combine pair = append(pair)
}

pub impl<A> Monoid<List<A>> {
    identity () = Nil
}

pub impl Functor<List> {
    map pair = map_list(pair)
}

pub impl Foldable<List> {
    fold_right args = fold_right_list(args)
}
