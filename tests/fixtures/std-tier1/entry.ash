import @builtin.integer as I
import @std.core.eq as Eq
import @std.core.eq (impl Eq)
import @std.core.ord as Ord
import @std.core.ord (impl Ord)
import @std.core.option as Opt
import @std.core.option (Option, None, Some, impl Eq, impl Ord)
import @std.core.result as Res
import @std.core.result (Result, Err, Ok, impl Eq, impl Ord)
import @std.algebra.semigroup as Sg
import @std.algebra.monoid as Mon
import @std.algebra.monoid (Sum, Product, impl Semigroup, impl Monoid)
import @std.control.functor as Func
import @std.control.functor (impl Functor)
import @std.control.applicative as App
import @std.control.applicative (impl Applicative)
import @std.control.foldable as Fold
import @std.control.foldable (impl Foldable)
import @std.data.list as L
import @std.data.list (List, Nil, Cons, impl Eq, impl Semigroup, impl Monoid, impl Functor, impl Foldable)
import @std.data.queue as Q
import @std.data.int_map as IM
import @std.data.map as M
import @std.data.set as S

inc : Int -> Int
inc x = I.add((x, 1))

positive_ok : Int -> Result<Int, Int>
positive_ok n = match Ord.lt((n, 0)) {
    true => Err(n)
    false => Ok(inc(n))
}

to_sum : Int -> Sum
to_sum x = Sum(x)

to_prod : Int -> Product
to_prod x = Product(x)

main : Unit -> (Bool, Int, Int, Int, Int, Int, Int)
main () = {
    let sample : Option<Result<Int, Int>> = Some(Ok(42))
    let eq_ok = Eq.eq((sample, sample))
    let xs = Cons(1, Cons(2, Cons(3, Cons(4, Nil))))
    let sum_val = Mon.unsum(Fold.fold_map((to_sum, xs)))
    let prod_val = Mon.unproduct(Fold.fold_map((to_prod, xs)))

    let traversed = L.traverse_list((positive_ok, xs))
    let trav_len = match traversed {
        Err(_) => 0
        Ok(ys) => L.length(ys)
    }

    let q0 = Q.enqueue((10, Q.enqueue((20, Q.enqueue((30, Q.empty(())))))))
    let q_first = match Q.dequeue(q0) {
        None => 0
        Some((v, _)) => v
    }

    let im0 = IM.from_list(Cons((10, 100), Cons((20, 200), Cons((30, 300), Cons((5, 50), Cons((15, 150), Cons((25, 250), Nil)))))))
    let im1 = IM.remove((20, im0))
    let im_val = Opt.unwrap_or((IM.get((15, im1)), 0))

    let m0 = M.from_list(Cons((3, 30), Cons((1, 10), Cons((2, 20), Cons((4, 40), Nil)))))
    let m1 = M.remove((2, m0))
    let m_size = M.size(m1)

    let s1 = S.from_list(Cons(1, Cons(2, Cons(3, Nil))))
    let s2 = S.from_list(Cons(2, Cons(3, Cons(4, Nil))))
    let s_inter = S.size(S.intersection((s1, s2)))

    (eq_ok, sum_val, prod_val, I.add((trav_len, q_first)), im_val, m_size, s_inter)
}
