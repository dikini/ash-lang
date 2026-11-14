import schemes as R

pub type List<A> =
    Nil
    | Cons((A, List<A>))

pub append<A> : (List<A>, List<A>) -> List<A>
append (Nil, right) = right
append (Cons((head, tail)), right) = Cons((head, append((tail, right))))

pub length<A> : List<A> -> Int
length Nil = 0
length (Cons((_, tail))) = 1 + length(tail)

partition<A> : ((A, A) -> Bool, A, List<A>) -> (List<A>, List<A>)
partition (_, _, Nil) = (Nil, Nil)
partition (less, pivot, Cons((head, tail))) = {
    let (smaller, bigger) = partition((less, pivot, tail))
    match less((head, pivot)) {
        true => (Cons((head, smaller)), bigger)
        false => (smaller, Cons((head, bigger)))
    }
}

pub quick_split<A> : ((A, A) -> Bool, List<A>) -> R.Layer<List<A>, List<A>>
quick_split (_, Nil) = R.Leaf(Nil)
quick_split (less, Cons((pivot, tail))) = {
    let (smaller, bigger) = partition((less, pivot, tail))
    R.Branch((Cons((pivot, Nil)), smaller, bigger))
}

pub quick_join<A> : R.Layer<List<A>, List<A>> -> List<A>
quick_join (R.Leaf(items)) = items
quick_join (R.Branch((pivot, left, right))) = append((left, append((pivot, right))))

half_walk<A> : (List<A>, List<A>) -> (List<A>, List<A>)
half_walk (slow, fast) = match (slow, fast) {
    (Cons((head, tail)), Cons((_, Cons((_, next))))) => {
        let (left, right) = half_walk((tail, next))
        (Cons((head, left)), right)
    }
    _ => (Nil, slow)
}

pub merge_split<A> : List<A> -> R.Layer<List<A>, List<A>>
merge_split items = match items {
    Nil => R.Leaf(items)
    Cons((_, Nil)) => R.Leaf(items)
    _ => {
        let (left, right) = half_walk((items, items))
        R.Branch((Nil, left, right))
    }
}

merge<A> : ((A, A) -> Bool, List<A>, List<A>) -> List<A>
merge (less, left, right) = match (left, right) {
    (Nil, _) => right
    (_, Nil) => left
    (Cons((left_head, left_tail)), Cons((right_head, right_tail))) => match less((right_head, left_head)) {
        true => Cons((right_head, merge((less, left, right_tail))))
        false => Cons((left_head, merge((less, left_tail, right))))
    }
}

pub merge_join<A> : ((A, A) -> Bool, R.Layer<List<A>, List<A>>) -> List<A>
merge_join (_, R.Leaf(items)) = items
merge_join (less, R.Branch((_, left, right))) = merge((less, left, right))

pub quicksort<H, A> : (H, (A, A) -> Bool, List<A>) -> List<A> where R.ForkJoin<H>
quicksort (execution, less, items) = {
    let alg : R.Layer<List<A>, List<A>> -> List<A> = fn(layer) {
        quick_join(layer)
    }
    let coalg : List<A> -> R.Layer<List<A>, List<A>> = fn(seed) {
        quick_split((less, seed))
    }
    R.hylo((execution, alg, coalg, items))
}

pub mergesort<H, A> : (H, (A, A) -> Bool, List<A>) -> List<A> where R.ForkJoin<H>
mergesort (execution, less, items) = {
    let alg : R.Layer<List<A>, List<A>> -> List<A> = fn(layer) {
        merge_join((less, layer))
    }
    let coalg : List<A> -> R.Layer<List<A>, List<A>> = fn(seed) {
        merge_split(seed)
    }
    R.hylo((execution, alg, coalg, items))
}
