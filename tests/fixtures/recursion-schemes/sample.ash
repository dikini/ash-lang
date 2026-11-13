import schemes as R
import sorting as S

seek_less : (Int, Int, Int) -> Bool
seek_less (left, right, cursor) = match cursor == right {
    true => false
    false => match cursor == left {
        true => true
        false => seek_less((left, right, cursor + 1))
    }
}

pub less : (Int, Int) -> Bool
less (left, right) = seek_less((left, right, 0))

pub values : Unit -> S.List<Int>
values () = S.Cons((3, S.Cons((1, S.Cons((4, S.Cons((1, S.Cons((5, S.Cons((9, S.Cons((2, S.Nil))))))))))))))

pub expected : Unit -> S.List<Int>
expected () = S.Cons((1, S.Cons((1, S.Cons((2, S.Cons((3, S.Cons((4, S.Cons((5, S.Cons((9, S.Nil))))))))))))))

pub quick_layer : S.List<Int> -> R.Layer<S.List<Int>, S.List<Int>>
quick_layer values = S.quick_split((less, values))

pub merge_layer : R.Layer<S.List<Int>, S.List<Int>> -> S.List<Int>
merge_layer layer = S.merge_join((less, layer))

pub count_layer : R.Layer<S.List<Int>, Int> -> Int
count_layer layer = match layer {
    R.Leaf(values) => S.length(values)
    R.Branch((values, left, right)) => S.length(values) + left + right
}
