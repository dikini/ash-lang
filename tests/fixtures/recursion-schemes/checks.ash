import schemes as R
import schemes (par, impl ForkJoin)
import sorting as S
import sample as E

equal_int : (Int, Int) -> Bool
equal_int (left, right) = left == right

same_by<A> : ((A, A) -> Bool, S.List<A>, S.List<A>) -> Bool
same_by (equal, left, right) = match (left, right) {
    (S.Nil, S.Nil) => true
    (S.Cons((first, rest)), S.Cons((second, tail))) => match equal((first, second)) {
        true => same_by((equal, rest, tail))
        false => false
    }
    _ => false
}

encode : R.Layer<Int, Int> -> Int
encode layer = match layer {
    R.Leaf(value) => value
    R.Branch((value, left, right)) => value + 10 * left + 100 * right
}

decompose : Int -> R.Layer<Int, Int>
decompose seed = match seed == 0 {
    true => R.Branch((7, 1, 2))
    false => R.Leaf(seed + 1)
}

fork_join : Unit -> Bool
fork_join () = {
    let left : Unit -> Int = fn(()) {
        21
    }
    let right : Unit -> Bool = fn(()) {
        true
    }
    let (number, flag) = par((R.Sequential, R.Job(((), left)), R.Job(((), right))))
    match flag {
        true => number == 21
        false => false
    }
}

asymmetric_fold : Unit -> Bool
asymmetric_fold () = {
    let tree = R.Fork((7, R.Tip(2), R.Fork((3, R.Tip(4), R.Tip(5)))))
    R.fold((R.Sequential, encode, tree)) == 54327
}

unfold_shape : Unit -> Bool
unfold_shape () = match R.unfold((R.Sequential, decompose, 0)) {
    R.Fork((payload, R.Tip(left), R.Tip(right))) => match (payload == 7, left == 2, right == 3) {
        (true, true, true) => true
        _ => false
    }
    _ => false
}

fusion : Unit -> Bool
fusion () = {
    let tree = R.unfold((R.Sequential, decompose, 0))
    match (R.fold((R.Sequential, encode, tree)) == 327, R.hylo((R.Sequential, encode, decompose, 0)) == 327) {
        (true, true) => true
        _ => false
    }
}

sort_case : (S.List<Int>, S.List<Int>) -> Bool
sort_case (values, expected) = {
    let quick = S.quicksort((R.Sequential, E.less, values))
    let merged = S.mergesort((R.Sequential, E.less, values))
    let quick_tree = R.unfold((R.Sequential, E.quick_layer, values))
    let merge_tree = R.unfold((R.Sequential, S.merge_split, values))
    let quick_fold = R.fold((R.Sequential, S.quick_join, quick_tree))
    let merge_fold = R.fold((R.Sequential, E.merge_layer, merge_tree))
    let quick_count = R.fold((R.Sequential, E.count_layer, quick_tree))
    let merge_count = R.fold((R.Sequential, E.count_layer, merge_tree))
    match (
        same_by((equal_int, quick, expected)),
        same_by((equal_int, merged, expected)),
        same_by((equal_int, quick_fold, expected)),
        same_by((equal_int, merge_fold, expected)),
        quick_count == S.length(values),
        merge_count == S.length(values)
    ) {
        (true, true, true, true, true, true) => true
        _ => false
    }
}

quick_partition : Unit -> Bool
quick_partition () = match E.quick_layer(E.values(())) {
    R.Leaf(values) => false
    R.Branch((pivot, smaller, bigger)) => match (
        same_by((equal_int, pivot, S.Cons((3, S.Nil)))),
        same_by((equal_int, smaller, S.Cons((1, S.Cons((1, S.Cons((2, S.Nil)))))))),
        same_by((equal_int, bigger, S.Cons((4, S.Cons((5, S.Cons((9, S.Nil))))))))
    ) {
        (true, true, true) => true
        _ => false
    }
}

merge_halves : (S.List<Int>, S.List<Int>, S.List<Int>) -> Bool
merge_halves (input, expected_left, expected_right) = match S.merge_split(input) {
    R.Leaf(values) => false
    R.Branch((payload, left, right)) => match (
        same_by((equal_int, payload, S.Nil)),
        same_by((equal_int, left, expected_left)),
        same_by((equal_int, right, expected_right)),
        same_by((equal_int, S.append((left, right)), input))
    ) {
        (true, true, true, true) => true
        _ => false
    }
}

less_key : ((Int, Int), (Int, Int)) -> Bool
less_key ((first, first_tag), (second, second_tag)) = E.less((first, second))

equal_pair : ((Int, Int), (Int, Int)) -> Bool
equal_pair ((first, first_tag), (second, second_tag)) = match (first == second, first_tag == second_tag) {
    (true, true) => true
    _ => false
}

stable_merge : Unit -> Bool
stable_merge () = {
    let input = S.Cons(((2, 0), S.Cons(((1, 1), S.Cons(((2, 2), S.Cons(((1, 3), S.Cons(((2, 4), S.Nil))))))))))
    let expected = S.Cons(((1, 1), S.Cons(((1, 3), S.Cons(((2, 0), S.Cons(((2, 2), S.Cons(((2, 4), S.Nil))))))))))
    let sorted = S.mergesort((R.Sequential, less_key, input))
    same_by((equal_pair, sorted, expected))
}

main : Unit -> (Bool, Bool, Bool, Bool, Bool, Bool, Bool, Bool, Bool, Bool, Bool, Bool, Bool, Bool)
main () = (
    fork_join(()),
    asymmetric_fold(()),
    unfold_shape(()),
    fusion(()),
    sort_case((S.Nil, S.Nil)),
    sort_case((S.Cons((7, S.Nil)), S.Cons((7, S.Nil)))),
    sort_case((S.Cons((0, S.Cons((1, S.Cons((2, S.Cons((3, S.Cons((4, S.Nil)))))))))), S.Cons((0, S.Cons((1, S.Cons((2, S.Cons((3, S.Cons((4, S.Nil)))))))))))),
    sort_case((S.Cons((4, S.Cons((3, S.Cons((2, S.Cons((1, S.Cons((0, S.Nil)))))))))), S.Cons((0, S.Cons((1, S.Cons((2, S.Cons((3, S.Cons((4, S.Nil)))))))))))),
    sort_case((E.values(()), E.expected(()))),
    sort_case((S.Cons((2, S.Cons((2, S.Cons((2, S.Cons((2, S.Nil)))))))), S.Cons((2, S.Cons((2, S.Cons((2, S.Cons((2, S.Nil)))))))))),
    quick_partition(()),
    merge_halves((E.values(()), S.Cons((3, S.Cons((1, S.Cons((4, S.Nil)))))), S.Cons((1, S.Cons((5, S.Cons((9, S.Cons((2, S.Nil)))))))))),
    merge_halves((S.Cons((3, S.Cons((1, S.Cons((4, S.Cons((2, S.Nil)))))))), S.Cons((3, S.Cons((1, S.Nil)))), S.Cons((4, S.Cons((2, S.Nil)))))),
    stable_merge(())
)
