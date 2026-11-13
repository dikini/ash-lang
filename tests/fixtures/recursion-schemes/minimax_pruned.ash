import schemes as R
import schemes (impl ForkJoin)
import sorting as S
import sample as E
import minimax as M
import minimax_entry as G

type Limit = Open
    | At(Int)
type Bounds = Bounds((Limit, Limit))
pub type Pruning = Pruning

pub interface Continue<H> {
    after_left : (H, Bool, Int, Bounds, (Bounds -> (Int, S.List<Int>))) -> (Int, S.List<Int>)
}

minimum : (Int, Int) -> Int
minimum (left, right) = match E.less((left, right)) {
    true => left
    false => right
}

maximum : (Int, Int) -> Int
maximum (left, right) = match E.less((left, right)) {
    true => right
    false => left
}

tighten : (Bool, Int, Bounds) -> Bounds
tighten (true, score, Bounds((lower, Open))) = Bounds((lower, At(score)))
tighten (true, score, Bounds((lower, At(upper)))) = Bounds((lower, At(minimum((score, upper)))))
tighten (false, score, Bounds((Open, upper))) = Bounds((At(score), upper))
tighten (false, score, Bounds((At(lower), upper))) = Bounds((At(maximum((score, lower))), upper))

cut : Bounds -> Bool
cut (Bounds((At(lower), At(upper)))) = match E.less((lower, upper)) {
    true => false
    false => true
}
cut _ = false

pub impl Continue<Pruning> {
    after_left (handler, minimizing, first, bounds, right) = {
        let next = tighten((minimizing, first, bounds))
        match cut(next) {
            true => (first, S.Nil)
            false => {
                let (second, visits) = right(next)
                let score = match minimizing {
                    true => minimum((first, second))
                    false => maximum((first, second))
                }
                (score, visits)
            }
        }
    }
}

evaluate : (Bool, Bounds, R.Tree<Int>) -> (Int, S.List<Int>)
evaluate (minimizing, bounds, R.Tip(score)) = (score, S.Cons((score, S.Nil)))
evaluate (minimizing, bounds, R.Fork((label, left, right))) = {
    let child_minimizing = match minimizing {
        true => false
        false => true
    }
    let (first, left_visits) = evaluate((child_minimizing, bounds, left))
    let later : (Bounds -> (Int, S.List<Int>)) = fn(next) {
        evaluate((child_minimizing, next, right))
    }
    let (score, right_visits) = after_left((Pruning, minimizing, first, bounds, later))
    (score, S.append((left_visits, right_visits)))
}

pub solve : R.Tree<Int> -> ((Int, Int), (S.List<Int>, S.List<Int>))
solve tree = {
    let (minimum_score, minimum_visits) = evaluate((true, Bounds((Open, Open)), tree))
    let (maximum_score, maximum_visits) = evaluate((false, Bounds((Open, Open)), tree))
    ((minimum_score, maximum_score), (minimum_visits, maximum_visits))
}

same_visits : (S.List<Int>, S.List<Int>) -> Bool
same_visits (S.Nil, S.Nil) = true
same_visits (S.Cons((left, rest_left)), S.Cons((right, rest_right))) = match left == right {
    true => same_visits((rest_left, rest_right))
    false => false
}
same_visits _ = false

main : Unit -> (Bool, Bool, Int, Int, Bool, Bool)
main () = {
    let tree = R.unfold((R.Sequential, G.expand, G.Root))
    let (oracle_min, oracle_max) = M.evaluate((R.Sequential, E.less, tree))
    let ((pruned_min, pruned_max), (min_visits, max_visits)) = solve(tree)
    let expected_min = S.Cons((3, S.Cons((5, S.Cons((2, S.Cons((9, S.Nil))))))))
    let expected_max = S.Cons((3, S.Cons((5, S.Cons((2, S.Nil))))))
    (pruned_min == oracle_min, pruned_max == oracle_max,
        S.length(min_visits), S.length(max_visits),
        same_visits((min_visits, expected_min)), same_visits((max_visits, expected_max)))
}
