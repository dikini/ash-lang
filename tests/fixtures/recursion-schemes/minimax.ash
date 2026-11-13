import schemes as R

pub algebra<A> : ((A, A) -> Bool, R.Layer<A, (A, A)>) -> (A, A)
algebra (less, R.Leaf(score)) = (score, score)
algebra (less, R.Branch((_, (left_min, left_max), (right_min, right_max)))) = {
    let minimizing = match less((right_max, left_max)) {
        true => right_max
        false => left_max
    }
    let maximizing = match less((left_min, right_min)) {
        true => right_min
        false => left_min
    }
    (minimizing, maximizing)
}

pub evaluate<H, A> : (H, (A, A) -> Bool, R.Tree<A>) -> (A, A) where R.ForkJoin<H>
evaluate (execution, less, tree) = {
    let combine : R.Layer<A, (A, A)> -> (A, A) = fn(layer) {
        algebra((less, layer))
    }
    R.fold((execution, combine, tree))
}

pub solve<H, S, A> : (H, (A, A) -> Bool, S -> R.Layer<A, S>, S) -> (A, A) where R.ForkJoin<H>
solve (execution, less, expand, seed) = {
    let combine : R.Layer<A, (A, A)> -> (A, A) = fn(layer) {
        algebra((less, layer))
    }
    R.hylo((execution, combine, expand, seed))
}
