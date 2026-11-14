pub type Layer<P, R> = Leaf(P)
    | Branch((P, R, R))

pub type Tree<P> = Tip(P)
    | Fork((P, Tree<P>, Tree<P>))

pub type Sequential = Sequential

pub type Job<C, A> = Job((C, C -> A))

pub interface ForkJoin<H> {
    par<C, D, A, B> : (H, Job<C, A>, Job<D, B>) -> (A, B)
}

pub impl ForkJoin<Sequential> {
    par (execution, Job((left_input, left)), Job((right_input, right))) = {
        let first = left(left_input)
        let second = right(right_input)
        (first, second)
    }
}

pub fold<H, P, A> : (H, Layer<P, A> -> A, Tree<P>) -> A where ForkJoin<H>
fold (execution, algebra, tree) = match tree {
    Tip(payload) => algebra(Leaf(payload))
    Fork((payload, left, right)) => {
        let run : (H, Layer<P, A> -> A, Tree<P>) -> A = fn(input) {
            fold(input)
        }
        let left_job = Job(((execution, algebra, left), run))
        let right_job = Job(((execution, algebra, right), run))
        let (first, second) = par((execution, left_job, right_job))
        algebra(Branch((payload, first, second)))
    }
}

pub unfold<H, P, S> : (H, S -> Layer<P, S>, S) -> Tree<P> where ForkJoin<H>
unfold (execution, coalgebra, seed) = match coalgebra(seed) {
    Leaf(payload) => Tip(payload)
    Branch((payload, left, right)) => {
        let run : (H, S -> Layer<P, S>, S) -> Tree<P> = fn(input) {
            unfold(input)
        }
        let left_job = Job(((execution, coalgebra, left), run))
        let right_job = Job(((execution, coalgebra, right), run))
        let (first, second) = par((execution, left_job, right_job))
        Fork((payload, first, second))
    }
}

pub hylo<H, P, S, A> : (H, Layer<P, A> -> A, S -> Layer<P, S>, S) -> A where ForkJoin<H>
hylo (execution, algebra, coalgebra, seed) = match coalgebra(seed) {
    Leaf(payload) => algebra(Leaf(payload))
    Branch((payload, left, right)) => {
        let run : (H, Layer<P, A> -> A, S -> Layer<P, S>, S) -> A = fn(input) {
            hylo(input)
        }
        let left_job = Job(((execution, algebra, coalgebra, left), run))
        let right_job = Job(((execution, algebra, coalgebra, right), run))
        let (first, second) = par((execution, left_job, right_job))
        algebra(Branch((payload, first, second)))
    }
}
