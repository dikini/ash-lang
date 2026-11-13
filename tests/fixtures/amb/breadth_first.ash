pub type Answer = Failure
    | Found((Int, Int))
    | Choice(Bool -> Answer)

pub type BreadthFirst = BreadthFirst

pub interface Amb<H> {
    choose : (H, Bool -> Answer) -> Answer
}

pub impl Amb<BreadthFirst> {
    choose (handler, next) = Choice(next)
}

type Jobs = Empty
    | More((Unit -> Answer, Jobs))

enqueue : (Jobs, Unit -> Answer) -> Jobs
enqueue (jobs, job) = match jobs {
    Empty => More((job, Empty))
    More((first, rest)) => More((first, enqueue((rest, job))))
}

drain : Jobs -> Answer
drain jobs = match jobs {
    Empty => Failure
    More((job, rest)) => match job(()) {
        Failure => drain(rest)
        Found(pair) => Found(pair)
        Choice(next) => {
            let left : Unit -> Answer = fn(()) {
                next(true)
            }
            let right : Unit -> Answer = fn(()) {
                next(false)
            }
            let pending = enqueue((rest, left))
            drain(enqueue((pending, right)))
        }
    }
}

pub breadth_first : (Unit -> Answer) -> Answer
breadth_first start = drain(More((start, Empty)))
