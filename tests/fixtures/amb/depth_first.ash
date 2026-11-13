pub type Answer = Failure
    | Found((Int, Int))

pub type DepthFirst = DepthFirst

pub interface Amb<H> {
    choose : (H, Bool -> Answer) -> Answer
}

pub impl Amb<DepthFirst> {
    choose (handler, next) = match next(true) {
        Found(pair) => Found(pair)
        Failure => next(false)
    }
}

pub depth_first : (Unit -> Answer) -> Answer
depth_first start = start(())
