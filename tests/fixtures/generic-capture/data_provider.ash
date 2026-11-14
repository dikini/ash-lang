pub type View<S: Scope> = View(Unit @ {S})
pub type Saved<A> = Saved(((Unit -> A) @ {support(A)}))

pub take<S: Scope> : Saved<View<S>> -> View<S> state {S: Live -> Live}
take saved = match saved {
    Saved(action) => action(())
}
