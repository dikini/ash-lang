pub type View<S: Scope> = View(Unit @ {S})

pub interface Capture<H> {
    raw : H -> ((Unit -> H) @ {support(H)})
}

pub impl<S: Scope> Capture<View<S>> {
    raw view = fn(()) {
        view
    }
}
