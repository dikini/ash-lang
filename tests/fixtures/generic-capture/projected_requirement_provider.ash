pub type View<S: Scope> = View(Unit @ {S})
pub type Carrier<T> = Carrier(T)

pub interface Keep<H> {
    keep : H -> H
}

pub impl<T> Keep<Carrier<T>> {
    keep value = value
}

pub relay<A> : Carrier<((Unit -> A) @ {support(A)})> -> Carrier<((Unit -> A) @ {support(A)})> where Keep<Carrier<((Unit -> A) @ {support(A)})>>
relay value = keep(value)
