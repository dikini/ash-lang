pub interface IPass<H, P, A> {
    pass : (H, P) -> A
}

pub effect Pass<E> handler<H, A> uses IPass<H, E, A>

pub impl IPass<P, P, Int> {
    pass (_, _) = 42
}

relay<S : EffectRow> : (Unit -> Unit ! {| S}) -> Int ! {Pass<Unit -> Unit ! {| S}>}
using (Pass<Unit -> Unit ! {| S}> : Unit -> Unit ! {| S}) answering Int
relay action = perform Pass<Unit -> Unit ! {| S}>.pass (action)

pub outer<R : EffectRow> : (Unit -> Unit ! {| R}) -> Int ! {Pass<Unit -> Unit ! {| R}>}
using (Pass<Unit -> Unit ! {| R}> : Unit -> Unit ! {| R}) answering Int
outer action = relay action
