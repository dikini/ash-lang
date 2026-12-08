//! Nondeterministic choice effect (`Choice<C>`, `IChoice`) and `Alternatives<C>`.

pub type Alternatives<C> = NoAlternatives
    | Alternative((C, Alternatives<C>))

pub interface IChoice<H, C, A> {
    find : (H, Alternatives<C>, C -> A) -> A
}

pub effect Choice<C> handler<H, A> uses IChoice<H, C, A>
