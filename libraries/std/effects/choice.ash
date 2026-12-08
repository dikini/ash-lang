//! Nondeterministic choice effect (`Choice<C>`, `IChoice`) and `Alternatives<C>`.

/// Linked list of nondeterministic candidate alternatives for `Choice<C>`.
pub type Alternatives<C> = NoAlternatives
    | Alternative((C, Alternatives<C>))

/// Handler interface for nondeterministic choice over candidates of type `C`.
pub interface IChoice<H, C, A> {
    find : (H, Alternatives<C>, C -> A) -> A
}

/// Nondeterministic choice effect requesting one candidate of type `C`.
pub effect Choice<C> handler<H, A> uses IChoice<H, C, A>
