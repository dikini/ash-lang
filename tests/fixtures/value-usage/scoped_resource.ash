import @builtin.foreign as F
import scoped_native as Raw

pub opaque linear type Ready<S: Scope> = Ready(Raw.Authority<S>)
pub opaque type View<S: Scope> = View(Raw.View<S>)
pub opaque linear type Pending<S: Scope> = Pending((
    Ready<S>,
    linear (Ready<S> -> (Ready<S>, F.Address) ! {Raw.Read<S>} state {S: Live -> Live}) @ {S}
))

pub type Host = Host
pub interface Complete<H> {
    complete<S: Scope> : H -> (Pending<S> -> F.Address ! {Raw.Read<S>, Raw.Release<S>} state {S: Live -> Closed})
}
pub impl Complete<Host> {
    complete host = fn(pending) {
        let (ready, snapshot) = settle(pending)
        let done = close(ready)
        snapshot
    }
}

pub acquire<S: Scope> : Unit -> (Ready<S>, View<S>) ! {Raw.Acquire<S>} state {S: Unissued -> Live}
acquire () = {
    let (authority, view) = Raw.acquire(())
    (Ready(authority), View(view))
}

pub allocate<S: Scope> : Ready<S> -> (Ready<S>, View<S>) ! {Raw.Allocate<S>} state {S: Live -> Live}
allocate ready = match ready {
    Ready(authority) => {
        let (next, view) = Raw.allocate(authority)
        (Ready(next), View(view))
    }
}

pub read<S: Scope> : (Ready<S>, View<S>) -> (Ready<S>, F.Address) ! {Raw.Read<S>} state {S: Live -> Live}
read (ready, view) = match (ready, view) {
    (Ready(authority), View(raw)) => {
        let (next, snapshot) = Raw.read((authority, raw))
        (Ready(next), snapshot)
    }
}

pub arm<S: Scope> : (
    Ready<S>,
    linear (Ready<S> -> (Ready<S>, F.Address) ! {Raw.Read<S>} state {S: Live -> Live}) @ {S}
) -> Pending<S> state {S: Live -> Live}
arm pair = Pending(pair)

pub settle<S: Scope> : Pending<S> -> (Ready<S>, F.Address) ! {Raw.Read<S>} state {S: Live -> Live}
settle pending = match pending {
    Pending(pair) => {
        let (ready, action) = pair
        action(ready)
    }
}

pub close<S: Scope> : Ready<S> -> Unit ! {Raw.Release<S>} state {S: Live -> Closed}
close ready = match ready {
    Ready(authority) => Raw.release(authority)
}

pub completed : Unit -> Bool ! {Raw.Completed}
completed () = F.is_null(Raw.completed(()))
