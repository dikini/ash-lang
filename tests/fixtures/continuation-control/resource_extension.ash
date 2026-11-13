
pub yielded<S: Scope> : Ready<S> -> Ready<S> ! {Raw.Yield<S>} state {S: Live -> Live}
yielded ready = match ready {
    Ready(authority) => Ready(Raw.yielded(authority))
}
