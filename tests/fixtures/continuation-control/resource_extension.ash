
pub yielded<S: Scope> : Ready<S> -> Ready<S> ! {Raw.Yield<S>} state {S: Live -> Live}
yielded ready = match ready {
    Ready(authority) => Ready(Raw.yielded(authority))
}

pub finish_ticket<S: Scope> : Ready<S> -> Ready<S> ! {Raw.FinishTicket<S>} state {S: Live -> Live}
finish_ticket ready = match ready {
    Ready(authority) => Ready(Raw.finish_ticket(authority))
}
