import @builtin.foreign as F
import scoped_native as Raw
import scoped_resource as R

pub opaque linear type Template<S: Scope> = Template((
    R.Ready<S>,
    ((R.Ready<S>, Bool) -> (R.Ready<S>, Int) ! {Raw.Read<S>} state {S: Live -> Live}) @ {S},
    linear (R.Ready<S> -> (R.Ready<S>, F.Address) ! {Raw.Read<S>} state {S: Live -> Live}) @ {S}
))

pub type Host = Host
pub interface Control<H> {
    enter<S: Scope> : H -> ((Template<S>, Bool) -> (Template<S>, Int) ! {Raw.Read<S>} state {S: Live -> Live})
    close<S: Scope> : H -> (Template<S> -> F.Address ! {Raw.Read<S>, Raw.FinishTicket<S>, Raw.Release<S>} state {S: Live -> Closed})
}

pub impl Control<Host> {
    enter host = fn(pair) {
        let (next, answer) = replay(pair)
        (next, answer + 100)
    }
    close host = fn(saved) {
        settle(saved)
    }
}

pub start<S: Scope> : Unit -> Template<S> ! {Raw.Acquire<S>, Raw.Allocate<S>, Raw.Read<S>, Raw.Yield<S>} state {S: Unissued -> Live}
start () = {
    let (initial, first_view) : (R.Ready<S>, R.View<S>) = R.acquire(())
    let (owner, second_view) = R.allocate(initial)
    let (started, prefix) = R.read((owner, first_view))
    let code : ((R.Ready<S>, Bool) -> (R.Ready<S>, Int) ! {Raw.Read<S>} state {S: Live -> Live}) @ {S} = fn(pair) {
        let (ready, reply) = pair
        let (next, snapshot) = R.read((ready, first_view))
        let answer = match reply {
            true => 11
            false => 20
        }
        (next, answer)
    }
    let action : linear (R.Ready<S> -> (R.Ready<S>, F.Address) ! {Raw.Read<S>} state {S: Live -> Live}) @ {S} = fn(ready) {
        R.read((ready, second_view))
    }
    let saved = R.yielded(started)
    Template((saved, code, action))
}

pub replay<S: Scope> : (Template<S>, Bool) -> (Template<S>, Int) ! {Raw.Read<S>} state {S: Live -> Live}
replay (saved, reply) = match saved {
    Template(fields) => {
        let (ready, code, action) = fields
        let (next, answer) = code((ready, reply))
        (Template((next, code, action)), answer)
    }
}

pub settle<S: Scope> : Template<S> -> F.Address ! {Raw.Read<S>, Raw.FinishTicket<S>, Raw.Release<S>} state {S: Live -> Closed}
settle saved = match saved {
    Template(fields) => {
        let (ready, code, action) = fields
        let (ready, snapshot) = R.settle(R.arm((ready, action)))
        let ready = R.finish_ticket(ready)
        let closed = R.close(ready)
        snapshot
    }
}
