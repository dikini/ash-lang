import @builtin.foreign as F
import scoped_native as Raw
import scoped_resource as R
import recall as Recall
import scoped_resource (complete, impl Complete)

pub opaque linear type Carrier<S: Scope> = Carrier((
    R.Ready<S>,
    linear (R.Ready<S> -> (R.Ready<S>, F.Address) ! {Raw.Read<S>} state {S: Live -> Live}) @ {S}
))
pub opaque linear type Settlement<S: Scope> = Settlement(Carrier<S>)
pub opaque linear type Coroutine<S: Scope, A> = Coroutine((
    Carrier<S>, A,
    (R.Ready<S>, A, Bool) -> (R.Ready<S>, Int) ! {Raw.Read<S>} state {S: Live -> Live},
    Int
))

pub type Host = Host
pub interface Control<H> {
    enter<S: Scope, A> : H -> ((Coroutine<S, A>, Bool) -> (Coroutine<S, A>, Int) ! {Raw.Read<S>, Raw.Yield<S>, Raw.Done<S>} state {S: Live -> Live})
}
pub impl Control<Host> {
    enter host = fn(pair) {
        let (next, answer) = advance(pair)
        (next, answer + 100)
    }
}

pub start<S: Scope> : Unit -> (Carrier<S>, R.View<S>) ! {Raw.Acquire<S>, Raw.Allocate<S>, Raw.Read<S>, Raw.Yield<S>} state {S: Unissued -> Live}
start () = {
    let (initial, first_view) : (R.Ready<S>, R.View<S>) = R.acquire(())
    let (owner, second_view) = R.allocate(initial)
    let (started, prefix) = R.read((owner, first_view))
    let action : linear (R.Ready<S> -> (R.Ready<S>, F.Address) ! {Raw.Read<S>} state {S: Live -> Live}) @ {S} = fn(ready) {
        R.read((ready, second_view))
    }
    let saved = R.yielded(started)
    (Carrier((saved, action)), first_view)
}

pub attach<S: Scope, A> : (Carrier<S>, A,
    (R.Ready<S>, A, Bool) -> (R.Ready<S>, Int) ! {Raw.Read<S>} state {S: Live -> Live}) -> Coroutine<S, A> state {S: Live -> Live}
attach (carrier, value, code) = Coroutine((carrier, value, code, 0))

pub advance<S: Scope, A> : (Coroutine<S, A>, Bool) -> (Coroutine<S, A>, Int) ! {Raw.Read<S>, Raw.Yield<S>, Raw.Done<S>} state {S: Live -> Live}
advance (saved, reply) = match saved {
    Coroutine((Carrier((ready, action)), value, code, stage)) => {
        let recall = Recall.remember((value, stage))
        let (inert, first) = recall(true)
        let (data, second) = recall(reply)
        let (next, answer) = code((ready, data, reply))
        match stage == 0 {
            true => {
                let yielded = R.yielded(next)
                (Coroutine((Carrier((yielded, action)), data, code, stage + 1)), first + second + answer)
            }
            false => {
                let terminal = R.done(next)
                (Coroutine((Carrier((terminal, action)), data, code, stage + 1)), first + second + answer)
            }
        }
    }
}

pub finish<S: Scope, A> : Coroutine<S, A> -> (A, Settlement<S>) state {S: Live -> Live}
finish saved = match saved {
    Coroutine((carrier, value, code, stage)) => (value, Settlement(carrier))
}

pub close<S: Scope> : Settlement<S> -> F.Address ! {Raw.Read<S>, Raw.Release<S>} state {S: Live -> Closed}
close saved = match saved {
    Settlement(Carrier((ready, action))) => complete(R.Host)(R.arm((ready, action)))
}
