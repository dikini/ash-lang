import @builtin.foreign as F
import scoped_native as Raw

pub opaque type Access<S: Scope> = Access(Raw.View<S>)
pub opaque type ReadAccess<S: Scope> = ReadAccess(Raw.View<S>)
pub opaque type WriteAccess<S: Scope> = WriteAccess(Raw.View<S>)

pub access<S: Scope> : Raw.View<S> -> Access<S> state {S: Live -> Live}
access view = Access(view)

pub split<S: Scope> : Access<S> -> (ReadAccess<S>, WriteAccess<S>) state {S: Live -> Live}
split (Access(view)) = (ReadAccess(view), WriteAccess(view))

observe<S: Scope> : (Raw.Authority<S>, Raw.View<S>) -> (Raw.Authority<S>, Int) ! {Raw.ReadFlag<S>} state {S: Live -> Live}
observe (owner, view) = {
    let (owner, flag) = Raw.read_flag((owner, view))
    let value = match F.is_null(flag) {
        true => 10
        false => 10 + 1
    }
    (owner, value)
}

pub read<S: Scope> : (Raw.Authority<S>, ReadAccess<S>) -> (Raw.Authority<S>, Int) ! {Raw.ReadFlag<S>} state {S: Live -> Live}
read (owner, ReadAccess(view)) = observe((owner, view))

pub set<S: Scope> : (Raw.Authority<S>, WriteAccess<S>) -> Raw.Authority<S> ! {Raw.SetFlag<S>} state {S: Live -> Live}
set (owner, WriteAccess(view)) = Raw.set_flag((owner, view))

pub delayed<S: Scope> : ReadAccess<S> -> ((Raw.Authority<S> -> (Raw.Authority<S>, Int) ! {Raw.ReadFlag<S>} state {S: Live -> Live}) @ {S}) state {S: Live -> Live}
delayed (ReadAccess(view)) = fn(owner) {
    observe((owner, view))
}

pub snapshot<S: Scope> : (Raw.Authority<S>, Access<S>) -> (Raw.Authority<S>, Unit -> Int) ! {Raw.ReadFlag<S>} state {S: Live -> Live}
snapshot (owner, Access(view)) = {
    let (owner, value) = observe((owner, view))
    let saved : Unit -> Int = fn(()) {
        value
    }
    (owner, saved)
}
