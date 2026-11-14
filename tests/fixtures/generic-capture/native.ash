import @builtin.foreign as F

pub foreign linear type Authority<S: Scope> : F.Address @ {S}
pub foreign type View<S: Scope> : F.Address @ {S}

pub foreign library CoroutineNative {
    profile "x86_64-unknown-linux-gnu"
    symbol Acquire<S: Scope> : Unit -> (Authority<S>, View<S>) state {S: Unissued -> Live} {
        name "ash_coroutine_acquire"
        callable acquire
    }
    symbol Allocate<S: Scope> : Authority<S> -> (Authority<S>, View<S>) state {S: Live -> Live} {
        name "ash_coroutine_allocate"
        callable allocate
    }
    symbol Read<S: Scope> : (Authority<S>, View<S>) -> (Authority<S>, F.Address) state {S: Live -> Live} {
        name "ash_coroutine_read"
        callable read
    }
    symbol Yield<S: Scope> : Authority<S> -> Authority<S> state {S: Live -> Live} {
        name "ash_coroutine_yield"
        callable yielded
    }
    symbol Done<S: Scope> : Authority<S> -> Authority<S> state {S: Live -> Live} {
        name "ash_coroutine_done"
        callable done
    }
    symbol Release<S: Scope> : Authority<S> -> Unit state {S: Live -> Closed} {
        name "ash_coroutine_release"
        callable release
    }
    symbol Completed : Unit -> F.Address {
        name "ash_coroutine_completed"
        callable completed
    }
}
