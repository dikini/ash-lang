import @builtin.foreign as F

pub foreign linear type Authority<S: Scope> : F.Address @ {S}
pub foreign type View<S: Scope> : F.Address @ {S}

pub foreign library ScopedNative {
    profile "x86_64-unknown-linux-gnu"
    symbol Acquire<S: Scope> : Unit -> (Authority<S>, View<S>) state {S: Unissued -> Live} {
        name "ash_scope_acquire"
        callable acquire
    }
    symbol Allocate<S: Scope> : Authority<S> -> (Authority<S>, View<S>) state {S: Live -> Live} {
        name "ash_scope_allocate"
        callable allocate
    }
    symbol Read<S: Scope> : (Authority<S>, View<S>) -> (Authority<S>, F.Address) state {S: Live -> Live} {
        name "ash_scope_read"
        callable read
    }
    symbol ReadFlag<S: Scope> : (Authority<S>, View<S>) -> (Authority<S>, F.Address) state {S: Live -> Live} {
        name "ash_scope_read_flag"
        callable read_flag
    }
    symbol SetFlag<S: Scope> : (Authority<S>, View<S>) -> Authority<S> state {S: Live -> Live} {
        name "ash_scope_set_flag"
        callable set_flag
    }
    symbol Release<S: Scope> : Authority<S> -> Unit state {S: Live -> Closed} {
        name "ash_scope_release"
        callable release
    }
    symbol Completed : Unit -> F.Address {
        name "ash_scope_completed"
        callable completed
    }
}
