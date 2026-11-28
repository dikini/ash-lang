import @builtin.foreign as F

pub foreign linear type Owner<S: Scope> : F.Address @ {S}
pub foreign type View<S: Scope> : F.Address @ {S}

pub foreign library Resource {
    profile "x86_64-unknown-linux-gnu"
    symbol Acquire<S: Scope> : Unit -> (Owner<S>, View<S>) state {S: Unissued -> Live} {
        name "dn0072_acquire"
        callable acquire
    }
    symbol Read<S: Scope> : (Owner<S>, View<S>) -> (Owner<S>, F.Address) state {S: Live -> Live} {
        name "dn0072_read"
        callable read
    }
    symbol Release<S: Scope> : Owner<S> -> Unit state {S: Live -> Closed} {
        name "dn0072_release"
        callable release
    }
}
