import @builtin.foreign as F
import scoped_native as Raw

type Marker = Visit

both : (Bool, Bool) -> Bool
both (first, second) = match first {
    true => second
    false => false
}

read : Unit -> Bool
read () = scope<S> {
    let (owner, view) : (Raw.Owner<S>, Raw.View<S>) = Raw.acquire(())
    let (owner, reply) = Raw.read((owner, view))
    let _ = Raw.release(owner)
    match F.is_null(reply) {
        true => false
        false => true
    }
}

main : Unit -> Bool
main () = both (read (), match Visit {
    Visit => true
})
