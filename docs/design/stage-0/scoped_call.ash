import @builtin.foreign as F
import scoped_native as Raw

main : Unit -> Bool
main () = scope<S> {
    let (owner, view) : (Raw.Owner<S>, Raw.View<S>) = Raw.acquire(())
    let (owner, reply) = Raw.read((owner, view))
    let _ = Raw.release(owner)
    match F.is_null(reply) {
        true => false
        false => true
    }
}
