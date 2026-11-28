import @builtin.foreign as F
import interface_effects (dispatch)
import scoped_native as Raw

main : Unit -> Bool
main () = scope<S> {
    let (owner, view) : (Raw.Owner<S>, Raw.View<S>) = Raw.acquire(())
    let (owner, reply) = Raw.read((owner, view))
    let handled = match F.is_null(reply) {
        true => dispatch (false, false, true)
        false => dispatch (true, true, false)
    }
    let _ = Raw.release(owner)
    handled
}
