import @builtin.foreign as F
import scoped_native as Raw
import scoped_resource as R
import scoped_resource (complete, impl Complete)

main : Unit -> Int ! {Raw.Completed}
main () = {
    let snapshot = scope<S> {
        let (initial, first_view) : (R.Ready<S>, R.View<S>) = R.acquire(())
        let (owner, second_view) = R.allocate(initial)
        let replay : (R.Ready<S> -> (R.Ready<S>, F.Address) ! {Raw.Read<S>} state {S: Live -> Live}) @ {S} = fn(ready) {
            R.read((ready, first_view))
        }
        let (first, first_snapshot) = replay(owner)
        let (second, second_snapshot) = replay(first)

        let affine_view : affine R.View<S> = first_view
        let optional : affine (Unit -> affine R.View<S> state {S: Live -> Live}) @ {S} = fn(()) {
            affine_view
        }

        let action : linear (R.Ready<S> -> (R.Ready<S>, F.Address) ! {Raw.Read<S>} state {S: Live -> Live}) @ {S} = fn(ready) {
            R.read((ready, second_view))
        }
        let pending = R.arm((second, action))
        let finish : linear (Unit -> F.Address ! {Raw.Read<S>, Raw.Release<S>} state {S: Live -> Closed}) @ {S} = fn(()) {
            complete(R.Host)(pending)
        }
        let snapshot = finish(())
        snapshot
    }
    match F.is_null(snapshot) {
        true => match R.completed(()) {
            true => 21
            false => 0
        }
        false => 0
    }
}
