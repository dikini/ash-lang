import scoped_native as Raw
import scoped_access as A

interface ReadAt<H, B: Scope> {
    selected : (H, Raw.Authority<B>, A.ReadAccess<B>) -> (Raw.Authority<B>, Int) ! {Raw.ReadFlag<B>} state {B: Live -> Live}
}

main : Unit -> Int
main () = scope<S> {
    newtype Key = Key(Unit)
    let (outer, outer_view) : (Raw.Authority<S>, Raw.View<S>) = Raw.acquire(())
    let (outer_read, outer_write) = A.split(A.access(outer_view))
    let chosen = scope<Y> {
        let (young, young_view) : (Raw.Authority<Y>, Raw.View<Y>) = Raw.acquire(())
        let (young_read, young_write) = A.split(A.access(young_view))
        with ReadAt<Key, S> {
            selected (key, owner, view) = A.read((owner, view))
        }
        let method : ((Key, Raw.Authority<S>, A.ReadAccess<S>) -> (Raw.Authority<S>, Int) ! {Raw.ReadFlag<S>} state {S: Live -> Live}) = selected
        let closed = Raw.release(young)
        method
    }
    let (outer, value) = chosen((Key(()), outer, outer_read))
    let closed = Raw.release(outer)
    value
}
