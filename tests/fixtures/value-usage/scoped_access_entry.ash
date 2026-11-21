import scoped_native as Raw
import scoped_resource as R
import scoped_access as A

main : Unit -> (Int, Int, Int, Bool) ! {Raw.Completed}
main () = {
    let (saved, newer, sibling) = scope<S> {
        let (owner, first) : (Raw.Authority<S>, Raw.View<S>) = Raw.acquire(())
        let (owner, second) = Raw.allocate(owner)
        let combined = A.access(first)
        let (read_only, write_only) = A.split(combined)
        let (owner, saved) = A.snapshot((owner, combined))
        let later = scope<Y> {
            let reader = A.delayed(read_only)
            reader
        }
        let owner = A.set((owner, write_only))
        let (owner, newer) = later(owner)
        let (sibling_read, sibling_write) = A.split(A.access(second))
        let (owner, sibling) = A.read((owner, sibling_read))
        let closed = Raw.release(owner)
        (saved, newer, sibling)
    }
    (saved(()), newer, sibling, R.completed(()))
}
