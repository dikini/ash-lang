import scoped_native as Raw
import scoped_resource as R
import scoped_reader as Readers

main : Unit -> (Int, Int, Int, Bool) ! {Raw.Completed}
main () = {
    let answers = scope<S> {
        let (backing_owner, first_view) : (R.Ready<S>, R.View<S>) = R.acquire(())
        let (backing_owner, second_view) = R.allocate(backing_owner)
        let (backing_owner, answers) = scope<I> {
            let (service_owner, first_service_view) : (R.Ready<I>, R.View<I>) = R.acquire(())
            let (service_owner, second_service_view) = R.allocate(service_owner)
            let (invoke, retained, first_installation, second_installation) = {
                let first_installation = Readers.install((first_service_view, 10 + 1))
                let second_installation = Readers.install((second_service_view, 22))
                (
                    Readers.reader(first_view),
                    Readers.retained_reader((second_view, first_installation)),
                    first_installation,
                    second_installation
                )
            }
            let (service_owner, backing_owner, first) = invoke((first_installation, service_owner, backing_owner))
            let (service_owner, backing_owner, second) = invoke((second_installation, service_owner, backing_owner))
            let (service_owner, backing_owner, captured) = retained((service_owner, backing_owner))
            let closed = R.close(service_owner)
            let still_movable = invoke
            (backing_owner, (first, second, captured))
        }
        let still_backed = first_view
        let closed = R.close(backing_owner)
        answers
    }
    let (first, second, captured) = answers
    (first, second, captured, R.completed(()))
}
