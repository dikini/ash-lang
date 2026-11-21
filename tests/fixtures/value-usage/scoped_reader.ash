import @builtin.foreign as F
import scoped_native as Raw
import scoped_resource as R

pub opaque type Installation<I: Scope> = Installation((R.View<I>, Int))

pub install<I: Scope> : (R.View<I>, Int) -> Installation<I> state {I: Live -> Live}
install fields = Installation(fields)

interface ReadWith<H, I: Scope> {
    read_with<S: Scope> : (
        H, R.Ready<I>, R.Ready<S>, R.View<S>
    ) -> (R.Ready<I>, R.Ready<S>, Int) ! {Raw.Read<I>, Raw.Read<S>} state {I: Live -> Live, S: Live -> Live}
}

impl<I: Scope> ReadWith<Installation<I>, I> {
    read_with (Installation((installed_view, tag)), service_owner, backing_owner, view) = {
        let (service_owner, installed_read) = R.read((service_owner, installed_view))
        let (backing_owner, backing_read) = R.read((backing_owner, view))
        let answer = match (F.is_null(installed_read), F.is_null(backing_read)) {
            (true, true) => tag
            _ => 0
        }
        (service_owner, backing_owner, answer)
    }
}

pub reader<S: Scope, I: Scope> : R.View<S> -> (
    ((Installation<I>, R.Ready<I>, R.Ready<S>) ->
    (R.Ready<I>, R.Ready<S>, Int) ! {Raw.Read<I>, Raw.Read<S>}
    state {I: Live -> Live, S: Live -> Live}) @ {S}
) state {S: Live -> Live}
reader view = fn((installation, service_owner, backing_owner)) {
    read_with((installation, service_owner, backing_owner, view))
}

pub retained_reader<S: Scope, I: Scope> : (R.View<S>, Installation<I>) -> (
    ((R.Ready<I>, R.Ready<S>) ->
    (R.Ready<I>, R.Ready<S>, Int) ! {Raw.Read<I>, Raw.Read<S>}
    state {I: Live -> Live, S: Live -> Live}) @ {S, I}
) state {S: Live -> Live, I: Live -> Live}
retained_reader (view, installation) = fn((service_owner, backing_owner)) {
    read_with((installation, service_owner, backing_owner, view))
}
