import @builtin.foreign as F
import scoped_native as Raw
import scoped_resource as R
import coroutine as C
import recall as Recall
import coroutine (enter, impl Control)

read<S: Scope> : (R.Ready<S>, R.View<S>, Bool) -> (R.Ready<S>, Int) ! {Raw.Read<S>} state {S: Live -> Live}
read (owner, view, reply) = {
    let (next, snapshot) = R.read((owner, view))
    let answer = match reply {
        true => 11
        false => 20
    }
    (next, answer)
}

read_aggregate<S: Scope> : (R.Ready<S>, (R.View<S>, Int), Bool) -> (R.Ready<S>, Int) ! {Raw.Read<S>} state {S: Live -> Live}
read_aggregate (owner, (view, offset), reply) = {
    let (next, answer) = read((owner, view, reply))
    (next, answer + offset)
}

main : Unit -> (Int, Int, Int, Int, Bool) ! {Raw.Completed}
main () = {
    let answers = scope<S> {
        let (parent, parent_view) : (C.Carrier<S>, R.View<S>) = C.start(())
        let parent_recall = Recall.remember((parent_view, 0))
        let (first_parent_view, first_marker) = parent_recall(true)
        let (parent_view, second_marker) = parent_recall(false)
        let parent = C.attach((parent, parent_view, read))
        scope<T> {
            let (child, child_view) : (C.Carrier<T>, R.View<T>) = C.start(())
            let child_recall = Recall.remember(((child_view, 7), 0))
            let (child_value, child_marker) = child_recall(true)
            let child = C.attach((child, child_value, read_aggregate))
            let (parent, first) = enter(C.Host)((parent, false))
            let (child, second) = enter(C.Host)((child, true))
            let (child, child_answer) = enter(C.Host)((child, false))
            let (child_value, child_packet) = C.finish(child)
            let inert_child = child_value
            let child_snapshot = C.close(child_packet)
            let (parent, parent_answer) = enter(C.Host)((parent, child_answer == 160))
            let (parent_value, parent_packet) = C.finish(parent)
            let inert_parent = parent_value
            let parent_snapshot = C.close(parent_packet)
            (first, second, child_answer, parent_answer)
        }
    }
    let (first, second, child, parent) = answers
    (first, second, child, parent, R.completed(()))
}

