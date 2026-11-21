import @builtin.foreign as F
import scoped_native as Raw
import scoped_resource as R
import scoped_resource (impl Complete)
import owned as C
import owned (enter, close, impl Control)

type Search = Found(Int)
    | Continue(Bool)

search : Int -> Search
search seen = match seen == 20 {
    true => Found(seen)
    false => Continue(true)
}

run<S: Scope> : (C.Template<S>, Search) -> (Int, F.Address) ! {Raw.Read<S>, Raw.FinishTicket<S>, Raw.Release<S>} state {S: Live -> Closed}
run (saved, decision) = match decision {
    Continue(reply) => {
        let replay = scope<T> {
            let selected : (C.Template<S>, Bool) -> (C.Template<S>, Int) ! {Raw.Read<S>} state {S: Live -> Live} = enter(C.Host)
            selected
        }
        let (second, first_answer) = replay((saved, reply))
        let (third, second_answer) = replay((second, false))
        let snapshot = close(C.Host)(third)
        (first_answer + second_answer, snapshot)
    }
    Found(answer) => {
        let snapshot = close(C.Host)(saved)
        (answer, snapshot)
    }
}

main : Unit -> (Int, Int, Bool) ! {Raw.Completed}
main () = {
    let first = scope<S> {
        let saved : C.Template<S> = C.start(())
        let (answer, snapshot) = run((saved, search(0)))
        match F.is_null(snapshot) {
            true => answer
            false => 0
        }
    }
    let pruned = scope<T> {
        let saved : C.Template<T> = C.start(())
        let (answer, snapshot) = run((saved, search(20)))
        match F.is_null(snapshot) {
            true => answer
            false => 0
        }
    }
    (first, pruned, R.completed(()))
}
