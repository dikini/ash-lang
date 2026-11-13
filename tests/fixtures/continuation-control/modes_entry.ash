import modes as C
import modes (once, maybe, replay, impl Once, impl Maybe, impl Replay)

main : Unit -> (Int, Int, Int, Int)
main () = {
    let ticket = C.Ticket(10)
    let once_next : linear (Bool -> Int) = fn(reply) {
        let value = C.consume(ticket)
        match reply {
            true => value + 1
            false => value + 10
        }
    }
    let once_answer = once((C.Host, once_next))

    let optional = C.Optional(20)
    let optional_next : affine (Bool -> Int) = fn(reply) {
        let value = C.consume_optional(optional)
        match reply {
            true => value + 1
            false => value + 10
        }
    }
    let optional_answer = maybe((C.Host, true, optional_next))

    let omitted = C.Optional(30)
    let omitted_next : affine (Bool -> Int) = fn(reply) {
        C.consume_optional(omitted)
    }
    let omitted_answer = maybe((C.Host, false, omitted_next))

    let bonus = 10
    let reusable_next : Bool -> Int = fn(reply) {
        match reply {
            true => bonus + 1
            false => bonus + 10
        }
    }
    let replay_answer = replay((C.Host, reusable_next))
    (once_answer, optional_answer, omitted_answer, replay_answer)
}
