pub linear type Ticket = Ticket(Int)
pub linear type Step = Done(Int)
    | Yield((Int, linear ((Bool, Int) -> (Step, Int, Int))))

pub type Host = Host
pub interface Suspend<H> {
    emit : (H, Int, linear ((Bool, Int) -> (Step, Int, Int))) -> Step
}

pub impl Suspend<Host> {
    emit (host, value, next) = {
        let entry : linear ((Bool, Int) -> (Step, Int, Int)) = fn(pair) {
            let (reply, trace) = pair
            let (successor, answer, events) = next((reply, trace * 100 + value))
            (successor, answer + 100, events * 100 + 99)
        }
        Yield((value, entry))
    }
}

consume : Ticket -> Int
consume ticket = match ticket {
    Ticket(value) => value
}

pub start : Int -> Step
start base = {
    let ticket = Ticket(base)
    let first : linear ((Bool, Int) -> (Step, Int, Int)) = fn(pair) {
        let (reply, trace) = pair
        match reply {
            true => {
                let second : linear ((Bool, Int) -> (Step, Int, Int)) = fn(pair) {
                    let (last, events) = pair
                    let owned = consume(ticket)
                    match last {
                        true => (Done(owned + 1), 1, events)
                        false => (Done(owned + 2), 2, events)
                    }
                }
                (emit((Host, base + 1, second)), 1, trace)
            }
            false => (Done(consume(ticket) + 40), 4, trace)
        }
    }
    emit((Host, base, first))
}

pub advance : (Step, Bool, Int) -> (Step, Int, Int)
advance (step, reply, trace) = match step {
    Done(answer) => (Done(answer), 0, trace)
    Yield((value, next)) => next((reply, trace))
}

pub drain : (Step, Int) -> (Int, Int)
drain (step, trace) = match step {
    Done(answer) => (answer, trace)
    Yield((value, next)) => {
        let (successor, suffix, events) = next((false, trace))
        drain((successor, events))
    }
}

pub start_parent : Int -> Step
start_parent base = {
    let ticket = Ticket(base)
    let after_child : linear ((Bool, Int) -> (Step, Int, Int)) = fn(pair) {
        let (reply, trace) = pair
        let child = start(20)
        let (child_second, first_suffix, first_trace) = advance((child, true, trace))
        let (child_done, second_suffix, second_trace) = advance((child_second, reply, first_trace))
        let (child_answer, events) = drain((child_done, second_trace))
        let parent_answer = consume(ticket) + child_answer + 1000
        (Done(parent_answer), first_suffix * 1000 + second_suffix, events)
    }
    emit((Host, base, after_child))
}
