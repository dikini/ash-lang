import pure_coroutine as C

last : (C.Step, Bool, Int, Int) -> (Int, Int, Int)
last (step, reply, first_suffix, trace) = match step {
    C.Done(answer) => (answer, first_suffix, trace)
    C.Yield((value, next)) => {
        let (successor, suffix, events) = next((reply, trace))
        let (answer, final_trace) = C.drain((successor, events))
        (answer, first_suffix * 1000 + suffix, final_trace)
    }
}

drive : (C.Step, Bool, Bool) -> (Int, Int, Int)
drive (step, first_reply, last_reply) = {
    let (successor, suffix, trace) = C.advance((step, first_reply, 0))
    last((successor, last_reply, suffix, trace))
}

interleave : Unit -> ((Int, Int), (Int, Int), Int)
interleave () = {
    let parent = C.start(10)
    let child = C.start(20)
    let (parent_second, parent_first_suffix, first_trace) = C.advance((parent, true, 0))
    let (child_second, child_first_suffix, second_trace) = C.advance((child, true, first_trace))
    let (child_done, child_last_suffix, third_trace) = C.advance((child_second, false, second_trace))
    let (child_answer, fourth_trace) = C.drain((child_done, third_trace))
    let (parent_done, parent_last_suffix, fifth_trace) = C.advance((parent_second, true, fourth_trace))
    let (parent_answer, final_trace) = C.drain((parent_done, fifth_trace))
    ((parent_answer, child_answer), (parent_first_suffix * 1000 + parent_last_suffix, child_first_suffix * 1000 + child_last_suffix), final_trace)
}

main : Unit -> ((Int, Int, Int), (Int, Int, Int), (Int, Int, Int), (Int, Int, Int), ((Int, Int), (Int, Int), Int))
main () = (
    drive((C.start(10), true, true)),
    drive((C.start(10), true, false)),
    drive((C.start(10), false, true)),
    drive((C.start_parent(10), true, false)),
    interleave(())
)
