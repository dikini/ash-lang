xor : (Bool, Bool) -> Bool
xor (left, right) = match left {
    false => right
    true => match right {
        false => true
        true => false
    }
}

interface IAnswer<H, A> {
    ask : (H, Bool, Bool -> A) -> A
}

effect Answer handler<H, A> uses IAnswer<H, A>

impl IAnswer<Bool, Bool> {
    ask (accept, payload, next) = match accept {
        true => next payload
        false => false
    }
}

finish : Bool -> Bool
finish value = value

run : Bool -> ((Bool, Bool -> Bool) -> Bool) -> Bool
run accept body = body (accept, finish)

masked : (Bool, Bool) -> Bool ! {Answer}
using (Answer : Bool) answering Bool
masked (payload, mask) = {
    let reply = perform Answer.ask (payload)
    xor (reply, mask)
}

pub dispatch : (Bool, Bool, Bool) -> Bool
dispatch (accept, payload, mask) = handle (Answer) using (run accept) {
    masked (payload, mask)
}

effect Other handler<H, A> uses IAnswer<H, A>

run_cont : Bool -> (Bool -> Bool) -> ((Bool, Bool -> Bool) -> Bool) -> Bool
run_cont accept next body = body (accept, next)

forwarded : Unit -> Bool
forwarded () = handle (Answer) using (run true) {
    handle (Other) using continuation (run_cont false) {
        let reply = perform Answer.ask (true)
        match reply {
            true => true
            false => perform Other.ask (true)
        }
    }
}

main : Unit -> Bool
main () = match (dispatch (true, false, true), dispatch (false, false, true), forwarded ()) {
    (true, false, true) => true
    _ => false
}
