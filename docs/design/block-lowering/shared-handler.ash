xor : (Bool, Bool) -> Bool
xor (left, right) = match left {
    false => right
    true => match right {
        false => true
        true => false
    }
}

interface IAnswer<H, A> {
    ask : (H, (Bool, Bool), Bool -> A) -> A
}

effect Answer handler<H, A> uses IAnswer<H, A>

impl IAnswer<Bool, Bool> {
    ask (accept, (payload, flip), next) = match accept {
        true => next (xor (payload, flip))
        false => false
    }
}

finish : Bool -> Bool
finish value = value

run : Bool -> ((Bool, Bool -> Bool) -> Bool) -> Bool
run accept body = body (accept, finish)

and_bool : (Bool, Bool) -> Bool
and_bool (left, right) = match left {
    false => false
    true => right
}

request : (Bool, Bool) -> Bool ! {Answer}
using (Answer : Bool) answering Bool
request (payload, flip) = perform Answer.ask ((payload, flip))

dispatch_xor : (Bool, Bool, Bool, Bool) -> Bool
dispatch_xor (accept, payload, flip, mask) = handle (Answer) using (run accept) {
    let reply = request (payload, flip)
    xor (reply, mask)
}

dispatch_and : (Bool, Bool, Bool, Bool) -> Bool
dispatch_and (accept, payload, flip, mask) = handle (Answer) using (run accept) {
    let reply = request (payload, flip)
    and_bool (reply, mask)
}
