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

dispatch : (Bool, Bool, Bool) -> Bool
dispatch (accept, payload, mask) = handle (Answer) using (run accept) {
    masked (payload, mask)
}
