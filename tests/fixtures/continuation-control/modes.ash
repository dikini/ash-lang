pub linear type Ticket = Ticket(Int)
pub affine type Optional = Optional(Int)
pub type Host = Host

pub consume : Ticket -> Int
consume ticket = match ticket {
    Ticket(value) => value
}

pub consume_optional : Optional -> Int
consume_optional optional = match optional {
    Optional(value) => value
}

pub interface Once<H> {
    once : (H, linear (Bool -> Int)) -> Int
}

pub impl Once<Host> {
    once (host, next) = {
        let answer = next(true)
        answer + 100
    }
}

pub interface Maybe<H> {
    maybe : (H, Bool, affine (Bool -> Int)) -> Int
}

pub impl Maybe<Host> {
    maybe (host, enter, next) = match enter {
        true => {
            let answer = next(true)
            answer + 100
        }
        false => 7
    }
}

pub interface Replay<H> {
    replay : (H, Bool -> Int) -> Int
}

pub impl Replay<Host> {
    replay (host, next) = {
        let first = next(true)
        let second = next(false)
        first + second + 100
    }
}
