pub opaque linear type K = K(Bool -> Int)
pub type Host = Host
pub interface Step<H> {
    enter : (H, K, Bool) -> (K, Int)
}
pub impl Step<Host> {
    enter (host, state, reply) = {
        let (next, answer) = entry(state, reply)
        (next, answer + 1)
    }
}
entry : (K, Bool) -> (K, Int)
entry (state, reply) = match state {
    K(callback) => (K(callback), callback(reply))
}
pub start : Unit -> K
start () = K(fn(reply) {
    match reply {
        true => 9
        false => 10
    }
})
pub settle : K -> Unit
settle state = match state {
    K(callback) => ()
}
