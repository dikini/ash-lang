no prelude
pub opaque type Packet = Packet((Int, (Unit -> Int) @ {}))
pub make : (Int, Int) -> Packet
make (saved, extra) = {
    let action : (Unit -> Int) @ {} = fn(()) {
        saved
    }
    Packet((extra, action))
}
pub read : Packet -> (Int, Int)
read (Packet((sum, action))) = (sum, action(()))
