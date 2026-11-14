import @builtin.foreign as F
import @builtin.bytes as B
import @builtin.string as T
import native as Raw

is_present : F.Address -> Bool
is_present address = match F.is_null address {
    true => false
    false => true
}

main : Unit -> (Bool, Bool, Bool, Bool, Bool, Bool, Bool, Unit, Bool) ! {Raw.Make, Raw.Fail, Raw.Echo, Raw.Pair, Raw.Release, Raw.EchoBytes}
main () = {
    let address = Raw.make ()
    let nonnull = is_present address
    let echoed = Raw.echo address
    let bytes = T.to_utf8 "abc"
    let before = B.equal (bytes, T.to_utf8 "abc")
    let paired = Raw.pair (address, bytes)
    let first = Raw.echo_bytes bytes
    let second = Raw.echo_bytes bytes
    let after = B.equal (bytes, T.to_utf8 "abc")
    let released = Raw.release address
    let failed = Raw.fail ()
    (nonnull, F.equal (address, echoed), F.equal (address, paired), before, is_present first, F.equal (first, second), after, released, F.is_null failed)
}
