import @builtin.foreign as F
import @builtin.bytes as B
import native as Raw

pub normal : Unit -> Bool ! {Raw.Make, Raw.Echo, Raw.Release}
normal () = {
    let address = Raw.make ()
    match F.is_null address {
        true => false
        false => {
            let same = F.equal (address, Raw.echo address)
            let _ = Raw.release address
            same
        }
    }
}

pub null_path : Unit -> Bool ! {Raw.Fail}
null_path () = F.is_null (Raw.fail ())

pub echo_bytes : Bytes -> F.Address ! {Raw.EchoBytes}
echo_bytes bytes = match B.length bytes == 3 {
    true => Raw.echo_bytes bytes
    false => F.null ()
}
