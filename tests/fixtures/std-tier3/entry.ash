import @std.core.option (Option, None, Some)
import @std.core.result (Result, Err, Ok)
import @std.bytes.builder as BB
import @std.parse.cursor as Cur
import @std.codec.binary as Bin
import @std.codec.json as Json
import @std.crypto.sha256 as Sha

main : Unit -> (Int, String, String, String, String)
main () = {
    let b0 = Bin.write_u32_le((BB.empty(()), 305419896))
    let b1 = Bin.write_string_prefixed((b0, "ash-core"))
    let encoded = BB.to_bytes(b1)
    let (num, tag) = match Bin.read_u32_le(Cur.from_bytes_cursor(encoded)) {
        None => (0, "")
        Some((n, c1)) => match Bin.read_string_prefixed(c1) {
            None => (n, "")
            Some((s, _)) => (n, s)
        }
    }

    let raw_json = "{\"ok\": true, \"nums\": [1, -2, 3], \"msg\": \"hi\\nash\"}"
    let roundtrip = match Json.parse(raw_json) {
        Err(_) => "err"
        Ok(val) => Json.stringify(val)
    }

    let h_empty = Sha.sha256_string_hex("")
    let h_abc = Sha.sha256_string_hex("abc")

    (num, tag, roundtrip, h_empty, h_abc)
}
