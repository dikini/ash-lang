import @builtin.bytes as B
import @builtin.string as S

main : Unit -> (Int, Bool, Int)
main () = match B.append_byte (S.to_utf8 "é", 33) {
    B.BytesAppended(bytes) => match (S.from_utf8 bytes, B.at (bytes, 1)) {
        (S.Decoded(text), B.ByteAt(second)) => (B.length bytes, S.equal (text, "é!"), second)
        _ => (0, false, 0)
    }
    _ => (0, false, 0)
}
