//! Chunked O(1)-append byte builder (`BytesBuilder`) with linear materialization via `to_bytes`.

import @builtin.bytes as B
import @builtin.integer as I
import @std.core.ord (Ordering, Lt, compare_int)
import slice (ByteSlice, length)

/// Tree-structured byte rope supporting O(1) appends before materialization.
pub type BytesBuilder =
    Empty
    | OneByte(Int)
    | Chunk(Bytes)
    | Slice(ByteSlice)
    | Concat(BytesBuilder, BytesBuilder)

/// Creates an empty byte builder.
pub empty : Unit -> BytesBuilder
empty () = Empty

/// Returns `true` if the builder contains zero bytes.
pub is_empty : BytesBuilder -> Bool
is_empty Empty = true
is_empty (OneByte(_)) = false
is_empty (Chunk(data)) = I.equal((B.length(data), 0))
is_empty (Slice(s)) = I.equal((length(s), 0))
is_empty (Concat(left, right)) = match is_empty(left) {
    true => is_empty(right)
    false => false
}

/// Returns the total byte length of the builder.
pub byte_length : BytesBuilder -> Int
byte_length Empty = 0
byte_length (OneByte(_)) = 1
byte_length (Chunk(data)) = B.length(data)
byte_length (Slice(s)) = length(s)
byte_length (Concat(left, right)) = I.add((byte_length(left), byte_length(right)))

/// Concatenates two byte builders in O(1) time.
pub append : (BytesBuilder, BytesBuilder) -> BytesBuilder
append (Empty, right) = right
append (left, Empty) = left
append (left, right) = Concat(left, right)

/// Appends a single byte value (0..255) to the builder.
pub push_byte : (BytesBuilder, Int) -> BytesBuilder
push_byte (builder, byte) = append((builder, OneByte(byte)))

/// Appends a `Bytes` chunk to the builder (no-op if empty).
pub push_bytes : (BytesBuilder, Bytes) -> BytesBuilder
push_bytes (builder, data) = match I.equal((B.length(data), 0)) {
    true => builder
    false => append((builder, Chunk(data)))
}

/// Appends a `ByteSlice` to the builder (no-op if empty).
pub push_slice : (BytesBuilder, ByteSlice) -> BytesBuilder
push_slice (builder, s) = match I.equal((length(s), 0)) {
    true => builder
    false => append((builder, Slice(s)))
}

append_range : (Bytes, Int, Int, Bytes) -> Bytes
append_range (src, pos, end, acc) = match compare_int((pos, end)) {
    Lt => match B.at((src, pos)) {
        B.ByteAt(byte) => match B.append_byte((acc, byte)) {
            B.BytesAppended(next) => append_range((src, I.add((pos, 1)), end, next))
            B.InvalidByte => acc
        }
        B.InvalidIndex => acc
    }
    _ => acc
}

write_into : (BytesBuilder, Bytes) -> Bytes
write_into (Empty, acc) = acc
write_into (OneByte(byte), acc) = match B.append_byte((acc, byte)) {
    B.BytesAppended(next) => next
    B.InvalidByte => acc
}
write_into (Chunk(data), acc) = append_range((data, 0, B.length(data), acc))
write_into (Slice(ByteSlice(data, start, len)), acc) = append_range((data, start, I.add((start, len)), acc))
write_into (Concat(left, right), acc) = write_into((right, write_into((left, acc))))

/// Materializes the builder into a single contiguous `Bytes` buffer.
pub to_bytes : BytesBuilder -> Bytes
to_bytes builder = write_into((builder, B.empty(())))
