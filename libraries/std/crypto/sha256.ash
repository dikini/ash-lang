//! Pure Ash FIPS 180-4 SHA-256 implementation over `@builtin.machine` `U32` (`sha256_bytes`, `sha256_hex`, `sha256_string_hex`).

import @builtin.bytes as B
import @builtin.integer as I
import @builtin.machine as M
import @builtin.string as S
import @std.core.option (Option, None, Some, unwrap_or)
import @std.core.ord (Ordering, Lt, compare_int, sub_int)
import @std.bytes.builder as BB
import @std.data.int_map as IM

u32_word : Int -> M.U32
u32_word n = match M.u32_from_int(n) {
    M.U32Converted(v) => v
    M.U32OutOfRange => u32_word(0)
}

u32_div_int : (Int, Int) -> Int
u32_div_int (a, b) = match M.u32_div((u32_word(a), u32_word(b))) {
    M.U32Value(q) => M.u32_to_int(q)
    _ => 0
}

u32_rem_int : (Int, Int) -> Int
u32_rem_int (a, b) = match M.u32_rem((u32_word(a), u32_word(b))) {
    M.U32Value(r) => M.u32_to_int(r)
    _ => 0
}

add32 : (Int, Int) -> Int
add32 (a, b) = {
    let s = I.add((a, b))
    match compare_int((s, 4294967296)) {
        Lt => s
        _ => sub_int((s, 4294967296))
    }
}

add32_3 : (Int, Int, Int) -> Int
add32_3 (a, b, c) = add32((add32((a, b)), c))

add32_4 : (Int, Int, Int, Int) -> Int
add32_4 (a, b, c, d) = add32((add32((a, b)), add32((c, d))))

add32_5 : (Int, Int, Int, Int, Int) -> Int
add32_5 (a, b, c, d, e) = add32((add32_4((a, b, c, d)), e))

not32 : Int -> Int
not32 a = sub_int((4294967295, a))

rotr32 : (Int, Int, Int) -> Int
rotr32 (x, div_pow, mul_pow) = {
    let hi = u32_div_int((x, div_pow))
    let lo = u32_rem_int((x, div_pow))
    I.add((hi, I.mul((lo, mul_pow))))
}

and32_loop : (Int, Int, Int, Int) -> Int
and32_loop (a, b, bit, acc) = match (I.equal((a, 0)), I.equal((b, 0))) {
    (true, _) => acc
    (_, true) => acc
    _ => {
        let a_bit = u32_rem_int((a, 2))
        let b_bit = u32_rem_int((b, 2))
        let next_acc = match (I.equal((a_bit, 1)), I.equal((b_bit, 1))) {
            (true, true) => I.add((acc, bit))
            _ => acc
        }
        and32_loop((u32_div_int((a, 2)), u32_div_int((b, 2)), I.mul((bit, 2)), next_acc))
    }
}

and32 : (Int, Int) -> Int
and32 (a, b) = and32_loop((a, b, 1, 0))

xor32_loop : (Int, Int, Int, Int) -> Int
xor32_loop (a, b, bit, acc) = match (I.equal((a, 0)), I.equal((b, 0))) {
    (true, true) => acc
    _ => {
        let a_bit = u32_rem_int((a, 2))
        let b_bit = u32_rem_int((b, 2))
        let next_acc = match I.equal((a_bit, b_bit)) {
            true => acc
            false => I.add((acc, bit))
        }
        xor32_loop((u32_div_int((a, 2)), u32_div_int((b, 2)), I.mul((bit, 2)), next_acc))
    }
}

xor32 : (Int, Int) -> Int
xor32 (a, b) = xor32_loop((a, b, 1, 0))

xor32_3 : (Int, Int, Int) -> Int
xor32_3 (a, b, c) = xor32((xor32((a, b)), c))

ch32 : (Int, Int, Int) -> Int
ch32 (x, y, z) = xor32((and32((x, y)), and32((not32(x), z))))

maj32 : (Int, Int, Int) -> Int
maj32 (x, y, z) = xor32_3((and32((x, y)), and32((x, z)), and32((y, z))))

big_sigma0 : Int -> Int
big_sigma0 x = xor32_3((
    rotr32((x, 4, 1073741824)),
    rotr32((x, 8192, 524288)),
    rotr32((x, 4194304, 1024))
))

big_sigma1 : Int -> Int
big_sigma1 x = xor32_3((
    rotr32((x, 64, 67108864)),
    rotr32((x, 2048, 2097152)),
    rotr32((x, 33554432, 128))
))

small_sigma0 : Int -> Int
small_sigma0 x = xor32_3((
    rotr32((x, 128, 33554432)),
    rotr32((x, 262144, 16384)),
    u32_div_int((x, 8))
))

small_sigma1 : Int -> Int
small_sigma1 x = xor32_3((
    rotr32((x, 131072, 32768)),
    rotr32((x, 524288, 8192)),
    u32_div_int((x, 1024))
))

build_k_table : Unit -> IM.IntMap<Int>
build_k_table () = {
    let t0 = IM.empty(())
    let t1 = IM.insert((0, 1116352408, IM.insert((1, 1899447441, IM.insert((2, 3049323471, IM.insert((3, 3921009573, t0))))))))
    let t2 = IM.insert((4, 961987163, IM.insert((5, 1508970993, IM.insert((6, 2453635748, IM.insert((7, 2870763221, t1))))))))
    let t3 = IM.insert((8, 3624381080, IM.insert((9, 310598401, IM.insert((10, 607225278, IM.insert((11, 1426881987, t2))))))))
    let t4 = IM.insert((12, 1925078388, IM.insert((13, 2162078206, IM.insert((14, 2614888103, IM.insert((15, 3248222580, t3))))))))
    let t5 = IM.insert((16, 3835390401, IM.insert((17, 4022224774, IM.insert((18, 264347078, IM.insert((19, 604807628, t4))))))))
    let t6 = IM.insert((20, 770255983, IM.insert((21, 1249150122, IM.insert((22, 1555081692, IM.insert((23, 1996064986, t5))))))))
    let t7 = IM.insert((24, 2554220882, IM.insert((25, 2821834349, IM.insert((26, 2952996808, IM.insert((27, 3210313671, t6))))))))
    let t8 = IM.insert((28, 3336571891, IM.insert((29, 3584528711, IM.insert((30, 113926993, IM.insert((31, 338241895, t7))))))))
    let t9 = IM.insert((32, 666307205, IM.insert((33, 773529912, IM.insert((34, 1294757372, IM.insert((35, 1396182291, t8))))))))
    let t10 = IM.insert((36, 1695183700, IM.insert((37, 1986661051, IM.insert((38, 2177026350, IM.insert((39, 2456956037, t9))))))))
    let t11 = IM.insert((40, 2730485921, IM.insert((41, 2820302411, IM.insert((42, 3259730800, IM.insert((43, 3345764771, t10))))))))
    let t12 = IM.insert((44, 3516065817, IM.insert((45, 3600352804, IM.insert((46, 4094571909, IM.insert((47, 275423344, t11))))))))
    let t13 = IM.insert((48, 430227734, IM.insert((49, 506948616, IM.insert((50, 659060556, IM.insert((51, 883997877, t12))))))))
    let t14 = IM.insert((52, 958139571, IM.insert((53, 1322822218, IM.insert((54, 1537002063, IM.insert((55, 1747873779, t13))))))))
    let t15 = IM.insert((56, 1955562222, IM.insert((57, 2024104815, IM.insert((58, 2227730452, IM.insert((59, 2361852424, t14))))))))
    IM.insert((60, 2428436474, IM.insert((61, 2756734187, IM.insert((62, 3204031479, IM.insert((63, 3329325298, t15))))))))
}

read_byte : (Bytes, Int) -> Int
read_byte (data, idx) = match B.at((data, idx)) {
    B.ByteAt(b) => b
    B.InvalidIndex => 0
}

read_u32_be : (Bytes, Int) -> Int
read_u32_be (data, off) = {
    let b0 = read_byte((data, off))
    let b1 = read_byte((data, I.add((off, 1))))
    let b2 = read_byte((data, I.add((off, 2))))
    let b3 = read_byte((data, I.add((off, 3))))
    I.add((I.mul((b0, 16777216)), I.add((I.mul((b1, 65536)), I.add((I.mul((b2, 256)), b3))))))
}

push_zeros : (BB.BytesBuilder, Int) -> BB.BytesBuilder
push_zeros (builder, count) = match compare_int((count, 0)) {
    Lt => builder
    _ => match I.equal((count, 0)) {
        true => builder
        false => push_zeros((BB.push_byte((builder, 0)), sub_int((count, 1))))
    }
}

split_u8 : Int -> (Int, Int)
split_u8 val = match I.split_base256(val) {
    I.Parts(p) => p
    I.Negative => (0, 0)
}

push_u64_be : (BB.BytesBuilder, Int) -> BB.BytesBuilder
push_u64_be (builder, val) = {
    let (q0, b7) = split_u8(val)
    let (q1, b6) = split_u8(q0)
    let (q2, b5) = split_u8(q1)
    let (q3, b4) = split_u8(q2)
    let (q4, b3) = split_u8(q3)
    let (q5, b2) = split_u8(q4)
    let (q6, b1) = split_u8(q5)
    let (_, b0) = split_u8(q6)
    let hi = BB.push_byte((BB.push_byte((BB.push_byte((BB.push_byte((builder, b0)), b1)), b2)), b3))
    BB.push_byte((BB.push_byte((BB.push_byte((BB.push_byte((hi, b4)), b5)), b6)), b7))
}

mod64 : Int -> Int
mod64 n = match compare_int((n, 64)) {
    Lt => n
    _ => mod64(sub_int((n, 64)))
}

pad_message : Bytes -> Bytes
pad_message data = {
    let len = B.length(data)
    let bit_len = I.mul((len, 8))
    let b1 = BB.push_byte((BB.push_bytes((BB.empty(()), data)), 128))
    let rem = mod64(I.add((len, 1)))
    let pad_zeros = match compare_int((rem, 56)) {
        Lt => sub_int((56, rem))
        _ => match I.equal((rem, 56)) {
            true => 0
            false => sub_int((120, rem))
        }
    }
    let b2 = push_zeros((b1, pad_zeros))
    BB.to_bytes(push_u64_be((b2, bit_len)))
}

load_w16 : (Bytes, Int, Int, IM.IntMap<Int>) -> IM.IntMap<Int>
load_w16 (data, block_off, idx, w) = match compare_int((idx, 16)) {
    Lt => {
        let word = read_u32_be((data, I.add((block_off, I.mul((idx, 4))))))
        load_w16((data, block_off, I.add((idx, 1)), IM.insert((idx, word, w))))
    }
    _ => w
}

extend_w64 : (Int, IM.IntMap<Int>) -> IM.IntMap<Int>
extend_w64 (idx, w) = match compare_int((idx, 64)) {
    Lt => {
        let w2 = unwrap_or((IM.get((sub_int((idx, 2)), w)), 0))
        let w7 = unwrap_or((IM.get((sub_int((idx, 7)), w)), 0))
        let w15 = unwrap_or((IM.get((sub_int((idx, 15)), w)), 0))
        let w16 = unwrap_or((IM.get((sub_int((idx, 16)), w)), 0))
        let next = add32_4((small_sigma1(w2), w7, small_sigma0(w15), w16))
        extend_w64((I.add((idx, 1)), IM.insert((idx, next, w))))
    }
    _ => w
}

type State = State(Int, Int, Int, Int, Int, Int, Int, Int)

compress_rounds : (Int, IM.IntMap<Int>, IM.IntMap<Int>, State) -> State
compress_rounds (idx, w, k_tab, state) = match compare_int((idx, 64)) {
    Lt => {
        let State(a, b, c, d, e, f, g, h) = state
        let ki = unwrap_or((IM.get((idx, k_tab)), 0))
        let wi = unwrap_or((IM.get((idx, w)), 0))
        let t1 = add32_5((h, big_sigma1(e), ch32((e, f, g)), ki, wi))
        let t2 = add32((big_sigma0(a), maj32((a, b, c))))
        let next = State(add32((t1, t2)), a, b, c, add32((d, t1)), e, f, g)
        compress_rounds((I.add((idx, 1)), w, k_tab, next))
    }
    _ => state
}

process_blocks : (Bytes, Int, Int, IM.IntMap<Int>, State) -> State
process_blocks (padded, off, total, k_tab, state) = match compare_int((off, total)) {
    Lt => {
        let w16 = load_w16((padded, off, 0, IM.empty(())))
        let w64 = extend_w64((16, w16))
        let State(a, b, c, d, e, f, g, h) = compress_rounds((0, w64, k_tab, state))
        let State(h0, h1, h2, h3, h4, h5, h6, h7) = state
        let next = State(
            add32((h0, a)), add32((h1, b)), add32((h2, c)), add32((h3, d)),
            add32((h4, e)), add32((h5, f)), add32((h6, g)), add32((h7, h))
        )
        process_blocks((padded, I.add((off, 64)), total, k_tab, next))
    }
    _ => state
}

push_u32_be : (BB.BytesBuilder, Int) -> BB.BytesBuilder
push_u32_be (builder, val) = {
    let (q0, b3) = split_u8(val)
    let (q1, b2) = split_u8(q0)
    let (q2, b1) = split_u8(q1)
    let (_, b0) = split_u8(q2)
    BB.push_byte((BB.push_byte((BB.push_byte((BB.push_byte((builder, b0)), b1)), b2)), b3))
}

/// Computes the raw 32-byte SHA-256 digest of `data`.
pub sha256_bytes : Bytes -> Bytes
sha256_bytes data = {
    let padded = pad_message(data)
    let k_tab = build_k_table(())
    let init = State(
        1779033703, 3144134277, 1013904242, 2773480762,
        1359893119, 2600822924, 528734635, 1541459225
    )
    let State(h0, h1, h2, h3, h4, h5, h6, h7) = process_blocks((padded, 0, B.length(padded), k_tab, init))
    let b1 = push_u32_be((push_u32_be((push_u32_be((push_u32_be((BB.empty(()), h0)), h1)), h2)), h3))
    BB.to_bytes(push_u32_be((push_u32_be((push_u32_be((push_u32_be((b1, h4)), h5)), h6)), h7)))
}

nibble_hex : Int -> Int
nibble_hex n = match compare_int((n, 10)) {
    Lt => I.add((48, n))
    _ => I.add((87, n))
}

bytes_to_hex_loop : (Bytes, Int, Int, BB.BytesBuilder) -> BB.BytesBuilder
bytes_to_hex_loop (data, idx, len, acc) = match compare_int((idx, len)) {
    Lt => {
        let byte = read_byte((data, idx))
        let hi = u32_div_int((byte, 16))
        let lo = u32_rem_int((byte, 16))
        let next = BB.push_byte((BB.push_byte((acc, nibble_hex(hi))), nibble_hex(lo)))
        bytes_to_hex_loop((data, I.add((idx, 1)), len, next))
    }
    _ => acc
}

/// Computes the 64-character lowercase hexadecimal SHA-256 digest of `data`.
pub sha256_hex : Bytes -> String
sha256_hex data = {
    let digest = sha256_bytes(data)
    let hex_bytes = BB.to_bytes(bytes_to_hex_loop((digest, 0, B.length(digest), BB.empty(()))))
    match S.from_utf8(hex_bytes) {
        S.Decoded(text) => text
        S.InvalidUtf8 => ""
    }
}

/// Computes the 64-character lowercase hexadecimal SHA-256 digest of UTF-8 `text`.
pub sha256_string_hex : String -> String
sha256_string_hex text = sha256_hex(S.to_utf8(text))
