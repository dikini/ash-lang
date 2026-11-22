import @builtin.machine as M
import @cabi.scalar as C
import @cabi.libm as Math

pub foreign library Fixture {
    profile "x86_64-unknown-linux-gnu"
    symbol Mixed : (C.Int32, C.Double, C.Float) -> C.SignedInt { name "mixed" callable mixed }
    symbol EchoLong : C.Long -> C.Long { name "echo_long" callable echo_long }
    symbol InvertLongLong : C.LongLong -> C.LongLong { name "invert_long_long" callable invert_long_long }
    symbol EchoU64 : C.UInt64 -> C.ULong { name "echo_u64" callable echo_u64 }
    symbol EchoDouble : C.Double -> C.Double { name "echo_double" callable echo_double }
    symbol EchoSize : C.Size -> C.Size { name "echo_size" callable echo_size }
    symbol ShortMinimum : Unit -> C.Short { name "short_minimum" callable short_minimum }
    symbol CharMinimum : Unit -> C.SignedChar { name "char_minimum" callable char_minimum }
    symbol ExtendSigned : (C.SignedChar, C.Short) -> C.SignedInt { name "extend_signed" callable extend_signed }
    symbol ExtendUnsigned : (C.UnsignedChar, C.UShort) -> C.UnsignedInt { name "extend_unsigned" callable extend_unsigned }
}

main : Unit -> (Int, Int, Int, Int, Int, Int, Int, Int, Int, Int, Int, Int, Int, Int) ! {Mixed, EchoLong, InvertLongLong, EchoU64, EchoDouble, EchoSize, ShortMinimum, CharMinimum, ExtendSigned, ExtendUnsigned, Math.Sinf, Math.Sin, Math.Atan2}
main () = match (M.i32_from_int 40, M.i64_from_int 3000000000, M.c_long_long_from_int 3000000001, M.u64_from_int 18446744073709551615, M.usize_from_int 18446744073709551614) {
    (M.I32Converted(count), M.I64Converted(wide), M.CLongLongConverted(wider), M.U64Converted(max), M.USizeConverted(size)) => {
        match (M.f32_from_bits 1065353216, M.f64_from_bits 4607182418800017409, M.f32_from_bits 2147483648, M.f64_from_bits 9223372036854775808, M.f64_from_bits 13830554455654793216, M.f64_from_bits 9221120237041090626, M.u8_from_int 255, M.u16_from_int 65535) {
            (M.F32Converted(onef), M.F64Converted(one), M.F32Converted(nzf), M.F64Converted(nz), M.F64Converted(neg), M.F64Converted(nan), M.U8Converted(byte), M.U16Converted(word)) => {
                let native_count = mixed(count, one, onef)
                let sum = match M.i32_add(native_count, count) {
                    M.I32Value(value) => M.i32_to_int value
                    _ => 0
                }
                (
                    M.i32_to_int native_count,
                    M.i64_to_int (echo_long wide),
                    M.c_long_long_to_int (invert_long_long wider),
                    M.u64_to_int (echo_u64 max),
                    M.f64_to_bits (echo_double nan),
                    M.f32_to_bits (Math.sinf nzf),
                    M.f64_to_bits (Math.sin nz),
                    M.f64_to_bits (Math.atan2(nz, neg)),
                    M.f32_to_bits (Math.sinf onef),
                    M.f64_to_bits (Math.sin one),
                    M.usize_to_int (echo_size size),
                    M.i32_to_int (extend_signed(char_minimum (), short_minimum ())),
                    M.u32_to_int (extend_unsigned(byte, word)),
                    sum
                )
            }
            _ => main ()
        }
    }
    _ => main ()
}
