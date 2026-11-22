no prelude

pub opaque type I8 = HiddenI8
pub opaque type U8 = HiddenU8
pub opaque type I16 = HiddenI16
pub opaque type U16 = HiddenU16
pub opaque type I32 = HiddenI32
pub opaque type U32 = HiddenU32
pub opaque type I64 = HiddenI64
pub opaque type U64 = HiddenU64
pub opaque type ISize = HiddenISize
pub opaque type USize = HiddenUSize
pub opaque type F32 = HiddenF32
pub opaque type F64 = HiddenF64
pub opaque type CChar = HiddenCChar
pub opaque type CLongLong = HiddenCLongLong
pub opaque type CULongLong = HiddenCULongLong

pub type I8Conversion = I8Converted(I8)
    | I8OutOfRange
pub type U8Conversion = U8Converted(U8)
    | U8OutOfRange
pub type I16Conversion = I16Converted(I16)
    | I16OutOfRange
pub type U16Conversion = U16Converted(U16)
    | U16OutOfRange
pub type I32Conversion = I32Converted(I32)
    | I32OutOfRange
pub type U32Conversion = U32Converted(U32)
    | U32OutOfRange
pub type I64Conversion = I64Converted(I64)
    | I64OutOfRange
pub type U64Conversion = U64Converted(U64)
    | U64OutOfRange
pub type ISizeConversion = ISizeConverted(ISize)
    | ISizeOutOfRange
pub type USizeConversion = USizeConverted(USize)
    | USizeOutOfRange
pub type F32Conversion = F32Converted(F32)
    | F32OutOfRange
pub type F64Conversion = F64Converted(F64)
    | F64OutOfRange
pub type CCharConversion = CCharConverted(CChar)
    | CCharOutOfRange
pub type CLongLongConversion = CLongLongConverted(CLongLong)
    | CLongLongOutOfRange
pub type CULongLongConversion = CULongLongConverted(CULongLong)
    | CULongLongOutOfRange

pub type I32Arithmetic = I32Value(I32)
    | I32ZeroDivisor
    | I32Unrepresentable
pub type U32Arithmetic = U32Value(U32)
    | U32ZeroDivisor
    | U32Unrepresentable
pub type I64Arithmetic = I64Value(I64)
    | I64ZeroDivisor
    | I64Unrepresentable
pub type U64Arithmetic = U64Value(U64)
    | U64ZeroDivisor
    | U64Unrepresentable
pub type CLongLongArithmetic = CLongLongValue(CLongLong)
    | CLongLongZeroDivisor
    | CLongLongUnrepresentable
pub type CULongLongArithmetic = CULongLongValue(CULongLong)
    | CULongLongZeroDivisor
    | CULongLongUnrepresentable

pub i8_from_int : Int -> I8Conversion
i8_from_int value = i8_from_int value
pub i8_to_int : I8 -> Int
i8_to_int value = i8_to_int value

pub u8_from_int : Int -> U8Conversion
u8_from_int value = u8_from_int value
pub u8_to_int : U8 -> Int
u8_to_int value = u8_to_int value

pub i16_from_int : Int -> I16Conversion
i16_from_int value = i16_from_int value
pub i16_to_int : I16 -> Int
i16_to_int value = i16_to_int value

pub u16_from_int : Int -> U16Conversion
u16_from_int value = u16_from_int value
pub u16_to_int : U16 -> Int
u16_to_int value = u16_to_int value

pub i32_from_int : Int -> I32Conversion
i32_from_int value = i32_from_int value
pub i32_to_int : I32 -> Int
i32_to_int value = i32_to_int value
pub i32_add : (I32, I32) -> I32Arithmetic
i32_add pair = i32_add pair
pub i32_sub : (I32, I32) -> I32Arithmetic
i32_sub pair = i32_sub pair
pub i32_mul : (I32, I32) -> I32Arithmetic
i32_mul pair = i32_mul pair
pub i32_div : (I32, I32) -> I32Arithmetic
i32_div pair = i32_div pair
pub i32_rem : (I32, I32) -> I32Arithmetic
i32_rem pair = i32_rem pair
pub i32_eq : (I32, I32) -> I32
i32_eq pair = i32_eq pair
pub i32_ne : (I32, I32) -> I32
i32_ne pair = i32_ne pair
pub i32_lt : (I32, I32) -> I32
i32_lt pair = i32_lt pair
pub i32_le : (I32, I32) -> I32
i32_le pair = i32_le pair
pub i32_gt : (I32, I32) -> I32
i32_gt pair = i32_gt pair
pub i32_ge : (I32, I32) -> I32
i32_ge pair = i32_ge pair

pub u32_from_int : Int -> U32Conversion
u32_from_int value = u32_from_int value
pub u32_to_int : U32 -> Int
u32_to_int value = u32_to_int value
pub u32_add : (U32, U32) -> U32Arithmetic
u32_add pair = u32_add pair
pub u32_sub : (U32, U32) -> U32Arithmetic
u32_sub pair = u32_sub pair
pub u32_mul : (U32, U32) -> U32Arithmetic
u32_mul pair = u32_mul pair
pub u32_div : (U32, U32) -> U32Arithmetic
u32_div pair = u32_div pair
pub u32_rem : (U32, U32) -> U32Arithmetic
u32_rem pair = u32_rem pair
pub u32_eq : (U32, U32) -> I32
u32_eq pair = u32_eq pair
pub u32_ne : (U32, U32) -> I32
u32_ne pair = u32_ne pair
pub u32_lt : (U32, U32) -> I32
u32_lt pair = u32_lt pair
pub u32_le : (U32, U32) -> I32
u32_le pair = u32_le pair
pub u32_gt : (U32, U32) -> I32
u32_gt pair = u32_gt pair
pub u32_ge : (U32, U32) -> I32
u32_ge pair = u32_ge pair

pub i64_from_int : Int -> I64Conversion
i64_from_int value = i64_from_int value
pub i64_to_int : I64 -> Int
i64_to_int value = i64_to_int value
pub i64_add : (I64, I64) -> I64Arithmetic
i64_add pair = i64_add pair
pub i64_sub : (I64, I64) -> I64Arithmetic
i64_sub pair = i64_sub pair
pub i64_mul : (I64, I64) -> I64Arithmetic
i64_mul pair = i64_mul pair
pub i64_div : (I64, I64) -> I64Arithmetic
i64_div pair = i64_div pair
pub i64_rem : (I64, I64) -> I64Arithmetic
i64_rem pair = i64_rem pair
pub i64_eq : (I64, I64) -> I32
i64_eq pair = i64_eq pair
pub i64_ne : (I64, I64) -> I32
i64_ne pair = i64_ne pair
pub i64_lt : (I64, I64) -> I32
i64_lt pair = i64_lt pair
pub i64_le : (I64, I64) -> I32
i64_le pair = i64_le pair
pub i64_gt : (I64, I64) -> I32
i64_gt pair = i64_gt pair
pub i64_ge : (I64, I64) -> I32
i64_ge pair = i64_ge pair

pub u64_from_int : Int -> U64Conversion
u64_from_int value = u64_from_int value
pub u64_to_int : U64 -> Int
u64_to_int value = u64_to_int value
pub u64_add : (U64, U64) -> U64Arithmetic
u64_add pair = u64_add pair
pub u64_sub : (U64, U64) -> U64Arithmetic
u64_sub pair = u64_sub pair
pub u64_mul : (U64, U64) -> U64Arithmetic
u64_mul pair = u64_mul pair
pub u64_div : (U64, U64) -> U64Arithmetic
u64_div pair = u64_div pair
pub u64_rem : (U64, U64) -> U64Arithmetic
u64_rem pair = u64_rem pair
pub u64_eq : (U64, U64) -> I32
u64_eq pair = u64_eq pair
pub u64_ne : (U64, U64) -> I32
u64_ne pair = u64_ne pair
pub u64_lt : (U64, U64) -> I32
u64_lt pair = u64_lt pair
pub u64_le : (U64, U64) -> I32
u64_le pair = u64_le pair
pub u64_gt : (U64, U64) -> I32
u64_gt pair = u64_gt pair
pub u64_ge : (U64, U64) -> I32
u64_ge pair = u64_ge pair

pub isize_from_int : Int -> ISizeConversion
isize_from_int value = isize_from_int value
pub isize_to_int : ISize -> Int
isize_to_int value = isize_to_int value

pub usize_from_int : Int -> USizeConversion
usize_from_int value = usize_from_int value
pub usize_to_int : USize -> Int
usize_to_int value = usize_to_int value

pub f32_from_bits : Int -> F32Conversion
f32_from_bits value = f32_from_bits value
pub f32_to_bits : F32 -> Int
f32_to_bits value = f32_to_bits value

pub f64_from_bits : Int -> F64Conversion
f64_from_bits value = f64_from_bits value
pub f64_to_bits : F64 -> Int
f64_to_bits value = f64_to_bits value

pub c_char_from_int : Int -> CCharConversion
c_char_from_int value = c_char_from_int value
pub c_char_to_int : CChar -> Int
c_char_to_int value = c_char_to_int value

pub c_long_long_from_int : Int -> CLongLongConversion
c_long_long_from_int value = c_long_long_from_int value
pub c_long_long_to_int : CLongLong -> Int
c_long_long_to_int value = c_long_long_to_int value
pub c_long_long_add : (CLongLong, CLongLong) -> CLongLongArithmetic
c_long_long_add pair = c_long_long_add pair
pub c_long_long_sub : (CLongLong, CLongLong) -> CLongLongArithmetic
c_long_long_sub pair = c_long_long_sub pair
pub c_long_long_mul : (CLongLong, CLongLong) -> CLongLongArithmetic
c_long_long_mul pair = c_long_long_mul pair
pub c_long_long_div : (CLongLong, CLongLong) -> CLongLongArithmetic
c_long_long_div pair = c_long_long_div pair
pub c_long_long_rem : (CLongLong, CLongLong) -> CLongLongArithmetic
c_long_long_rem pair = c_long_long_rem pair
pub c_long_long_eq : (CLongLong, CLongLong) -> I32
c_long_long_eq pair = c_long_long_eq pair
pub c_long_long_ne : (CLongLong, CLongLong) -> I32
c_long_long_ne pair = c_long_long_ne pair
pub c_long_long_lt : (CLongLong, CLongLong) -> I32
c_long_long_lt pair = c_long_long_lt pair
pub c_long_long_le : (CLongLong, CLongLong) -> I32
c_long_long_le pair = c_long_long_le pair
pub c_long_long_gt : (CLongLong, CLongLong) -> I32
c_long_long_gt pair = c_long_long_gt pair
pub c_long_long_ge : (CLongLong, CLongLong) -> I32
c_long_long_ge pair = c_long_long_ge pair

pub c_ulong_long_from_int : Int -> CULongLongConversion
c_ulong_long_from_int value = c_ulong_long_from_int value
pub c_ulong_long_to_int : CULongLong -> Int
c_ulong_long_to_int value = c_ulong_long_to_int value
pub c_ulong_long_add : (CULongLong, CULongLong) -> CULongLongArithmetic
c_ulong_long_add pair = c_ulong_long_add pair
pub c_ulong_long_sub : (CULongLong, CULongLong) -> CULongLongArithmetic
c_ulong_long_sub pair = c_ulong_long_sub pair
pub c_ulong_long_mul : (CULongLong, CULongLong) -> CULongLongArithmetic
c_ulong_long_mul pair = c_ulong_long_mul pair
pub c_ulong_long_div : (CULongLong, CULongLong) -> CULongLongArithmetic
c_ulong_long_div pair = c_ulong_long_div pair
pub c_ulong_long_rem : (CULongLong, CULongLong) -> CULongLongArithmetic
c_ulong_long_rem pair = c_ulong_long_rem pair
pub c_ulong_long_eq : (CULongLong, CULongLong) -> I32
c_ulong_long_eq pair = c_ulong_long_eq pair
pub c_ulong_long_ne : (CULongLong, CULongLong) -> I32
c_ulong_long_ne pair = c_ulong_long_ne pair
pub c_ulong_long_lt : (CULongLong, CULongLong) -> I32
c_ulong_long_lt pair = c_ulong_long_lt pair
pub c_ulong_long_le : (CULongLong, CULongLong) -> I32
c_ulong_long_le pair = c_ulong_long_le pair
pub c_ulong_long_gt : (CULongLong, CULongLong) -> I32
c_ulong_long_gt pair = c_ulong_long_gt pair
pub c_ulong_long_ge : (CULongLong, CULongLong) -> I32
c_ulong_long_ge pair = c_ulong_long_ge pair

pub i32_checked_add : (I32, I32) -> I32 ! {I32Failure}
i32_checked_add pair = i32_checked_add pair
pub i32_checked_sub : (I32, I32) -> I32 ! {I32Failure}
i32_checked_sub pair = i32_checked_sub pair
pub i32_checked_mul : (I32, I32) -> I32 ! {I32Failure}
i32_checked_mul pair = i32_checked_mul pair
pub i32_checked_div : (I32, I32) -> I32 ! {I32Failure}
i32_checked_div pair = i32_checked_div pair
pub i32_checked_rem : (I32, I32) -> I32 ! {I32Failure}
i32_checked_rem pair = i32_checked_rem pair
pub i32_handle : (Unit -> I32 ! {I32Failure}) -> I32Arithmetic
i32_handle body = i32_handle body
