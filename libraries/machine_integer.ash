no prelude
import @builtin.machine as M

pub type ArithmeticError = ZeroDivisor
    | Unrepresentable

pub type ArithmeticResult<A> = Value(A)
    | Failed(ArithmeticError)

pub interface CheckedAdd<A> {
    add_then<R> : (A, A, A -> R, ArithmeticError -> R) -> R
}

pub interface CheckedSub<A> {
    sub_then<R> : (A, A, A -> R, ArithmeticError -> R) -> R
}

pub interface CheckedMul<A> {
    mul_then<R> : (A, A, A -> R, ArithmeticError -> R) -> R
}

pub interface CheckedDiv<A> {
    div_then<R> : (A, A, A -> R, ArithmeticError -> R) -> R
}

pub interface CheckedRem<A> {
    rem_then<R> : (A, A, A -> R, ArithmeticError -> R) -> R
}

pub interface CEqual<A> {
    eq : (A, A) -> M.I32
    ne : (A, A) -> M.I32
}

pub interface CRelational<A> {
    lt : (A, A) -> M.I32
    le : (A, A) -> M.I32
    gt : (A, A) -> M.I32
    ge : (A, A) -> M.I32
}

pub checked_arithmetic<A> : (
    (A -> ArithmeticResult<A>, ArithmeticError -> ArithmeticResult<A>)
    -> ArithmeticResult<A>
) -> ArithmeticResult<A>
checked_arithmetic run = {
    let finish = fn(value) {
        Value(value)
    }
    let fail = fn(problem) {
        Failed(problem)
    }
    run(finish, fail)
}

dispatch_i32<R> : (M.I32Arithmetic, M.I32 -> R, ArithmeticError -> R) -> R
dispatch_i32 (M.I32Value(value), next, fail) = next value
dispatch_i32 (M.I32ZeroDivisor, next, fail) = fail ZeroDivisor
dispatch_i32 (M.I32Unrepresentable, next, fail) = fail Unrepresentable

pub impl CheckedAdd<M.I32> {
    add_then (a, b, next, fail) = dispatch_i32(M.i32_add(a, b), next, fail)
}

pub impl CheckedSub<M.I32> {
    sub_then (a, b, next, fail) = dispatch_i32(M.i32_sub(a, b), next, fail)
}

pub impl CheckedMul<M.I32> {
    mul_then (a, b, next, fail) = dispatch_i32(M.i32_mul(a, b), next, fail)
}

pub impl CheckedDiv<M.I32> {
    div_then (a, b, next, fail) = dispatch_i32(M.i32_div(a, b), next, fail)
}

pub impl CheckedRem<M.I32> {
    rem_then (a, b, next, fail) = dispatch_i32(M.i32_rem(a, b), next, fail)
}

pub impl CEqual<M.I32> {
    eq pair = M.i32_eq pair
    ne pair = M.i32_ne pair
}

pub impl CRelational<M.I32> {
    lt pair = M.i32_lt pair
    le pair = M.i32_le pair
    gt pair = M.i32_gt pair
    ge pair = M.i32_ge pair
}

dispatch_u32<R> : (M.U32Arithmetic, M.U32 -> R, ArithmeticError -> R) -> R
dispatch_u32 (M.U32Value(value), next, fail) = next value
dispatch_u32 (M.U32ZeroDivisor, next, fail) = fail ZeroDivisor
dispatch_u32 (M.U32Unrepresentable, next, fail) = fail Unrepresentable

pub impl CheckedAdd<M.U32> {
    add_then (a, b, next, fail) = dispatch_u32(M.u32_add(a, b), next, fail)
}

pub impl CheckedSub<M.U32> {
    sub_then (a, b, next, fail) = dispatch_u32(M.u32_sub(a, b), next, fail)
}

pub impl CheckedMul<M.U32> {
    mul_then (a, b, next, fail) = dispatch_u32(M.u32_mul(a, b), next, fail)
}

pub impl CheckedDiv<M.U32> {
    div_then (a, b, next, fail) = dispatch_u32(M.u32_div(a, b), next, fail)
}

pub impl CheckedRem<M.U32> {
    rem_then (a, b, next, fail) = dispatch_u32(M.u32_rem(a, b), next, fail)
}

pub impl CEqual<M.U32> {
    eq pair = M.u32_eq pair
    ne pair = M.u32_ne pair
}

pub impl CRelational<M.U32> {
    lt pair = M.u32_lt pair
    le pair = M.u32_le pair
    gt pair = M.u32_gt pair
    ge pair = M.u32_ge pair
}

dispatch_i64<R> : (M.I64Arithmetic, M.I64 -> R, ArithmeticError -> R) -> R
dispatch_i64 (M.I64Value(value), next, fail) = next value
dispatch_i64 (M.I64ZeroDivisor, next, fail) = fail ZeroDivisor
dispatch_i64 (M.I64Unrepresentable, next, fail) = fail Unrepresentable

pub impl CheckedAdd<M.I64> {
    add_then (a, b, next, fail) = dispatch_i64(M.i64_add(a, b), next, fail)
}

pub impl CheckedSub<M.I64> {
    sub_then (a, b, next, fail) = dispatch_i64(M.i64_sub(a, b), next, fail)
}

pub impl CheckedMul<M.I64> {
    mul_then (a, b, next, fail) = dispatch_i64(M.i64_mul(a, b), next, fail)
}

pub impl CheckedDiv<M.I64> {
    div_then (a, b, next, fail) = dispatch_i64(M.i64_div(a, b), next, fail)
}

pub impl CheckedRem<M.I64> {
    rem_then (a, b, next, fail) = dispatch_i64(M.i64_rem(a, b), next, fail)
}

pub impl CEqual<M.I64> {
    eq pair = M.i64_eq pair
    ne pair = M.i64_ne pair
}

pub impl CRelational<M.I64> {
    lt pair = M.i64_lt pair
    le pair = M.i64_le pair
    gt pair = M.i64_gt pair
    ge pair = M.i64_ge pair
}

dispatch_u64<R> : (M.U64Arithmetic, M.U64 -> R, ArithmeticError -> R) -> R
dispatch_u64 (M.U64Value(value), next, fail) = next value
dispatch_u64 (M.U64ZeroDivisor, next, fail) = fail ZeroDivisor
dispatch_u64 (M.U64Unrepresentable, next, fail) = fail Unrepresentable

pub impl CheckedAdd<M.U64> {
    add_then (a, b, next, fail) = dispatch_u64(M.u64_add(a, b), next, fail)
}

pub impl CheckedSub<M.U64> {
    sub_then (a, b, next, fail) = dispatch_u64(M.u64_sub(a, b), next, fail)
}

pub impl CheckedMul<M.U64> {
    mul_then (a, b, next, fail) = dispatch_u64(M.u64_mul(a, b), next, fail)
}

pub impl CheckedDiv<M.U64> {
    div_then (a, b, next, fail) = dispatch_u64(M.u64_div(a, b), next, fail)
}

pub impl CheckedRem<M.U64> {
    rem_then (a, b, next, fail) = dispatch_u64(M.u64_rem(a, b), next, fail)
}

pub impl CEqual<M.U64> {
    eq pair = M.u64_eq pair
    ne pair = M.u64_ne pair
}

pub impl CRelational<M.U64> {
    lt pair = M.u64_lt pair
    le pair = M.u64_le pair
    gt pair = M.u64_gt pair
    ge pair = M.u64_ge pair
}

dispatch_c_long_long<R> : (M.CLongLongArithmetic, M.CLongLong -> R, ArithmeticError -> R) -> R
dispatch_c_long_long (M.CLongLongValue(value), next, fail) = next value
dispatch_c_long_long (M.CLongLongZeroDivisor, next, fail) = fail ZeroDivisor
dispatch_c_long_long (M.CLongLongUnrepresentable, next, fail) = fail Unrepresentable

pub impl CheckedAdd<M.CLongLong> {
    add_then (a, b, next, fail) = dispatch_c_long_long(M.c_long_long_add(a, b), next, fail)
}

pub impl CheckedSub<M.CLongLong> {
    sub_then (a, b, next, fail) = dispatch_c_long_long(M.c_long_long_sub(a, b), next, fail)
}

pub impl CheckedMul<M.CLongLong> {
    mul_then (a, b, next, fail) = dispatch_c_long_long(M.c_long_long_mul(a, b), next, fail)
}

pub impl CheckedDiv<M.CLongLong> {
    div_then (a, b, next, fail) = dispatch_c_long_long(M.c_long_long_div(a, b), next, fail)
}

pub impl CheckedRem<M.CLongLong> {
    rem_then (a, b, next, fail) = dispatch_c_long_long(M.c_long_long_rem(a, b), next, fail)
}

pub impl CEqual<M.CLongLong> {
    eq pair = M.c_long_long_eq pair
    ne pair = M.c_long_long_ne pair
}

pub impl CRelational<M.CLongLong> {
    lt pair = M.c_long_long_lt pair
    le pair = M.c_long_long_le pair
    gt pair = M.c_long_long_gt pair
    ge pair = M.c_long_long_ge pair
}

dispatch_c_ulong_long<R> : (M.CULongLongArithmetic, M.CULongLong -> R, ArithmeticError -> R) -> R
dispatch_c_ulong_long (M.CULongLongValue(value), next, fail) = next value
dispatch_c_ulong_long (M.CULongLongZeroDivisor, next, fail) = fail ZeroDivisor
dispatch_c_ulong_long (M.CULongLongUnrepresentable, next, fail) = fail Unrepresentable

pub impl CheckedAdd<M.CULongLong> {
    add_then (a, b, next, fail) = dispatch_c_ulong_long(M.c_ulong_long_add(a, b), next, fail)
}

pub impl CheckedSub<M.CULongLong> {
    sub_then (a, b, next, fail) = dispatch_c_ulong_long(M.c_ulong_long_sub(a, b), next, fail)
}

pub impl CheckedMul<M.CULongLong> {
    mul_then (a, b, next, fail) = dispatch_c_ulong_long(M.c_ulong_long_mul(a, b), next, fail)
}

pub impl CheckedDiv<M.CULongLong> {
    div_then (a, b, next, fail) = dispatch_c_ulong_long(M.c_ulong_long_div(a, b), next, fail)
}

pub impl CheckedRem<M.CULongLong> {
    rem_then (a, b, next, fail) = dispatch_c_ulong_long(M.c_ulong_long_rem(a, b), next, fail)
}

pub impl CEqual<M.CULongLong> {
    eq pair = M.c_ulong_long_eq pair
    ne pair = M.c_ulong_long_ne pair
}

pub impl CRelational<M.CULongLong> {
    lt pair = M.c_ulong_long_lt pair
    le pair = M.c_ulong_long_le pair
    gt pair = M.c_ulong_long_gt pair
    ge pair = M.c_ulong_long_ge pair
}
