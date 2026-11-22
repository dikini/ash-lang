no prelude
import @builtin.machine as M
import @builtin.integer as Integer
import scalar as C

pub foreign library StatusAdapter {
    profile "x86_64-unknown-linux-gnu"
    symbol Compute32 : (C.UnsignedInt, C.Float, C.Float) -> C.Float { name "ash_float_status_compute32" callable compute32 }
    symbol Compute64 : (C.UnsignedInt, C.Double, C.Double) -> C.Double { name "ash_float_status_compute64" callable compute64 }
    symbol ReadStatus : Unit -> C.UnsignedInt { name "ash_float_status_read" callable read_status }
}

pub type Flag = Invalid
    | DivideByZero
    | Overflow
    | Underflow
    | Inexact

pub type Flags = Flags(C.UnsignedInt)

pub type Outcome<A> = Value(A, Flags)
    | StatusUnavailable

pub interface Div<A> {
    divide : (A, A) -> Outcome<A> ! {Compute32, Compute64, ReadStatus}
}

pub syntax infix (division) $left:expr / $right:expr => {
    divide($left, $right)
}

pub type BinaryOp = Add
    | Sub
    | Mul
    | Div
    | Atan2

opcode : BinaryOp -> Int
opcode Add = 0
opcode Sub = 1
opcode Mul = 2
opcode Div = 3
opcode Atan2 = 4

pub binary32 : (BinaryOp, C.Float, C.Float) -> Outcome<C.Float> ! {Compute32, ReadStatus}
binary32 (op, left, right) = call32(opcode op, left, right)

pub binary64 : (BinaryOp, C.Double, C.Double) -> Outcome<C.Double> ! {Compute64, ReadStatus}
binary64 (op, left, right) = call64(opcode op, left, right)

pub impl Div<C.Float> {
    divide (left, right) = binary32(Div, left, right)
}

pub impl Div<C.Double> {
    divide (left, right) = binary64(Div, left, right)
}

pub sin32 : C.Float -> Outcome<C.Float> ! {Compute32, ReadStatus}
sin32 value = call32(5, value, value)

pub sin64 : C.Double -> Outcome<C.Double> ! {Compute64, ReadStatus}
sin64 value = call64(5, value, value)

call32 : (Int, C.Float, C.Float) -> Outcome<C.Float> ! {Compute32, ReadStatus}
call32 (op, left, right) = match M.u32_from_int op {
    M.U32OutOfRange => StatusUnavailable
    M.U32Converted(code) => {
        let value = compute32(code, left, right)
        captured(value, read_status ())
    }
}

call64 : (Int, C.Double, C.Double) -> Outcome<C.Double> ! {Compute64, ReadStatus}
call64 (op, left, right) = match M.u32_from_int op {
    M.U32OutOfRange => StatusUnavailable
    M.U32Converted(code) => {
        let value = compute64(code, left, right)
        captured(value, read_status ())
    }
}

captured<A> : (A, C.UnsignedInt) -> Outcome<A>
captured (value, bits) = match Integer.equal(M.u32_to_int bits, 4294967295) {
    true => StatusUnavailable
    false => Value(value, Flags(bits))
}

mask : Flag -> (Int, Int)
mask Invalid = (1, 2)
mask DivideByZero = (2, 4)
mask Overflow = (4, 8)
mask Underflow = (8, 16)
mask Inexact = (16, 32)

pub raised : (Flags, Flag) -> Bool
raised (Flags(bits), flag) = match mask flag {
    (bit, period) => match (M.u32_from_int bit, M.u32_from_int period) {
        (M.U32Converted(limit), M.U32Converted(modulus)) => match M.u32_rem(bits, modulus) {
            M.U32Value(remainder) => Integer.equal(M.i32_to_int (M.u32_ge(remainder, limit)), 1)
            _ => false
        }
        _ => false
    }
}
