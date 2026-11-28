//! Canonical machine scalar identities and their inline payloads.

use crate::{
    module::ModuleId,
    types::{ConstructorId, NominalTypeId, Type},
};
use std::fmt;

pub(crate) mod checked_effect;

/// The exact scalar carried by a checked C slot.
/// Its order matches the canonical machine module's scalar declarations.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ScalarKind {
    /// Signed eight-bit integer.
    I8,
    /// Unsigned eight-bit integer.
    U8,
    /// Signed sixteen-bit integer.
    I16,
    /// Unsigned sixteen-bit integer.
    U16,
    /// Signed thirty-two-bit integer.
    I32,
    /// Unsigned thirty-two-bit integer.
    U32,
    /// Signed sixty-four-bit integer.
    I64,
    /// Unsigned sixty-four-bit integer.
    U64,
    /// Signed integer at the supported profile's pointer width.
    ISize,
    /// Unsigned integer at the supported profile's pointer width.
    USize,
    /// IEEE binary32 bits.
    F32,
    /// IEEE binary64 bits.
    F64,
    /// Plain C char on GNU/Linux x86-64.
    CChar,
    /// C long long.
    CLongLong,
    /// C unsigned long long.
    CULongLong,
}

/// An inline scalar. Floating-point payloads retain their IEEE bits.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Scalar {
    /// Signed eight-bit integer.
    I8(i8),
    /// Unsigned eight-bit integer.
    U8(u8),
    /// Signed sixteen-bit integer.
    I16(i16),
    /// Unsigned sixteen-bit integer.
    U16(u16),
    /// Signed thirty-two-bit integer.
    I32(i32),
    /// Unsigned thirty-two-bit integer.
    U32(u32),
    /// Signed sixty-four-bit integer.
    I64(i64),
    /// Unsigned sixty-four-bit integer.
    U64(u64),
    /// Signed integer at the supported profile's pointer width.
    ISize(i64),
    /// Unsigned integer at the supported profile's pointer width.
    USize(u64),
    /// IEEE binary32 bits.
    F32(u32),
    /// IEEE binary64 bits.
    F64(u64),
    /// Plain C char on GNU/Linux x86-64.
    CChar(i8),
    /// C long long.
    CLongLong(i64),
    /// C unsigned long long.
    CULongLong(u64),
}

macro_rules! scalar_kinds {
    ($( $kind:ident($storage:ty) => ($stem:literal, $abi:literal) ),+ $(,)?) => {
        impl ScalarKind {
            const ALL: &'static [Self] = &[$(Self::$kind),+];

            pub(crate) const fn stem(self) -> &'static str {
                match self { $( Self::$kind => $stem, )+ }
            }

            pub(crate) const fn abi_type(self) -> &'static str {
                match self { $( Self::$kind => $abi, )+ }
            }

            pub(crate) const fn variant(self) -> &'static str {
                match self { $( Self::$kind => stringify!($kind), )+ }
            }
        }

        impl Scalar {
            /// Returns the exact scalar identity.
            #[must_use]
            pub const fn kind(self) -> ScalarKind {
                match self { $( Self::$kind(_) => ScalarKind::$kind, )+ }
            }

            pub(crate) fn from_int(kind: ScalarKind, value: i128) -> Option<Self> {
                match kind { $( ScalarKind::$kind => <$storage>::try_from(value).ok().map(Self::$kind), )+ }
            }

            pub(crate) fn to_int(self) -> i128 {
                match self { $( Self::$kind(value) => i128::from(value), )+ }
            }
        }
    }
}

// The order is the canonical machine module's scalar declaration order.
scalar_kinds!(
    I8(i8) => ("i8", "i8"),
    U8(u8) => ("u8", "u8"),
    I16(i16) => ("i16", "i16"),
    U16(u16) => ("u16", "u16"),
    I32(i32) => ("i32", "i32"),
    U32(u32) => ("u32", "u32"),
    I64(i64) => ("i64", "i64"),
    U64(u64) => ("u64", "u64"),
    ISize(i64) => ("isize", "isize"),
    USize(u64) => ("usize", "usize"),
    F32(u32) => ("f32", "f32"),
    F64(u64) => ("f64", "f64"),
    CChar(i8) => ("c_char", "core::ffi::c_char"),
    CLongLong(i64) => ("c_long_long", "core::ffi::c_longlong"),
    CULongLong(u64) => ("c_ulong_long", "core::ffi::c_ulonglong"),
);

impl fmt::Display for Scalar {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::F32(bits) => write!(formatter, "{:?}", f32::from_bits(bits)),
            Self::F64(bits) => write!(formatter, "{:?}", f64::from_bits(bits)),
            integer => integer.to_int().fmt(formatter),
        }
    }
}

impl ScalarKind {
    pub(crate) const fn width(self) -> u32 {
        match self {
            Self::I8 | Self::U8 | Self::CChar => 8,
            Self::I16 | Self::U16 => 16,
            Self::I32 | Self::U32 | Self::F32 => 32,
            _ => 64,
        }
    }

    pub(crate) const fn signed(self) -> bool {
        matches!(
            self,
            Self::I8
                | Self::I16
                | Self::I32
                | Self::I64
                | Self::ISize
                | Self::CChar
                | Self::CLongLong
        )
    }

    const ARITHMETIC: &'static [Self] = &[
        Self::I32,
        Self::U32,
        Self::I64,
        Self::U64,
        Self::CLongLong,
        Self::CULongLong,
    ];

    fn index(self) -> u32 {
        self as u32
    }

    pub(crate) fn from_nominal(id: NominalTypeId) -> Option<Self> {
        if !id.module().is_builtin_machine() || id.is_lexical() {
            return None;
        }
        Self::ALL.get(id.declaration() as usize).copied()
    }

    pub(crate) fn nominal(self, module: ModuleId) -> Type {
        Type::Nominal(NominalTypeId::new(module, self.index()))
    }

    pub(crate) const fn float(self) -> bool {
        matches!(self, Self::F32 | Self::F64)
    }
}

/// A canonical machine operation encoded in checked Core.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum MachineOperation {
    /// Explicit range-checked construction or floating bit reinterpretation.
    Construct,
    /// Exact integer widening or floating bit extraction.
    Inspect,
    /// Addition.
    Add,
    /// Subtraction.
    Sub,
    /// Multiplication.
    Mul,
    /// Division with truncation toward zero.
    Div,
    /// Remainder.
    Rem,
    /// Integer equality, with a C int result.
    Eq,
    /// Integer inequality, with a C int result.
    Ne,
    /// Integer less-than, with a C int result.
    Lt,
    /// Integer less-than-or-equal, with a C int result.
    Le,
    /// Integer greater-than, with a C int result.
    Gt,
    /// Integer greater-than-or-equal, with a C int result.
    Ge,
    /// Checked addition with a sealed failure requirement.
    CheckedAdd,
    /// Checked subtraction with a sealed failure requirement.
    CheckedSub,
    /// Checked multiplication with a sealed failure requirement.
    CheckedMul,
    /// Checked division with a sealed failure requirement.
    CheckedDiv,
    /// Checked remainder with a sealed failure requirement.
    CheckedRem,
    /// Handles checked I32 failure in a thunk.
    Handle,
}

impl MachineOperation {
    const ALL: &'static [Self] = &[
        Self::Construct,
        Self::Inspect,
        Self::Add,
        Self::Sub,
        Self::Mul,
        Self::Div,
        Self::Rem,
        Self::Eq,
        Self::Ne,
        Self::Lt,
        Self::Le,
        Self::Gt,
        Self::Ge,
        Self::CheckedAdd,
        Self::CheckedSub,
        Self::CheckedMul,
        Self::CheckedDiv,
        Self::CheckedRem,
        Self::Handle,
    ];

    fn function(self, kind: ScalarKind) -> &'static str {
        match self {
            Self::Construct if kind.float() => "from_bits",
            Self::Inspect if kind.float() => "to_bits",
            Self::Construct => "from_int",
            Self::Inspect => "to_int",
            Self::Add => "add",
            Self::Sub => "sub",
            Self::Mul => "mul",
            Self::Div => "div",
            Self::Rem => "rem",
            Self::Eq => "eq",
            Self::Ne => "ne",
            Self::Lt => "lt",
            Self::Le => "le",
            Self::Gt => "gt",
            Self::Ge => "ge",
            Self::CheckedAdd => "checked_add",
            Self::CheckedSub => "checked_sub",
            Self::CheckedMul => "checked_mul",
            Self::CheckedDiv => "checked_div",
            Self::CheckedRem => "checked_rem",
            Self::Handle => "handle",
        }
    }

    pub(crate) const fn checked(self) -> bool {
        matches!(
            self,
            Self::Add | Self::Sub | Self::Mul | Self::Div | Self::Rem
        )
    }

    pub(crate) fn valid_for(self, kind: ScalarKind) -> bool {
        if self == Self::Handle || self.abortive_operation().is_some() {
            return kind == ScalarKind::I32;
        }
        matches!(self, Self::Construct | Self::Inspect) || ScalarKind::ARITHMETIC.contains(&kind)
    }

    pub(crate) const fn abortive_operation(self) -> Option<Self> {
        match self {
            Self::CheckedAdd => Some(Self::Add),
            Self::CheckedSub => Some(Self::Sub),
            Self::CheckedMul => Some(Self::Mul),
            Self::CheckedDiv => Some(Self::Div),
            Self::CheckedRem => Some(Self::Rem),
            _ => None,
        }
    }

    pub(crate) fn from_name(name: &str) -> Option<(ScalarKind, Self)> {
        for &kind in ScalarKind::ALL {
            if let Some(operation) = name
                .strip_prefix(kind.stem())
                .and_then(|rest| rest.strip_prefix('_'))
                && let Some(&operation) = Self::ALL
                    .iter()
                    .find(|op| op.valid_for(kind) && op.function(kind) == operation)
            {
                return Some((kind, operation));
            }
        }
        None
    }

    pub(crate) fn encode(self, kind: ScalarKind) -> (u8, u8) {
        (kind as u8, self as u8)
    }

    pub(crate) fn decode(kind: u8, operation: u8) -> Option<(ScalarKind, Self)> {
        let kind = *ScalarKind::ALL.get(usize::from(kind))?;
        let operation = *Self::ALL.get(usize::from(operation))?;
        operation.valid_for(kind).then_some((kind, operation))
    }

    pub(crate) fn result_owner(self, kind: ScalarKind, module: ModuleId) -> Option<NominalTypeId> {
        let first_result = ScalarKind::ALL.len() as u32;
        let local = if self == Self::Construct {
            first_result + kind.index()
        } else if self.checked() || self == Self::Handle {
            first_result * 2
                + ScalarKind::ARITHMETIC
                    .iter()
                    .position(|&member| member == kind)? as u32
        } else {
            return None;
        };
        Some(NominalTypeId::new(module, local))
    }

    pub(crate) fn result_constructor(
        self,
        kind: ScalarKind,
        module: ModuleId,
        tag: u32,
    ) -> Option<ConstructorId> {
        Some(ConstructorId::new(self.result_owner(kind, module)?, tag))
    }

    pub(crate) fn function_type(self, kind: ScalarKind, module: ModuleId) -> Type {
        let scalar = kind.nominal(module);
        let output = if let Some(owner) = self.result_owner(kind, module) {
            Type::Nominal(owner)
        } else if self == Self::Inspect {
            Type::Int
        } else {
            ScalarKind::I32.nominal(module)
        };
        let input = match self {
            Self::Construct => Type::Int,
            Self::Inspect => scalar,
            Self::Handle => checked_effect::function(Type::Unit, module),
            _ => Type::Tuple(Box::new([scalar.clone(), scalar])),
        };
        if self.abortive_operation().is_some() {
            checked_effect::function(input, module)
        } else {
            Type::function(input, output)
        }
    }
}

/// The result constructor's tag agrees with the canonical arithmetic type.
pub(crate) fn integer_operation(
    operation: MachineOperation,
    left: Scalar,
    right: Scalar,
) -> (u32, Option<Scalar>) {
    use MachineOperation::{Add, Div, Mul, Rem, Sub};
    let kind = left.kind();
    let a = left.to_int();
    let b = right.to_int();
    if matches!(operation, Div | Rem) && b == 0 {
        return (1, None);
    }

    let value = if matches!(
        kind,
        ScalarKind::U32 | ScalarKind::U64 | ScalarKind::CULongLong
    ) {
        let (a, b) = (a as u64, b as u64);
        let wrapped = match operation {
            Add => a.wrapping_add(b),
            Sub => a.wrapping_sub(b),
            Mul => a.wrapping_mul(b),
            Div => a / b,
            Rem => a % b,
            _ => unreachable!("checked operation"),
        };
        i128::from(if kind == ScalarKind::U32 {
            wrapped & u64::from(u32::MAX)
        } else {
            wrapped
        })
    } else {
        match operation {
            Add => a + b,
            Sub => a - b,
            Mul => a * b,
            Div => a / b,
            Rem => {
                // A remainder is undefined in C if its quotient cannot be represented.
                if Scalar::from_int(kind, a / b).is_none() {
                    return (2, None);
                }
                a % b
            }
            _ => unreachable!("checked operation"),
        }
    };
    let scalar = Scalar::from_int(kind, value);
    (if scalar.is_some() { 0 } else { 2 }, scalar)
}
