//! Raw transport for generated typed C calls.
use std::{error::Error, fmt};

pub use crate::machine_scalar::Scalar;

/// One argument admitted by a checked native signature.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum NativeArgument {
    /// A C data pointer. The caller retains any managed backing.
    Pointer(*mut core::ffi::c_void),
    /// An inline scalar passed by value.
    Scalar(Scalar),
}
/// A flat C struct with two data pointers, returned in declaration order.
#[repr(C)]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct NativePointerPair {
    pub first: *mut core::ffi::c_void,
    pub second: *mut core::ffi::c_void,
}
/// Maximum foreign byte slice length admitted for synchronous copy into managed `Bytes`.
pub const MAX_FOREIGN_BYTES: usize = 1 << 30;

/// A flat C struct with a readonly data pointer and byte length, returned by value.
#[repr(C)]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct NativeForeignSlice {
    pub ptr: *const u8,
    pub len: usize,
}
/// The direct C result, with no implicit conversion or policy wrapper.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum NativeReply {
    Address(*mut core::ffi::c_void),
    PointerPair(NativePointerPair),
    /// An inline scalar returned by value.
    Scalar(Scalar),
    /// An owned copy of a synchronous foreign byte slice.
    Bytes(Box<[u8]>),
    /// A foreign byte slice exceeded the managed capacity limit.
    BytesCapacityExceeded(usize),
    /// Allocating managed storage for a foreign byte slice failed.
    BytesAllocationFailed(usize),
    Void,
}
/// The generated callback was supplied an incompatible argument vector.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct NativeCallError;
impl fmt::Display for NativeCallError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("native callback argument mismatch")
    }
}
impl Error for NativeCallError {}
/// Typed callbacks are emitted by the native host builder.
pub type NativeCallback = fn(&[NativeArgument]) -> Result<NativeReply, NativeCallError>;
pub(crate) use super::source_bindings::admit_source_native_program;
pub use super::source_bindings::{AdmittedSourceNativeProgram, SourceNativeBindings};
