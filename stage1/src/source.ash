//! Byte-range source spans shared across Stage-1 compiler passes.

/// Half-open byte range `[start, end)` within a single UTF-8 source file.
pub type ByteSpan = ByteSpan(Int, Int)

/// Returns the inclusive starting byte offset of `span`.
pub span_start : ByteSpan -> Int
span_start (ByteSpan(start, _)) = start

/// Returns the exclusive ending byte offset of `span`.
pub span_end : ByteSpan -> Int
span_end (ByteSpan(_, end)) = end
