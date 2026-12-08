//! Source byte ranges (`ByteRange`), 1-based line/column positions (`LineCol`), and `SourceIndex` offset lookup.

import @builtin.bytes as B
import @builtin.integer as I
import @std.core.option (Option, None, Some)
import @std.core.ord (Ordering, Lt, Gt, compare_int, sub_int)
import @std.data.list (List, Nil, Cons, reverse)
import @std.bytes.slice (ByteSlice, from_bytes, subslice)

pub type ByteRange = ByteRange(Int, Int)

pub type LineCol = LineCol(Int, Int)

pub type SourceIndex = SourceIndex(List<Int>)

pub range_start : ByteRange -> Int
range_start (ByteRange(start, _)) = start

pub range_end : ByteRange -> Int
range_end (ByteRange(_, end)) = end

pub range_len : ByteRange -> Int
range_len (ByteRange(start, end)) = sub_int((end, start))

scan_newlines : (Bytes, Int, Int, List<Int>) -> List<Int>
scan_newlines (data, idx, len, acc) = match compare_int((idx, len)) {
    Lt => match B.at((data, idx)) {
        B.ByteAt(b) => match I.equal((b, 10)) {
            true => scan_newlines((data, I.add((idx, 1)), len, Cons(I.add((idx, 1)), acc)))
            false => scan_newlines((data, I.add((idx, 1)), len, acc))
        }
        B.InvalidIndex => acc
    }
    _ => acc
}

pub build_index : Bytes -> SourceIndex
build_index data = SourceIndex(reverse(scan_newlines((data, 0, B.length(data), Cons(0, Nil)))))

find_line_col : (List<Int>, Int, Int, Int) -> LineCol
find_line_col (Nil, offset, cur_line, cur_start) = LineCol(cur_line, I.add((1, sub_int((offset, cur_start)))))
find_line_col (Cons(line_start, rest), offset, cur_line, cur_start) = match compare_int((line_start, offset)) {
    Gt => LineCol(cur_line, I.add((1, sub_int((offset, cur_start)))))
    _ => find_line_col((rest, offset, I.add((cur_line, 1)), line_start))
}

pub line_col : (SourceIndex, Int) -> LineCol
line_col (SourceIndex(starts), offset) = find_line_col((starts, offset, 0, 0))

pub slice_range : (Bytes, ByteRange) -> Option<ByteSlice>
slice_range (data, ByteRange(start, end)) = subslice((from_bytes(data), start, sub_int((end, start))))
