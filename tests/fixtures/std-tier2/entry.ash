import @builtin.string as S
import @std.core.option (Option, None, Some, unwrap_or)
import @std.core.ord (negate_int)
import @std.data.list (List, Nil, Cons, length)
import @std.bytes.slice as BS
import @std.bytes.builder as BB
import @std.text.ascii as Ascii
import @std.text.format as Fmt
import @std.text.string as Str
import @std.text.builder as SB
import @std.text.span as Span
import @std.parse.cursor as Cur
import @std.sys.path as P

main : Unit -> (String, String, Int, Int, String, String, String)
main () = {
    let trimmed = Str.trim_ascii("  hello ash  ")

    let sb0 = SB.empty(())
    let sb1 = SB.push_string((sb0, "n="))
    let sb2 = SB.push_int((sb1, negate_int(4096)))
    let sb3 = SB.push_string((sb2, ",hex="))
    let sb4 = SB.push_string((sb3, Fmt.int_to_hex(255)))
    let formatted = SB.to_string(sb4)

    let parsed = unwrap_or((Fmt.parse_int("-12345"), 0))

    let src = S.to_utf8("line1\nline2\nline3")
    let idx = Span.build_index(src)
    let Span.LineCol(line, col) = Span.line_col((idx, 8))
    let line_col_code = line * 100 + col

    let c0 = Cur.from_string_cursor("   ident_42 + 1")
    let c1 = Cur.skip_while((Ascii.is_whitespace, c0))
    let (tok_slice, _) = Cur.take_while((Ascii.is_ident_continue, c1))
    let tok_str = match S.from_utf8(BS.to_bytes(tok_slice)) {
        S.Decoded(t) => t
        S.InvalidUtf8 => ""
    }

    let joined = P.join((P.from_string("/a/b/../c/./"), "main.ash"))
    let norm_path = P.as_string(P.normalize(joined))
    let ext = unwrap_or((P.extension(joined), ""))

    (trimmed, formatted, parsed, line_col_code, tok_str, norm_path, ext)
}
