//! Pure command parsing and streamed JSON checks, without a native provider.
import @builtin.bytes as B
import @builtin.string as S
import @std.bytes.builder as BB
import @std.core.result (Result, Ok, Err)
import @std.data.list (List, Nil, Cons)
import @stage1.cli (parse_argv, Command, CmdParse, CmdUsage, parse_to_json_chunks)
import parser_cases (all)

valid : (List<String>, Bool) -> Bool
valid (args, tree) = match parse_argv(Cons("ash1", Cons("parse", args))) {
    CmdParse(path, found_tree) => all((S.equal((path, "input.ash")), same_bool((tree, found_tree))))
    _ => false
}
same_bool : (Bool, Bool) -> Bool
same_bool (true, true) = true
same_bool (false, false) = true
same_bool _ = false
invalid : List<String> -> Bool
invalid args = match parse_argv(Cons("ash1", Cons("parse", args))) {
    CmdUsage(_) => true
    _ => false
}
join_chunks : (List<Bytes>, BB.BytesBuilder) -> Bytes
join_chunks (Nil, acc) = BB.to_bytes(acc)
join_chunks (Cons(chunk, rest), acc) = join_chunks((rest, BB.push_bytes((acc, chunk))))
json : Bool -> Bytes
json tree = join_chunks((parse_to_json_chunks((B.empty(()), tree)), BB.empty(())))

main : Unit -> Bool
main () = {
    let ok = valid((Cons("input.ash", Nil), false))
    let ok = all((ok, valid((Cons("input.ash", Cons("--tree", Nil)), true))))
    let ok = all((ok, valid((Cons("--tree", Cons("input.ash", Nil)), true))))
    let ok = all((ok, invalid(Nil)))
    let ok = all((ok, invalid(Cons("--tree", Nil))))
    let ok = all((ok, invalid(Cons("--tree", Cons("--tree", Nil)))))
    let ok = all((ok, invalid(Cons("input.ash", Cons("--unknown", Nil)))))
    let expected = "{\"schema_version\":1,\"stage\":\"parse\",\"ok\":true,\"root_kind\":\"Module\",\"node_count\":1,\"token_count\":1,\"lexical_diagnostics\":[],\"parse_diagnostics\":[]}\n"
    let ok = all((ok, B.equal((json(false), S.to_utf8(expected)))))
    let expected_tree = "{\"schema_version\":1,\"stage\":\"parse\",\"ok\":true,\"root_kind\":\"Module\",\"node_count\":1,\"token_count\":1,\"lexical_diagnostics\":[],\"parse_diagnostics\":[],\"tree\":{\"kind\":\"Module\",\"children\":[{\"element\":\"token\",\"index\":0}]}}\n"
    all((ok, B.equal((json(true), S.to_utf8(expected_tree)))))
}
