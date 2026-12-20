//! Pure unit and determinism tests for Stage-1 LLVM IR emission (`stage1/src/emit/{ir,lower,driver}.ash`).
import @builtin.bytes as B
import @builtin.integer as I
import @builtin.string as S
import @std.core.option (None, Some)
import @std.core.ord (Ordering, Lt, compare_int, sub_int)
import @std.core.result (Ok, Err)
import @std.data.list (List, Nil, Cons)
import @stage1.lex.lexer (lex_string)
import @stage1.parse.parser (parse)
import @stage1.surface.project (Projected, ProjectionFailed, project)
import @stage1.module.header (EntryModule)
import @stage1.resolve.ids as ID
import @stage1.resolve.resolved as R
import @stage1.resolve.resolve (resolve_module)
import @stage1.types.env as E
import @stage1.types.module_check as MC
import @stage1.core.link as L
import @stage1.core.validate as V
import @stage1.eval.format as FM
import @stage1.emit.ir as IR
import @stage1.emit.lower as LW
import @stage1.emit.driver as Drv

bytes_eq_at : (Bytes, Int, Bytes, Int) -> Bool
bytes_eq_at (hay, hidx, needle, nidx) = match B.at((hay, hidx)) {
    B.ByteAt(hb) => match B.at((needle, nidx)) {
        B.ByteAt(nb) => I.equal((hb, nb))
        B.InvalidIndex => false
    }
    B.InvalidIndex => false
}

match_at : (Bytes, Bytes, Int, Int, Int) -> Bool
match_at (hay, needle, pos, idx, nlen) = match compare_int((idx, nlen)) {
    Lt => match bytes_eq_at((hay, I.add((pos, idx)), needle, idx)) {
        true => match_at((hay, needle, pos, I.add((idx, 1)), nlen))
        false => false
    }
    _ => true
}

search_sub : (Bytes, Bytes, Int, Int, Int) -> Bool
search_sub (hay, needle, pos, limit, nlen) = match compare_int((limit, pos)) {
    Lt => false
    _ => match match_at((hay, needle, pos, 0, nlen)) {
        true => true
        false => search_sub((hay, needle, I.add((pos, 1)), limit, nlen))
    }
}

pub contains : (String, String) -> Bool
contains (hay, needle) = {
    let hb = S.to_utf8(hay)
    let nb = S.to_utf8(needle)
    let hlen = B.length(hb)
    let nlen = B.length(nb)
    search_sub((hb, nb, 0, sub_int((hlen, nlen)), nlen))
}

both : (Bool, Bool) -> Bool
both (true, true) = true
both _ = false

chunks_equal : (List<Bytes>, List<Bytes>) -> Bool
chunks_equal (Nil, Nil) = true
chunks_equal (Cons(a, ra), Cons(b, rb)) = match B.equal((a, b)) {
    true => chunks_equal((ra, rb))
    false => false
}
chunks_equal _ = false

emit_chunks : E.CheckedModuleExport -> List<Bytes>
emit_chunks exp = {
    let E.CheckedModuleExport(_, _, _, _, _, _, _, _, _, frag) = exp
    match L.link_and_validate((Cons(frag, Nil), false)) {
        V.ValidationFailed(_) => Nil
        V.Validated(V.ValidatedCore(prog)) => LW.emit_llvm_ir_chunks((prog, FM.empty_name_table (), ID.ModuleId(1)))
    }
}

chunks_to_string : List<Bytes> -> String
chunks_to_string cs = match S.from_utf8(Drv.join_chunks(cs)) {
    S.Decoded(text) => text
    S.InvalidUtf8 => ""
}

emit_src_chunks : String -> List<Bytes>
emit_src_chunks src = match project(parse(lex_string(src))) {
    ProjectionFailed(_) => Nil
    Projected(m) => match resolve_module((ID.ModuleId(1), m, Nil, Nil)) {
        R.ResolveFailed(_) => Nil
        R.Resolved(rm) => match MC.check_resolved_module((EntryModule("main"), rm, Nil)) {
            MC.CheckFailed(_) => Nil
            MC.Checked(exp) => emit_chunks(exp)
        }
    }
}

skip_header : List<Bytes> -> List<Bytes>
skip_header (Cons(_, rest)) = rest
skip_header Nil = Nil

pub emit_src : String -> String
emit_src src = chunks_to_string(skip_header(emit_src_chunks(src)))

compile_det : String -> (String, Bool)
compile_det src = match project(parse(lex_string(src))) {
    ProjectionFailed(_) => ("", false)
    Projected(m) => match resolve_module((ID.ModuleId(1), m, Nil, Nil)) {
        R.ResolveFailed(_) => ("", false)
        R.Resolved(rm) => match MC.check_resolved_module((EntryModule("main"), rm, Nil)) {
            MC.CheckFailed(_) => ("", false)
            MC.Checked(exp) => {
                let c1 = emit_chunks(exp)
                let c2 = emit_chunks(exp)
                (chunks_to_string(skip_header(c1)), chunks_equal((c1, c2)))
            }
        }
    }
}

main : Unit -> Bool
main () = {
    let t_tag = I.equal((IR.pack_ctor_tag(ID.ConstructorId(ID.NominalId(ID.ModuleId(100), 1, false), 0)), 100000010000))
    let t_int = both((both((S.equal((IR.int_s(0), "0")), S.equal((IR.int_s(10), "10")))), both((S.equal((IR.int_s(100), "100")), S.equal((IR.int_s(1000), "1000"))))))
    let t_esc = S.equal((IR.escape_bytes_llvm(S.to_utf8("A\n")), "\\41\\0A"))
    let t_abi = both((S.equal((IR.abi_ty_llvm(IR.AbiBytesRet), "{ ptr, i64 }")), S.equal((IR.abi_ty_llvm(IR.AbiAddrPair), "{ ptr, ptr }"))))
    let src = "no prelude\ntype Pair = Pair(Int, Bool)\nf : Int -> Int\nf x = x\nmain : Unit -> Int\nmain () = f(42)\n"
    let (ir1, det_ok) = compile_det(src)
    let t_det = both((det_ok, contains((ir1, "define i32 @main("))))
    let t_lam = both((contains((ir1, "define internal ptr @ash_lam_")), contains((ir1, "call i32 @ash_rt_run_main("))))
    let fgn_src = "no prelude\nimport @builtin.machine as M\nforeign library Demo {\n    profile \"x86_64-unknown-linux-gnu\"\n    symbol Exit : M.I32 -> Unit {\n        name \"demo_exit\"\n        callable demo_exit\n    }\n}\nmain : Unit -> Unit ! {Exit}\nmain () = match M.i32_from_int(0) {\n    M.I32Converted(v) => demo_exit(v)\n    M.I32OutOfRange => ()\n}\n"
    let fgn_ir = emit_src(fgn_src)
    let t_fgn = both((contains((fgn_ir, "declare void @demo_exit(i32)")), contains((fgn_ir, "call void @demo_exit(i32"))))
    let t_cli_ok = match Drv.parse_build_args(Cons("--backend", Cons("standalone", Cons("--deny-assumed", Cons("-o", Cons("out", Cons("in.ash", Nil))))))) {
        Ok(Drv.BuildSpec(Some(p), None, Nil, true, Some(o), Nil)) => both((S.equal((p, "in.ash")), S.equal((o, "out"))))
        _ => false
    }
    let t_cli_bad = match Drv.parse_build_args(Cons("--backend", Cons("unknown", Nil))) {
        Err(_) => true
        Ok(_) => false
    }
    let a = both((both((both((t_tag, t_int)), t_esc)), both((t_abi, t_det))))
    let b = both((both((t_lam, t_fgn)), both((t_cli_ok, t_cli_bad))))
    both((a, b))
}
