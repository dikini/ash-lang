//! Pure LLVM IR text builder, name mangling, constructor tag packing, and C-ABI type mapping (TASK-0116, AD-0018).
import @builtin.bytes as B
import @builtin.integer as I
import @builtin.string as S
import @std.core.ord (Ordering, Lt, compare_int, sub_int)
import @std.data.list (List, Nil, Cons)
import @std.text.string (concat)
import @stage1.surface.ast as A
import @stage1.resolve.ids as ID
import @stage1.types.ty as T

/// C-ABI LLVM scalar/aggregate classification for `foreign library` declarations and calls.
pub type CAbiTy =
    AbiVoid
    | AbiI8
    | AbiU8
    | AbiI16
    | AbiU16
    | AbiI32
    | AbiU32
    | AbiI64
    | AbiU64
    | AbiF32
    | AbiF64
    | AbiPtr
    | AbiBytesArg
    | AbiBytesRet
    | AbiAddrPair

/// Structural class of a `CAbiTy` for ABI marshaling.
pub type CAbiClass =
    ClassVoid
    | ClassInt
    | ClassFloat
    | ClassPtr

/// Structural equality on `CAbiClass`.
pub abi_class_equal : (CAbiClass, CAbiClass) -> Bool
abi_class_equal (a, b) = match a {
    ClassVoid => match b {
        ClassVoid => true
        _ => false
    }
    ClassInt => match b {
        ClassInt => true
        _ => false
    }
    ClassFloat => match b {
        ClassFloat => true
        _ => false
    }
    ClassPtr => match b {
        ClassPtr => true
        _ => false
    }
}

pub law AbiClassEqualReflexive(eq : (CAbiClass, CAbiClass) -> Bool) = forall (t : CAbiClass). eq((t, t)) = true
pub law AbiClassEqualSymmetric(eq : (CAbiClass, CAbiClass) -> Bool) = forall (a : CAbiClass, b : CAbiClass). eq((a, b)) = eq((b, a))
pub prove abi_class_equal_reflexive = AbiClassEqualReflexive(abi_class_equal)
pub prove abi_class_equal_symmetric = AbiClassEqualSymmetric(abi_class_equal)

/// Renders a `CAbiTy` as its LLVM IR type spelling.
pub abi_ty_llvm : CAbiTy -> String
abi_ty_llvm t = match t {
    AbiVoid => "void"
    AbiI8 => "i8"
    AbiU8 => "i8"
    AbiI16 => "i16"
    AbiU16 => "i16"
    AbiI32 => "i32"
    AbiU32 => "i32"
    AbiI64 => "i64"
    AbiU64 => "i64"
    AbiF32 => "float"
    AbiF64 => "double"
    AbiPtr => "ptr"
    AbiBytesArg => "ptr"
    AbiBytesRet => "{ ptr, i64 }"
    AbiAddrPair => "{ ptr, ptr }"
}

/// C ABI parameter attributes for narrow integer slots, at declarations and calls.
pub abi_arg_llvm : CAbiTy -> String
abi_arg_llvm ty = match ty {
    AbiI8 => "i8 signext"
    AbiU8 => "i8 zeroext"
    AbiI16 => "i16 signext"
    AbiU16 => "i16 zeroext"
    _ => abi_ty_llvm(ty)
}

/// C ABI return attributes precede the LLVM result type.
pub abi_ret_llvm : CAbiTy -> String
abi_ret_llvm ty = match ty {
    AbiI8 => "signext i8"
    AbiU8 => "zeroext i8"
    AbiI16 => "signext i16"
    AbiU16 => "zeroext i16"
    _ => abi_ty_llvm(ty)
}

/// Maps a semantic Ash type in a foreign parameter (`is_ret = false`) or return (`is_ret = true`) slot to `CAbiTy`.
pub classify_foreign_ty : (T.Ty, Bool) -> CAbiTy
classify_foreign_ty (ty, is_ret) = match T.unqualify_ty(ty) {
    T.TyPrim(A.PrimUnit) => AbiVoid
    T.TyPrim(A.PrimBytes) => match is_ret {
        true => AbiBytesRet
        false => AbiBytesArg
    }
    T.TyTuple(Cons(_, Cons(_, Nil))) => match is_ret {
        true => AbiAddrPair
        false => AbiPtr
    }
    T.TyNominal(ID.NominalId(ID.ModuleId(mid), ord, _), _) => match I.equal((mid, 104)) {
        true => classify_machine_ord(ord)
        false => AbiPtr
    }
    _ => AbiPtr
}

classify_machine_ord : Int -> CAbiTy
classify_machine_ord o = match I.equal((o, 5)) {
    true => AbiI32
    false => match I.equal((o, 6)) {
        true => AbiU32
        false => match I.equal((o, 10)) {
            true => AbiU64
            false => classify_machine_ord2(o)
        }
    }
}

classify_machine_ord2 : Int -> CAbiTy
classify_machine_ord2 o = match I.equal((o, 9)) {
    true => AbiI64
    false => match I.equal((o, 7)) {
        true => AbiI64
        false => match I.equal((o, 8)) {
            true => AbiU64
            false => classify_machine_ord3(o)
        }
    }
}

classify_machine_ord3 : Int -> CAbiTy
classify_machine_ord3 o = match I.equal((o, 1)) {
    true => AbiI8
    false => match I.equal((o, 2)) {
        true => AbiU8
        false => match I.equal((o, 3)) {
            true => AbiI16
            false => classify_machine_ord4(o)
        }
    }
}

classify_machine_ord4 : Int -> CAbiTy
classify_machine_ord4 o = match I.equal((o, 4)) {
    true => AbiU16
    false => match I.equal((o, 11)) {
        true => AbiF32
        false => match I.equal((o, 12)) {
            true => AbiF64
            false => classify_machine_ord5(o)
        }
    }
}

classify_machine_ord5 : Int -> CAbiTy
classify_machine_ord5 o = match I.equal((o, 13)) {
    true => AbiI8
    false => match I.equal((o, 14)) {
        true => AbiI64
        false => AbiU64
    }
}

/// Packs `ConstructorId` into a unique `Int` matching `ASH_CTOR_TAG` in `ash1_rt.c`.
pub pack_ctor_tag : ID.ConstructorId -> Int
pack_ctor_tag (ID.ConstructorId(ID.NominalId(ID.ModuleId(mid), nom_ord, is_lex), ctor_ord)) = {
    let lex_off = match is_lex {
        true => 5000
        false => 0
    }
    I.add((I.mul((mid, 1000000000)), I.add((I.mul((nom_ord, 10000)), I.add((lex_off, ctor_ord))))))
}

div10_up : (Int, Int, Int) -> (Int, Int)
div10_up (rem, d, w) = match compare_int((rem, d)) {
    Lt => (0, rem)
    _ => match compare_int((sub_int((rem, d)), d)) {
        Lt => (w, sub_int((rem, d)))
        _ => {
            let (q, r) = div10_up((rem, I.mul((d, 2)), I.mul((w, 2))))
            match compare_int((r, d)) {
                Lt => (q, r)
                _ => (I.add((q, w)), sub_int((r, d)))
            }
        }
    }
}

digits_bytes_loop : (List<Int>, Bytes) -> Bytes
digits_bytes_loop (Nil, acc) = acc
digits_bytes_loop (Cons(b, rest), acc) = match B.append_byte((acc, b)) {
    B.BytesAppended(next) => digits_bytes_loop((rest, next))
    B.InvalidByte => acc
}

int_digits : (Int, List<Int>) -> Bytes
int_digits (n, acc) = {
    let (q, r) = div10_up((n, 10, 1))
    let next = Cons(I.add((48, r)), acc)
    match I.equal((q, 0)) {
        true => digits_bytes_loop((next, B.empty ()))
        false => int_digits((q, next))
    }
}

/// Fast `O(log n)` decimal formatting for non-negative `Int` IDs and constructor tags.
pub int_s : Int -> String
int_s n = match S.from_utf8(int_digits((n, Nil))) {
    S.Decoded(s) => s
    S.InvalidUtf8 => "0"
}

pub mangle_global : ID.BinderId -> String
mangle_global (ID.BinderId(ID.ModuleId(mid), ord)) = concat(("@ash_g_", concat((int_s(mid), concat(("_", int_s(ord)))))))

pub mangle_builtin : ID.BinderId -> String
mangle_builtin (ID.BinderId(ID.ModuleId(mid), ord)) = concat(("@ash_bi_", concat((int_s(mid), concat(("_", int_s(ord)))))))

pub is_runtime_builtin : ID.BinderId -> Bool
is_runtime_builtin (ID.BinderId(ID.ModuleId(mid), _)) = match compare_int((mid, 100)) {
    Lt => false
    _ => match compare_int((mid, 105)) {
        Lt => true
        _ => false
    }
}

pub mangle_lambda : Int -> String
mangle_lambda id = concat(("@ash_lam_", int_s(id)))

pub reg_name : Int -> String
reg_name id = concat(("%v", int_s(id)))

pub label_name : Int -> String
label_name id = concat(("bb", int_s(id)))

hex_char : Int -> String
hex_char n = match B.at((S.to_utf8("0123456789ABCDEF"), n)) {
    B.ByteAt(b) => match B.append_byte((B.empty (), b)) {
        B.BytesAppended(bs) => match S.from_utf8(bs) {
            S.Decoded(s) => s
            S.InvalidUtf8 => "0"
        }
        B.InvalidByte => "0"
    }
    B.InvalidIndex => "0"
}

div16 : (Int, Int) -> (Int, Int)
div16 (n, q) = match compare_int((n, 16)) {
    Lt => (q, n)
    _ => div16((sub_int((n, 16)), I.add((q, 1))))
}

/// Appends every byte of `bs` escaped as `\XX` in reversed fragment order onto `acc`.
pub push_esc_rev : (Bytes, List<String>) -> List<String>
push_esc_rev (bs, acc) = push_esc_loop((bs, 0, B.length(bs), acc))

push_esc_loop : (Bytes, Int, Int, List<String>) -> List<String>
push_esc_loop (bs, idx, len, acc) = match compare_int((idx, len)) {
    Lt => match B.at((bs, idx)) {
        B.ByteAt(b) => {
            let (hi, lo) = div16((b, 0))
            push_esc_loop((bs, I.add((idx, 1)), len, Cons(hex_char(lo), Cons(hex_char(hi), Cons("\\", acc)))))
        }
        B.InvalidIndex => acc
    }
    _ => acc
}

/// Escapes every byte of `bs` as `\XX` for safe LLVM IR `c"..."` constant arrays.
pub escape_bytes_llvm : Bytes -> String
escape_bytes_llvm bs = concat_rev((push_esc_rev((bs, Nil)), ""))

concat_rev : (List<String>, String) -> String
concat_rev (xs, acc) = match xs {
    Nil => acc
    Cons(s, rest) => concat_rev((rest, concat((s, acc))))
}

/// Converts a reversed list of IR lines/fragments into ordered UTF-8 `Bytes` chunks.
pub lines_to_chunks : List<String> -> List<Bytes>
lines_to_chunks rev_lines = lines_to_chunks_acc((rev_lines, Nil))

lines_to_chunks_acc : (List<String>, List<Bytes>) -> List<Bytes>
lines_to_chunks_acc (Nil, acc) = acc
lines_to_chunks_acc (Cons(line, rest), acc) = match I.equal((S.byte_length(line), 0)) {
    true => lines_to_chunks_acc((rest, acc))
    false => lines_to_chunks_acc((rest, Cons(S.to_utf8(line), acc)))
}

/// Emits the target triple header and runtime `declare` block for `ash1_rt.c`.
pub runtime_header_lines : Unit -> List<String>
runtime_header_lines () = Cons("source_filename = \"ash.ll\"\ntarget triple = \"x86_64-unknown-linux-gnu\"\n%AshCtorMeta = type { i64, ptr, i32 }\n\ndeclare ptr @ash_rt_unit()\ndeclare ptr @ash_rt_bool(i32)\ndeclare ptr @ash_rt_int(i64)\ndeclare ptr @ash_rt_float_bits(i32, i64)\ndeclare ptr @ash_rt_box_f32(float)\ndeclare ptr @ash_rt_box_f64(double)\ndeclare ptr @ash_rt_int_decimal(ptr, i64)\ndeclare ptr @ash_rt_string(ptr, i64)\ndeclare ptr @ash_rt_bytes_from_slice({ ptr, i64 })\ndeclare ptr @ash_rt_bytes_ptr(ptr)\ndeclare ptr @ash_rt_ctor0(i64)\ndeclare ptr @ash_rt_ctor1(i64, ptr)\ndeclare ptr @ash_rt_ctor_fn(i64)\ndeclare ptr @ash_rt_tuple_new(i64)\ndeclare void @ash_rt_tuple_set(ptr, i64, ptr)\ndeclare ptr @ash_rt_tuple_get(ptr, i64)\ndeclare ptr @ash_rt_closure(ptr, ptr)\ndeclare ptr @ash_rt_env_new(i64)\ndeclare void @ash_rt_env_set(ptr, i64, ptr)\ndeclare ptr @ash_rt_env_get(ptr, i64)\ndeclare ptr @ash_rt_cell_new()\ndeclare void @ash_rt_cell_set(ptr, ptr)\ndeclare ptr @ash_rt_cell_get(ptr)\ndeclare ptr @ash_rt_scalar_i64(i32, i64)\ndeclare ptr @ash_rt_scalar_u64(i32, i64)\ndeclare i64 @ash_rt_unbox_i64(ptr)\ndeclare i64 @ash_rt_unbox_u64(ptr)\ndeclare i32 @ash_rt_unbox_i32(ptr)\ndeclare i16 @ash_rt_unbox_i16(ptr)\ndeclare i8 @ash_rt_unbox_i8(ptr)\ndeclare double @ash_rt_unbox_f64(ptr)\ndeclare float @ash_rt_unbox_f32(ptr)\ndeclare ptr @ash_rt_addr(ptr)\ndeclare ptr @ash_rt_unbox_addr(ptr)\ndeclare i32 @ash_rt_is_bool(ptr, i32)\ndeclare i32 @ash_rt_is_ctor(ptr, i64)\ndeclare ptr @ash_rt_ctor_payload(ptr)\ndeclare i32 @ash_rt_is_tuple(ptr, i64)\ndeclare ptr @ash_rt_apply(ptr, ptr)\ndeclare void @ash_rt_panic_match()\ndeclare void @ash_rt_panic_hole()\ndeclare ptr @ash_rt_infix_eq(ptr, ptr)\ndeclare ptr @ash_rt_infix_add(ptr, ptr)\ndeclare ptr @ash_rt_infix_mul(ptr, ptr)\ndeclare ptr @ash_rt_infix_div(ptr, ptr)\ndeclare i32 @ash_rt_run_main(i32, ptr, ptr, ptr, i64, ptr)\ndeclare ptr @ash_bi_100_1(ptr, ptr)\ndeclare ptr @ash_bi_100_2(ptr, ptr)\ndeclare ptr @ash_bi_100_3(ptr, ptr)\ndeclare ptr @ash_bi_100_4(ptr, ptr)\ndeclare ptr @ash_bi_101_1(ptr, ptr)\ndeclare ptr @ash_bi_101_2(ptr, ptr)\ndeclare ptr @ash_bi_101_3(ptr, ptr)\ndeclare ptr @ash_bi_101_4(ptr, ptr)\ndeclare ptr @ash_bi_101_5(ptr, ptr)\ndeclare ptr @ash_bi_102_1(ptr, ptr)\ndeclare ptr @ash_bi_102_2(ptr, ptr)\ndeclare ptr @ash_bi_102_3(ptr, ptr)\ndeclare ptr @ash_bi_102_4(ptr, ptr)\ndeclare ptr @ash_bi_103_1(ptr, ptr)\ndeclare ptr @ash_bi_103_2(ptr, ptr)\ndeclare ptr @ash_bi_103_3(ptr, ptr)\ndeclare ptr @ash_bi_104_1(ptr, ptr)\ndeclare ptr @ash_bi_104_2(ptr, ptr)\ndeclare ptr @ash_bi_104_3(ptr, ptr)\ndeclare ptr @ash_bi_104_4(ptr, ptr)\ndeclare ptr @ash_bi_104_5(ptr, ptr)\ndeclare ptr @ash_bi_104_6(ptr, ptr)\ndeclare ptr @ash_bi_104_7(ptr, ptr)\ndeclare ptr @ash_bi_104_8(ptr, ptr)\ndeclare ptr @ash_bi_104_9(ptr, ptr)\ndeclare ptr @ash_bi_104_10(ptr, ptr)\ndeclare ptr @ash_bi_104_11(ptr, ptr)\ndeclare ptr @ash_bi_104_12(ptr, ptr)\ndeclare ptr @ash_bi_104_13(ptr, ptr)\ndeclare ptr @ash_bi_104_14(ptr, ptr)\ndeclare ptr @ash_bi_104_15(ptr, ptr)\ndeclare ptr @ash_bi_104_16(ptr, ptr)\ndeclare ptr @ash_bi_104_17(ptr, ptr)\ndeclare ptr @ash_bi_104_18(ptr, ptr)\ndeclare ptr @ash_bi_104_19(ptr, ptr)\ndeclare ptr @ash_bi_104_20(ptr, ptr)\ndeclare ptr @ash_bi_104_21(ptr, ptr)\ndeclare ptr @ash_bi_104_22(ptr, ptr)\ndeclare ptr @ash_bi_104_23(ptr, ptr)\ndeclare ptr @ash_bi_104_24(ptr, ptr)\ndeclare ptr @ash_bi_104_25(ptr, ptr)\ndeclare ptr @ash_bi_104_26(ptr, ptr)\ndeclare ptr @ash_bi_104_27(ptr, ptr)\ndeclare ptr @ash_bi_104_28(ptr, ptr)\ndeclare ptr @ash_bi_104_29(ptr, ptr)\ndeclare ptr @ash_bi_104_30(ptr, ptr)\ndeclare ptr @ash_bi_104_31(ptr, ptr)\ndeclare ptr @ash_bi_104_32(ptr, ptr)\ndeclare ptr @ash_bi_104_33(ptr, ptr)\ndeclare ptr @ash_bi_104_34(ptr, ptr)\ndeclare ptr @ash_bi_104_35(ptr, ptr)\ndeclare ptr @ash_bi_104_36(ptr, ptr)\ndeclare ptr @ash_bi_104_37(ptr, ptr)\ndeclare ptr @ash_bi_104_38(ptr, ptr)\ndeclare ptr @ash_bi_104_39(ptr, ptr)\ndeclare ptr @ash_bi_104_40(ptr, ptr)\ndeclare ptr @ash_bi_104_41(ptr, ptr)\ndeclare ptr @ash_bi_104_42(ptr, ptr)\ndeclare ptr @ash_bi_104_43(ptr, ptr)\ndeclare ptr @ash_bi_104_44(ptr, ptr)\ndeclare ptr @ash_bi_104_45(ptr, ptr)\ndeclare ptr @ash_bi_104_46(ptr, ptr)\ndeclare ptr @ash_bi_104_47(ptr, ptr)\ndeclare ptr @ash_bi_104_48(ptr, ptr)\ndeclare ptr @ash_bi_104_49(ptr, ptr)\ndeclare ptr @ash_bi_104_50(ptr, ptr)\ndeclare ptr @ash_bi_104_51(ptr, ptr)\ndeclare ptr @ash_bi_104_52(ptr, ptr)\ndeclare ptr @ash_bi_104_53(ptr, ptr)\ndeclare ptr @ash_bi_104_54(ptr, ptr)\ndeclare ptr @ash_bi_104_55(ptr, ptr)\ndeclare ptr @ash_bi_104_56(ptr, ptr)\ndeclare ptr @ash_bi_104_57(ptr, ptr)\ndeclare ptr @ash_bi_104_58(ptr, ptr)\ndeclare ptr @ash_bi_104_59(ptr, ptr)\ndeclare ptr @ash_bi_104_60(ptr, ptr)\ndeclare ptr @ash_bi_104_61(ptr, ptr)\ndeclare ptr @ash_bi_104_62(ptr, ptr)\ndeclare ptr @ash_bi_104_63(ptr, ptr)\ndeclare ptr @ash_bi_104_64(ptr, ptr)\ndeclare ptr @ash_bi_104_65(ptr, ptr)\ndeclare ptr @ash_bi_104_66(ptr, ptr)\ndeclare ptr @ash_bi_104_67(ptr, ptr)\ndeclare ptr @ash_bi_104_68(ptr, ptr)\ndeclare ptr @ash_bi_104_69(ptr, ptr)\ndeclare ptr @ash_bi_104_70(ptr, ptr)\ndeclare ptr @ash_bi_104_71(ptr, ptr)\ndeclare ptr @ash_bi_104_72(ptr, ptr)\ndeclare ptr @ash_bi_104_73(ptr, ptr)\ndeclare ptr @ash_bi_104_74(ptr, ptr)\ndeclare ptr @ash_bi_104_75(ptr, ptr)\ndeclare ptr @ash_bi_104_76(ptr, ptr)\ndeclare ptr @ash_bi_104_77(ptr, ptr)\ndeclare ptr @ash_bi_104_78(ptr, ptr)\ndeclare ptr @ash_bi_104_79(ptr, ptr)\ndeclare ptr @ash_bi_104_80(ptr, ptr)\ndeclare ptr @ash_bi_104_81(ptr, ptr)\ndeclare ptr @ash_bi_104_82(ptr, ptr)\ndeclare ptr @ash_bi_104_83(ptr, ptr)\ndeclare ptr @ash_bi_104_84(ptr, ptr)\ndeclare ptr @ash_bi_104_85(ptr, ptr)\ndeclare ptr @ash_bi_104_86(ptr, ptr)\ndeclare ptr @ash_bi_104_87(ptr, ptr)\ndeclare ptr @ash_bi_104_88(ptr, ptr)\ndeclare ptr @ash_bi_104_89(ptr, ptr)\ndeclare ptr @ash_bi_104_90(ptr, ptr)\ndeclare ptr @ash_bi_104_91(ptr, ptr)\ndeclare ptr @ash_bi_104_92(ptr, ptr)\ndeclare ptr @ash_bi_104_93(ptr, ptr)\ndeclare ptr @ash_bi_104_94(ptr, ptr)\ndeclare ptr @ash_bi_104_95(ptr, ptr)\ndeclare ptr @ash_bi_104_96(ptr, ptr)\ndeclare ptr @ash_bi_104_97(ptr, ptr)\ndeclare ptr @ash_bi_104_98(ptr, ptr)\ndeclare ptr @ash_bi_104_99(ptr, ptr)\ndeclare ptr @ash_bi_104_100(ptr, ptr)\ndeclare ptr @ash_bi_104_101(ptr, ptr)\ndeclare ptr @ash_bi_104_102(ptr, ptr)\n\n", Nil)
