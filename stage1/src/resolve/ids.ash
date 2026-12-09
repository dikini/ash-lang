//! Stable front-end binder identities, export summaries, and compiler-owned @builtin.* views.
import @builtin.integer as I
import @builtin.string as S
import @std.core.option (Option, None, Some)
import @std.data.list (List, Nil, Cons, append)
import @stage1.source (ByteSpan)
import @stage1.module.header (CanonicalModulePath, BuiltinModule, AshPreludeModule)

/// Stable canonical module identity within a compilation graph.
pub type ModuleId = ModuleId(Int)

/// Stable term binder identity (global, local, parameter, or hidden impl method).
pub type BinderId = BinderId(ModuleId, Int)

/// Stable nominal type identity; `Bool` distinguishes lexical (`newtype`/`scope`) from module nominals.
pub type NominalId = NominalId(ModuleId, Int, Bool)

/// Stable constructor identity owned by a nominal type.
pub type ConstructorId = ConstructorId(NominalId, Int)

/// Stable interface identity.
pub type InterfaceId = InterfaceId(ModuleId, Int)

/// Stable interface method identity.
pub type MethodId = MethodId(InterfaceId, Int)

/// Stable effect identity.
pub type EffectId = EffectId(ModuleId, Int)

/// Stable effect operation identity.
pub type OperationId = OperationId(EffectId, Int)

/// Stable anonymous implementation identity.
pub type ImplId = ImplId(ModuleId, Int)

/// Stable implementation method identity.
pub type ImplMethodId = ImplMethodId(ImplId, MethodId)

/// Stable requirement identity owned by a global or implementation.
pub type RequirementId = RequirementId(Int, Int)

/// Stable lexical evidence (`with`) declaration identity.
pub type LexicalEvidenceId = LexicalEvidenceId(ModuleId, Int)

/// Stable type-variable identity allocated in module declaration and binder encounter order.
pub type TypeVariableId = TypeVariableId(ModuleId, Int)

/// Stable law declaration identity.
pub type LawId = LawId(ModuleId, Int)

/// Resolved kind of a type parameter or nominal constructor.
pub type ResolvedKind =
    RKindType
    | RKindEffectRow
    | RKindScope
    | RKindIndex
    | RKindDimension
    | RKindEvent
    | RKindArrow(ResolvedKind, ResolvedKind)

/// Defining record for one `TypeVariableId`.
pub type TypeVarRecord = TypeVarRecord(TypeVariableId, String, ResolvedKind, ByteSpan)

pub kind_equal : (ResolvedKind, ResolvedKind) -> Bool
kind_equal (RKindType, RKindType) = true
kind_equal (RKindEffectRow, RKindEffectRow) = true
kind_equal (RKindScope, RKindScope) = true
kind_equal (RKindIndex, RKindIndex) = true
kind_equal (RKindDimension, RKindDimension) = true
kind_equal (RKindEvent, RKindEvent) = true
kind_equal (RKindArrow(a1, b1), RKindArrow(a2, b2)) = match kind_equal((a1, a2)) {
    true => kind_equal((b1, b2))
    false => false
}
kind_equal _ = false

pub parameter_kinds : List<TypeVarRecord> -> List<ResolvedKind>
parameter_kinds params = match params {
    Nil => Nil
    Cons(param, rest) => {
        let TypeVarRecord(_, _, kind, _) = param
        Cons(kind, parameter_kinds(rest))
    }
}

pub nominal_kind : List<ResolvedKind> -> ResolvedKind
nominal_kind params = match params {
    Nil => RKindType
    Cons(kind, rest) => RKindArrow(kind, nominal_kind(rest))
}

/// One hop in an implementation authorization route.
pub type ImportRouteHop = ImportRouteHop(ModuleId, ModuleId, ByteSpan)

/// One retained implementation fact with its authorization route and deterministic selection ranks.
pub type ImplFact = ImplFact(ImplId, InterfaceId, List<ImportRouteHop>, Int, Int, Int)

/// Exported constructor view inside a body-free `ModuleSummary`.
pub type ConstructorExport = ConstructorExport(String, ConstructorId, NominalId, Bool, ByteSpan)

/// Exported nominal type view (`is_opaque` withholds constructors from importers).
pub type NominalExport = NominalExport(String, NominalId, Bool, List<TypeVarRecord>, List<ConstructorExport>, Bool, ByteSpan)

/// Exported interface method view.
pub type MethodExport = MethodExport(String, MethodId, InterfaceId, ByteSpan)

/// Exported interface view.
pub type InterfaceExport = InterfaceExport(String, InterfaceId, List<TypeVarRecord>, List<MethodExport>, ByteSpan)

/// Exported effect operation view.
pub type OperationExport = OperationExport(String, OperationId, EffectId, ByteSpan)

/// Exported effect view.
pub type EffectExport = EffectExport(String, EffectId, List<TypeVarRecord>, List<OperationExport>, ByteSpan)

/// Exported global function view.
pub type GlobalExport = GlobalExport(String, BinderId, ByteSpan)

/// Exported law view.
pub type LawExport = LawExport(String, LawId, ByteSpan)

/// Immutable, source-body-free dependency export summary consumed by name resolution.
pub type ModuleSummary = ModuleSummary(ModuleId, CanonicalModulePath, List<NominalExport>, List<ConstructorExport>, List<InterfaceExport>, List<MethodExport>, List<EffectExport>, List<GlobalExport>, List<LawExport>, List<ImplFact>)

// --- Identity equality helpers ---

pub module_id_equal : (ModuleId, ModuleId) -> Bool
module_id_equal (ModuleId(a), ModuleId(b)) = I.equal((a, b))

pub binder_id_equal : (BinderId, BinderId) -> Bool
binder_id_equal (BinderId(ma, ia), BinderId(mb, ib)) = match module_id_equal((ma, mb)) {
    true => I.equal((ia, ib))
    false => false
}

pub nominal_id_equal : (NominalId, NominalId) -> Bool
nominal_id_equal (NominalId(ma, ia, la), NominalId(mb, ib, lb)) = match module_id_equal((ma, mb)) {
    true => match I.equal((ia, ib)) {
        true => bool_equal((la, lb))
        false => false
    }
    false => false
}

pub constructor_id_equal : (ConstructorId, ConstructorId) -> Bool
constructor_id_equal (ConstructorId(na, ia), ConstructorId(nb, ib)) = match nominal_id_equal((na, nb)) {
    true => I.equal((ia, ib))
    false => false
}

pub interface_id_equal : (InterfaceId, InterfaceId) -> Bool
interface_id_equal (InterfaceId(ma, ia), InterfaceId(mb, ib)) = match module_id_equal((ma, mb)) {
    true => I.equal((ia, ib))
    false => false
}

pub method_id_equal : (MethodId, MethodId) -> Bool
method_id_equal (MethodId(ia, oa), MethodId(ib, ob)) = match interface_id_equal((ia, ib)) {
    true => I.equal((oa, ob))
    false => false
}

pub effect_id_equal : (EffectId, EffectId) -> Bool
effect_id_equal (EffectId(ma, ia), EffectId(mb, ib)) = match module_id_equal((ma, mb)) {
    true => I.equal((ia, ib))
    false => false
}

pub impl_id_equal : (ImplId, ImplId) -> Bool
impl_id_equal (ImplId(ma, ia), ImplId(mb, ib)) = match module_id_equal((ma, mb)) {
    true => I.equal((ia, ib))
    false => false
}

pub type_var_id_equal : (TypeVariableId, TypeVariableId) -> Bool
type_var_id_equal (TypeVariableId(ma, ia), TypeVariableId(mb, ib)) = match module_id_equal((ma, mb)) {
    true => I.equal((ia, ib))
    false => false
}

bool_equal : (Bool, Bool) -> Bool
bool_equal (true, true) = true
bool_equal (false, false) = true
bool_equal _ = false

// --- Compiler-owned @builtin.* and @ash.prelude summaries ---

z : Unit -> ByteSpan
z () = ByteSpan(0, 0)

mk_opaque_nom : (ModuleId, Int, String) -> NominalExport
mk_opaque_nom (mid, ord, name) = NominalExport(name, NominalId(mid, ord, false), true, Nil, Nil, false, z ())

mk_global : (ModuleId, Int, String) -> GlobalExport
mk_global (mid, ord, name) = GlobalExport(name, BinderId(mid, ord), z ())

/// Compiler-owned `@builtin.integer` summary (`SplitResult`, `Parts`, `Negative`, `split_base256`, `add`, `mul`, `equal`).
pub builtin_integer_summary : Unit -> ModuleSummary
builtin_integer_summary () = {
    let mid = ModuleId(100)
    let split_id = NominalId(mid, 1, false)
    let parts_c = ConstructorExport("Parts", ConstructorId(split_id, 0), split_id, true, z ())
    let neg_c = ConstructorExport("Negative", ConstructorId(split_id, 1), split_id, true, z ())
    let ctors = Cons(parts_c, Cons(neg_c, Nil))
    let noms = Cons(NominalExport("SplitResult", split_id, false, Nil, ctors, false, z ()), Nil)
    let globs = Cons(mk_global((mid, 1, "split_base256")), Cons(mk_global((mid, 2, "add")), Cons(mk_global((mid, 3, "mul")), Cons(mk_global((mid, 4, "equal")), Nil))))
    ModuleSummary(mid, BuiltinModule(Cons("integer", Nil)), noms, ctors, Nil, Nil, Nil, globs, Nil, Nil)
}

/// Compiler-owned `@builtin.bytes` summary.
pub builtin_bytes_summary : Unit -> ModuleSummary
builtin_bytes_summary () = {
    let mid = ModuleId(101)
    let app_id = NominalId(mid, 1, false)
    let rd_id = NominalId(mid, 2, false)
    let c1 = ConstructorExport("BytesAppended", ConstructorId(app_id, 0), app_id, true, z ())
    let c2 = ConstructorExport("InvalidByte", ConstructorId(app_id, 1), app_id, true, z ())
    let c3 = ConstructorExport("ByteAt", ConstructorId(rd_id, 0), rd_id, true, z ())
    let c4 = ConstructorExport("InvalidIndex", ConstructorId(rd_id, 1), rd_id, true, z ())
    let app_ctors = Cons(c1, Cons(c2, Nil))
    let rd_ctors = Cons(c3, Cons(c4, Nil))
    let all_ctors = Cons(c1, Cons(c2, Cons(c3, Cons(c4, Nil))))
    let noms = Cons(NominalExport("AppendResult", app_id, false, Nil, app_ctors, false, z ()), Cons(NominalExport("ReadResult", rd_id, false, Nil, rd_ctors, false, z ()), Nil))
    let globs = Cons(mk_global((mid, 1, "empty")), Cons(mk_global((mid, 2, "length")), Cons(mk_global((mid, 3, "equal")), Cons(mk_global((mid, 4, "append_byte")), Cons(mk_global((mid, 5, "at")), Nil)))))
    ModuleSummary(mid, BuiltinModule(Cons("bytes", Nil)), noms, all_ctors, Nil, Nil, Nil, globs, Nil, Nil)
}

/// Compiler-owned `@builtin.string` summary.
pub builtin_string_summary : Unit -> ModuleSummary
builtin_string_summary () = {
    let mid = ModuleId(102)
    let dec_id = NominalId(mid, 1, false)
    let c1 = ConstructorExport("Decoded", ConstructorId(dec_id, 0), dec_id, true, z ())
    let c2 = ConstructorExport("InvalidUtf8", ConstructorId(dec_id, 1), dec_id, true, z ())
    let ctors = Cons(c1, Cons(c2, Nil))
    let noms = Cons(NominalExport("DecodeResult", dec_id, false, Nil, ctors, false, z ()), Nil)
    let globs = Cons(mk_global((mid, 1, "to_utf8")), Cons(mk_global((mid, 2, "from_utf8")), Cons(mk_global((mid, 3, "byte_length")), Cons(mk_global((mid, 4, "equal")), Nil))))
    ModuleSummary(mid, BuiltinModule(Cons("string", Nil)), noms, ctors, Nil, Nil, Nil, globs, Nil, Nil)
}

/// Compiler-owned `@builtin.foreign` summary (`opaque Address`, `null`, `is_null`, `equal`).
pub builtin_foreign_summary : Unit -> ModuleSummary
builtin_foreign_summary () = {
    let mid = ModuleId(103)
    let noms = Cons(mk_opaque_nom((mid, 1, "Address")), Nil)
    let globs = Cons(mk_global((mid, 1, "null")), Cons(mk_global((mid, 2, "is_null")), Cons(mk_global((mid, 3, "equal")), Nil)))
    ModuleSummary(mid, BuiltinModule(Cons("foreign", Nil)), noms, Nil, Nil, Nil, Nil, globs, Nil, Nil)
}

/// Canonical U32, conversion, and arithmetic type identities.
pub u32_nominals : Unit -> (NominalId, NominalId, NominalId)
u32_nominals () = {
    let mid = ModuleId(104)
    (NominalId(mid, 6, false), NominalId(mid, 18, false), NominalId(mid, 19, false))
}

/// Canonical identities for checked construction, widening, division, and remainder.
pub u32_binders : Unit -> (BinderId, BinderId, BinderId, BinderId)
u32_binders () = {
    let mid = ModuleId(104)
    (BinderId(mid, 11), BinderId(mid, 12), BinderId(mid, 13), BinderId(mid, 14))
}

pub u32_exports : Unit -> (List<NominalExport>, List<ConstructorExport>, List<GlobalExport>)
u32_exports () = {
    let (word, conv, arith) = u32_nominals ()
    let (from_int, to_int, div, rem) = u32_binders ()
    let span = z ()
    let converted = ConstructorExport("U32Converted", ConstructorId(conv, 0), conv, true, span)
    let out_of_range = ConstructorExport("U32OutOfRange", ConstructorId(conv, 1), conv, true, span)
    let value = ConstructorExport("U32Value", ConstructorId(arith, 0), arith, true, span)
    let zero = ConstructorExport("U32ZeroDivisor", ConstructorId(arith, 1), arith, true, span)
    let unrepresentable = ConstructorExport("U32Unrepresentable", ConstructorId(arith, 2), arith, true, span)
    let conversion = Cons(converted, Cons(out_of_range, Nil))
    let arithmetic = Cons(value, Cons(zero, Cons(unrepresentable, Nil)))
    let word_export = NominalExport("U32", word, true, Nil, Nil, false, span)
    let conv_export = NominalExport("U32Conversion", conv, false, Nil, conversion, false, span)
    let arith_export = NominalExport("U32Arithmetic", arith, false, Nil, arithmetic, false, span)
    let a = GlobalExport("u32_from_int", from_int, span)
    let b = GlobalExport("u32_to_int", to_int, span)
    let c = GlobalExport("u32_div", div, span)
    let d = GlobalExport("u32_rem", rem, span)
    (Cons(word_export, Cons(conv_export, Cons(arith_export, Nil))), append((conversion, arithmetic)), Cons(a, Cons(b, Cons(c, Cons(d, Nil)))))
}

/// Compiler-owned `@builtin.machine` summary for the implemented scalar operations.
pub builtin_machine_summary : Unit -> ModuleSummary
builtin_machine_summary () = {
    let mid = ModuleId(104)
    let conv_id = NominalId(mid, 16, false)
    let arith_id = NominalId(mid, 17, false)
    let fail_eid = EffectId(mid, 1)
    let c1 = ConstructorExport("I32Converted", ConstructorId(conv_id, 0), conv_id, true, z ())
    let c2 = ConstructorExport("I32OutOfRange", ConstructorId(conv_id, 1), conv_id, true, z ())
    let c3 = ConstructorExport("I32Value", ConstructorId(arith_id, 0), arith_id, true, z ())
    let c4 = ConstructorExport("I32ZeroDivisor", ConstructorId(arith_id, 1), arith_id, true, z ())
    let c5 = ConstructorExport("I32Unrepresentable", ConstructorId(arith_id, 2), arith_id, true, z ())
    let conv_ctors = Cons(c1, Cons(c2, Nil))
    let arith_ctors = Cons(c3, Cons(c4, Cons(c5, Nil)))
    let all_ctors = Cons(c1, Cons(c2, Cons(c3, Cons(c4, Cons(c5, Nil)))))
    let n1 = Cons(mk_opaque_nom((mid, 1, "I8")), Cons(mk_opaque_nom((mid, 2, "U8")), Cons(mk_opaque_nom((mid, 3, "I16")), Cons(mk_opaque_nom((mid, 4, "U16")), Nil))))
    let n2 = Cons(mk_opaque_nom((mid, 5, "I32")), Cons(mk_opaque_nom((mid, 7, "I64")), Cons(mk_opaque_nom((mid, 8, "U64")), n1)))
    let n3 = Cons(mk_opaque_nom((mid, 9, "ISize")), Cons(mk_opaque_nom((mid, 10, "USize")), Cons(mk_opaque_nom((mid, 11, "F32")), Cons(mk_opaque_nom((mid, 12, "F64")), n2))))
    let n4 = Cons(mk_opaque_nom((mid, 13, "CChar")), Cons(mk_opaque_nom((mid, 14, "CLongLong")), Cons(mk_opaque_nom((mid, 15, "CULongLong")), n3)))
    let noms = Cons(NominalExport("I32Conversion", conv_id, false, Nil, conv_ctors, false, z ()), Cons(NominalExport("I32Arithmetic", arith_id, false, Nil, arith_ctors, false, z ()), n4))
    let effs = Cons(EffectExport("I32Failure", fail_eid, Nil, Nil, z ()), Nil)
    let g1 = Cons(mk_global((mid, 6, "i32_eq")), Cons(mk_global((mid, 7, "i32_checked_add")), Cons(mk_global((mid, 8, "i32_checked_sub")), Cons(mk_global((mid, 9, "i32_checked_mul")), Cons(mk_global((mid, 10, "i32_handle")), Nil)))))
    let globs = Cons(mk_global((mid, 1, "i32_from_int")), Cons(mk_global((mid, 2, "i32_to_int")), Cons(mk_global((mid, 3, "i32_add")), Cons(mk_global((mid, 4, "i32_sub")), Cons(mk_global((mid, 5, "i32_mul")), g1)))))
    let (u32_noms, u32_ctors, u32_globals) = u32_exports ()
    ModuleSummary(mid, BuiltinModule(Cons("machine", Nil)), append((noms, u32_noms)), append((all_ctors, u32_ctors)), Nil, Nil, effs, append((globs, u32_globals)), Nil, Nil)
}

/// Compiler-owned `@builtin.compiler.syntax` summary (opaque handles and structural types).
pub builtin_syntax_summary : Unit -> ModuleSummary
builtin_syntax_summary () = {
    let mid = ModuleId(105)
    let n1 = Cons(mk_opaque_nom((mid, 1, "Token")), Cons(mk_opaque_nom((mid, 2, "Identifier")), Cons(mk_opaque_nom((mid, 3, "ExpressionFragment")), Nil)))
    let n2 = Cons(mk_opaque_nom((mid, 4, "TypeFragment")), Cons(mk_opaque_nom((mid, 5, "PatternFragment")), Cons(mk_opaque_nom((mid, 6, "DeclarationFragment")), n1)))
    let noms = Cons(mk_opaque_nom((mid, 7, "Input")), Cons(mk_opaque_nom((mid, 8, "Origin")), Cons(mk_opaque_nom((mid, 9, "ParseFailure")), n2)))
    ModuleSummary(mid, BuiltinModule(Cons("compiler", Cons("syntax", Nil))), noms, Nil, Nil, Nil, Nil, Nil, Nil, Nil)
}

/// Standard library `@ash.prelude` summary (`Add`, `Mul`, `Equal` interfaces and `Int` impls).
pub ash_prelude_summary : Unit -> ModuleSummary
ash_prelude_summary () = {
    let mid = ModuleId(106)
    let add_if = InterfaceId(mid, 1)
    let mul_if = InterfaceId(mid, 2)
    let eq_if = InterfaceId(mid, 3)
    let m_add = MethodExport("add", MethodId(add_if, 0), add_if, z ())
    let m_mul = MethodExport("mul", MethodId(mul_if, 0), mul_if, z ())
    let m_eq = MethodExport("equal", MethodId(eq_if, 0), eq_if, z ())
    let tv_a = TypeVarRecord(TypeVariableId(mid, 1), "A", RKindType, z ())
    let ifs = Cons(InterfaceExport("Add", add_if, Cons(tv_a, Nil), Cons(m_add, Nil), z ()), Cons(InterfaceExport("Mul", mul_if, Cons(tv_a, Nil), Cons(m_mul, Nil), z ()), Cons(InterfaceExport("Equal", eq_if, Cons(tv_a, Nil), Cons(m_eq, Nil), z ()), Nil)))
    let meths = Cons(m_add, Cons(m_mul, Cons(m_eq, Nil)))
    let impls = Cons(ImplFact(ImplId(mid, 1), add_if, Nil, 0, 0, 0), Cons(ImplFact(ImplId(mid, 2), mul_if, Nil, 0, 0, 0), Cons(ImplFact(ImplId(mid, 3), eq_if, Nil, 0, 0, 0), Nil)))
    ModuleSummary(mid, AshPreludeModule, Nil, Nil, ifs, meths, Nil, Nil, Nil, impls)
}

/// Complete list of compiler-owned `@builtin.*` and `@ash.prelude` summaries.
pub builtin_summaries : Unit -> List<ModuleSummary>
builtin_summaries () = Cons(builtin_integer_summary (), Cons(builtin_bytes_summary (), Cons(builtin_string_summary (), Cons(builtin_foreign_summary (), Cons(builtin_machine_summary (), Cons(builtin_syntax_summary (), Cons(ash_prelude_summary (), Nil)))))))
