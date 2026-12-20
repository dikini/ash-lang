//! Core fragment relocation, linking, and single-boundary independent validation (AD-0006, AD-0007).
import @std.data.list (List, Nil, Cons, append)
import @stage1.core.core as C
import @stage1.core.validate as V

pub join_dialect : (C.CoreDialect, C.CoreDialect) -> C.CoreDialect
join_dialect pair = {
    let (a, b) = pair
    match a {
        C.DialectPure => b
        C.DialectEffectful => C.DialectEffectful
    }
}

pub law JoinDialectCommutative(op : (C.CoreDialect, C.CoreDialect) -> C.CoreDialect) = forall (a : C.CoreDialect, b : C.CoreDialect). op((a, b)) = op((b, a))

pub law JoinDialectAssociative(op : (C.CoreDialect, C.CoreDialect) -> C.CoreDialect) = forall (a : C.CoreDialect, b : C.CoreDialect, c : C.CoreDialect). op((op((a, b)), c)) = op((a, op((b, c))))

pub law JoinDialectIdempotent(op : (C.CoreDialect, C.CoreDialect) -> C.CoreDialect) = forall (a : C.CoreDialect). op((a, a)) = a

pub prove join_dialect_commutative = JoinDialectCommutative(join_dialect)
pub prove join_dialect_associative = JoinDialectAssociative(join_dialect)
pub prove join_dialect_idempotent = JoinDialectIdempotent(join_dialect)

or_bool : (Bool, Bool) -> Bool
or_bool (false, false) = false
or_bool _ = true

join_indices : (C.CoreIndexMetadata, C.CoreIndexMetadata) -> C.CoreIndexMetadata
join_indices (left, right) = {
    let C.CoreIndexMetadata(lv, ls) = left
    let C.CoreIndexMetadata(rv, rs) = right
    C.CoreIndexMetadata(append((lv, rv)), append((ls, rs)))
}

link_loop : (List<C.CoreModuleFragment>, C.CoreDialect, List<C.CoreCtorSig>, List<C.CoreGlobal>, Bool, List<C.CoreForeignSymbol>, List<C.CoreNominalMeta>, C.CoreIndexMetadata) -> C.CoreProgram
link_loop (frags, dialect, ctors, globals, uses_assume, foreign, nominal_meta, indices) = match frags {
    Nil => C.CoreProgram(dialect, ctors, globals, uses_assume, foreign, nominal_meta, indices)
    Cons(frag, rest) => {
        let C.CoreModuleFragment(_, fd, fcs, fgs, fua, fsymbols, fragment_meta, fragment_indices) = frag
        let d2 = join_dialect((dialect, fd))
        let ctors2 = append((ctors, fcs))
        let globals2 = append((globals, fgs))
        let ua2 = or_bool((uses_assume, fua))
        link_loop((rest, d2, ctors2, globals2, ua2, append((foreign, fsymbols)), append((nominal_meta, fragment_meta)), join_indices((indices, fragment_indices))))
    }
}

/// Links dependency-ordered lowered Core fragments into one Core program without re-checking source bodies.
pub link_fragments : List<C.CoreModuleFragment> -> C.CoreProgram
link_fragments frags = link_loop((frags, C.DialectPure, Nil, Nil, false, Nil, Nil, C.empty_index_metadata ()))

/// Links checked Core fragments and runs the independent Core validator once (AD-0007).
pub link_and_validate : (List<C.CoreModuleFragment>, Bool) -> V.ValidationOutcome
link_and_validate (frags, deny_assumed) = V.validate_program((link_fragments(frags), deny_assumed))
