//! Core fragment relocation, linking, and single-boundary independent validation (AD-0006, AD-0007).
import @std.data.list (List, Nil, Cons, append)
import @stage1.core.core as C
import @stage1.core.validate as V

join_dialect : (C.CoreDialect, C.CoreDialect) -> C.CoreDialect
join_dialect (C.DialectPure, C.DialectPure) = C.DialectPure
join_dialect _ = C.DialectEffectful

or_bool : (Bool, Bool) -> Bool
or_bool (false, false) = false
or_bool _ = true

link_loop : (List<C.CoreModuleFragment>, C.CoreDialect, List<C.CoreCtorSig>, List<C.CoreGlobal>, Bool) -> C.CoreProgram
link_loop (frags, dialect, ctors, globals, uses_assume) = match frags {
    Nil => C.CoreProgram(dialect, ctors, globals, uses_assume)
    Cons(frag, rest) => {
        let C.CoreModuleFragment(_, fd, fcs, fgs, fua) = frag
        let d2 = join_dialect((dialect, fd))
        let ctors2 = append((ctors, fcs))
        let globals2 = append((globals, fgs))
        let ua2 = or_bool((uses_assume, fua))
        link_loop((rest, d2, ctors2, globals2, ua2))
    }
}

/// Links dependency-ordered lowered Core fragments into one Core program without re-checking source bodies.
pub link_fragments : List<C.CoreModuleFragment> -> C.CoreProgram
link_fragments frags = link_loop((frags, C.DialectPure, Nil, Nil, false))

/// Links checked Core fragments and runs the independent Core validator once (AD-0007).
pub link_and_validate : (List<C.CoreModuleFragment>, Bool) -> V.ValidationOutcome
link_and_validate (frags, deny_assumed) = V.validate_program((link_fragments(frags), deny_assumed))
