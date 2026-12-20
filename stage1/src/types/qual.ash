//! Qualification algebra: value usage lattice, scope lifecycle phases, retained support, and authority contracts.
import @builtin.integer as I
import @std.data.list (List, Nil, Cons, append, reverse)
import @stage1.surface.ast as A
import @stage1.resolve.ids as ID

// --- Value usage permission lattice ---

/// Value usage permission ordered `UUnrestricted <= UAffine <= ULinear`
/// (more restrictive values carry fewer permissions).
pub type ValueUsage =
    UUnrestricted
    | UAffine
    | ULinear

pub usage_from_ast : A.UsageQualifier -> ValueUsage
usage_from_ast q = match q {
    A.UsageUnrestricted => UUnrestricted
    A.UsageAffine => UAffine
    A.UsageLinear => ULinear
}

pub usage_allows_drop : ValueUsage -> Bool
usage_allows_drop u = match u {
    UUnrestricted => true
    UAffine => true
    ULinear => false
}

pub usage_allows_copy : ValueUsage -> Bool
usage_allows_copy u = match u {
    UUnrestricted => true
    UAffine => false
    ULinear => false
}

pub usage_equal : (ValueUsage, ValueUsage) -> Bool
usage_equal (a, b) = match a {
    UUnrestricted => match b {
        UUnrestricted => true
        _ => false
    }
    UAffine => match b {
        UAffine => true
        _ => false
    }
    ULinear => match b {
        ULinear => true
        _ => false
    }
}

/// Intersection of value-usage permissions (join in the restrictiveness order).
pub usage_intersect : (ValueUsage, ValueUsage) -> ValueUsage
usage_intersect (a, b) = match a {
    UUnrestricted => b
    UAffine => match b {
        ULinear => ULinear
        _ => UAffine
    }
    ULinear => ULinear
}

/// Whether `a` has at least all permissions required by `b` (`a <= b` in restrictiveness).
pub usage_le : (ValueUsage, ValueUsage) -> Bool
usage_le (a, b) = match a {
    UUnrestricted => true
    UAffine => match b {
        UUnrestricted => false
        UAffine => true
        ULinear => true
    }
    ULinear => match b {
        ULinear => true
        _ => false
    }
}

pub law UsageIntersectComm(f : (ValueUsage, ValueUsage) -> ValueUsage) = forall (a : ValueUsage, b : ValueUsage). f((a, b)) = f((b, a))
pub law UsageIntersectAssoc(f : (ValueUsage, ValueUsage) -> ValueUsage) = forall (a : ValueUsage, b : ValueUsage, c : ValueUsage). f((f((a, b)), c)) = f((a, f((b, c))))
pub law UsageIntersectIdemp(f : (ValueUsage, ValueUsage) -> ValueUsage) = forall (a : ValueUsage). f((a, a)) = a
pub law UsageIntersectUnit(f : (ValueUsage, ValueUsage) -> ValueUsage) = forall (a : ValueUsage). f((UUnrestricted, a)) = a
pub law UsageIntersectAbsorb(f : (ValueUsage, ValueUsage) -> ValueUsage) = forall (a : ValueUsage). f((ULinear, a)) = ULinear

pub prove usage_intersect_comm = UsageIntersectComm(usage_intersect)
pub prove usage_intersect_assoc = UsageIntersectAssoc(usage_intersect)
pub prove usage_intersect_idemp = UsageIntersectIdemp(usage_intersect)
pub prove usage_intersect_unit = UsageIntersectUnit(usage_intersect)
pub prove usage_intersect_absorb = UsageIntersectAbsorb(usage_intersect)

// --- Scope lifecycle phases ---

/// Monotonic lifecycle phase of a lexical `Scope`.
pub type ScopePhase =
    PhaseUnissued
    | PhaseLive
    | PhaseClosed

pub phase_equal : (ScopePhase, ScopePhase) -> Bool
phase_equal (a, b) = match a {
    PhaseUnissued => match b {
        PhaseUnissued => true
        _ => false
    }
    PhaseLive => match b {
        PhaseLive => true
        _ => false
    }
    PhaseClosed => match b {
        PhaseClosed => true
        _ => false
    }
}

/// Monotonic phase order `PhaseUnissued <= PhaseLive <= PhaseClosed`.
pub phase_le : (ScopePhase, ScopePhase) -> Bool
phase_le (a, b) = match a {
    PhaseUnissued => true
    PhaseLive => match b {
        PhaseUnissued => false
        PhaseLive => true
        PhaseClosed => true
    }
    PhaseClosed => match b {
        PhaseClosed => true
        _ => false
    }
}

pub phase_le_antisym_check : (ScopePhase, ScopePhase) -> Bool
phase_le_antisym_check (a, b) = match phase_le((a, b)) {
    true => match phase_le((b, a)) {
        true => phase_equal((a, b))
        false => true
    }
    false => true
}

pub phase_le_trans_check : (ScopePhase, ScopePhase, ScopePhase) -> Bool
phase_le_trans_check (a, b, c) = match phase_le((a, b)) {
    true => match phase_le((b, c)) {
        true => phase_le((a, c))
        false => true
    }
    false => true
}

pub law PhaseLeRefl(f : (ScopePhase, ScopePhase) -> Bool) = forall (a : ScopePhase). f((a, a)) = true
pub law PhaseLeAntisym(f : (ScopePhase, ScopePhase) -> Bool) = forall (a : ScopePhase, b : ScopePhase). f((a, b)) = true
pub law PhaseLeTrans(f : (ScopePhase, ScopePhase, ScopePhase) -> Bool) = forall (a : ScopePhase, b : ScopePhase, c : ScopePhase). f((a, b, c)) = true

pub prove phase_le_refl = PhaseLeRefl(phase_le)
pub prove phase_le_antisym = PhaseLeAntisym(phase_le_antisym_check)
pub prove phase_le_trans = PhaseLeTrans(phase_le_trans_check)

// --- Scope atoms, support atoms, and authority contracts ---

pub type ScopeAtom =
    ScopeNominal(ID.NominalId)
    | ScopeVar(ID.TypeVariableId)
    | ScopeMeta(Int)

pub type SupportAtom =
    SupScope(ScopeAtom)
    | SupTypeParam(ID.TypeVariableId)
    | SupTypeMeta(Int)

pub type AuthorityStep = AuthorityStep(ScopeAtom, ScopePhase, ScopePhase)

pub type AuthorityContract = AuthorityContract(List<AuthorityStep>, List<(ScopeAtom, ScopeAtom)>)

pub empty_authority : Unit -> AuthorityContract
empty_authority () = AuthorityContract(Nil, Nil)

pub is_empty_authority : AuthorityContract -> Bool
is_empty_authority c = match c {
    AuthorityContract(Nil, Nil) => true
    _ => false
}

pub scope_atom_equal : (ScopeAtom, ScopeAtom) -> Bool
scope_atom_equal (a, b) = match a {
    ScopeNominal(na) => match b {
        ScopeNominal(nb) => ID.nominal_id_equal((na, nb))
        _ => false
    }
    ScopeVar(va) => match b {
        ScopeVar(vb) => ID.type_var_id_equal((va, vb))
        _ => false
    }
    ScopeMeta(ma) => match b {
        ScopeMeta(mb) => I.equal((ma, mb))
        _ => false
    }
}

pub support_atom_equal : (SupportAtom, SupportAtom) -> Bool
support_atom_equal (a, b) = match a {
    SupScope(sa) => match b {
        SupScope(sb) => scope_atom_equal((sa, sb))
        _ => false
    }
    SupTypeParam(ta) => match b {
        SupTypeParam(tb) => ID.type_var_id_equal((ta, tb))
        _ => false
    }
    SupTypeMeta(ea) => match b {
        SupTypeMeta(eb) => I.equal((ea, eb))
        _ => false
    }
}

pub authority_step_equal : (AuthorityStep, AuthorityStep) -> Bool
authority_step_equal (AuthorityStep(sa, pa1, pa2), AuthorityStep(sb, pb1, pb2)) = match scope_atom_equal((sa, sb)) {
    false => false
    true => match phase_equal((pa1, pb1)) {
        false => false
        true => phase_equal((pa2, pb2))
    }
}

pub support_contains : (SupportAtom, List<SupportAtom>) -> Bool
support_contains (atom, xs) = match xs {
    Nil => false
    Cons(x, rest) => match support_atom_equal((atom, x)) {
        true => true
        false => support_contains((atom, rest))
    }
}

pub support_dedup : List<SupportAtom> -> List<SupportAtom>
support_dedup xs = reverse(support_dedup_acc((xs, Nil)))

support_dedup_acc : (List<SupportAtom>, List<SupportAtom>) -> List<SupportAtom>
support_dedup_acc (xs, acc) = match xs {
    Nil => acc
    Cons(x, rest) => match support_contains((x, acc)) {
        true => support_dedup_acc((rest, acc))
        false => support_dedup_acc((rest, Cons(x, acc)))
    }
}

pub support_subset : (List<SupportAtom>, List<SupportAtom>) -> Bool
support_subset (sub, sup) = match sub {
    Nil => true
    Cons(x, rest) => match support_contains((x, sup)) {
        true => support_subset((rest, sup))
        false => false
    }
}

pub support_set_equal : (List<SupportAtom>, List<SupportAtom>) -> Bool
support_set_equal (a, b) = match support_subset((a, b)) {
    true => support_subset((b, a))
    false => false
}

pub support_union : (List<SupportAtom>, List<SupportAtom>) -> List<SupportAtom>
support_union (a, b) = support_dedup(append((a, b)))

step_in_list : (AuthorityStep, List<AuthorityStep>) -> Bool
step_in_list (s, xs) = match xs {
    Nil => false
    Cons(x, rest) => match authority_step_equal((s, x)) {
        true => true
        false => step_in_list((s, rest))
    }
}

steps_subset : (List<AuthorityStep>, List<AuthorityStep>) -> Bool
steps_subset (a, b) = match a {
    Nil => true
    Cons(x, rest) => match step_in_list((x, b)) {
        true => steps_subset((rest, b))
        false => false
    }
}

apart_pair_equal : ((ScopeAtom, ScopeAtom), (ScopeAtom, ScopeAtom)) -> Bool
apart_pair_equal ((a1, a2), (b1, b2)) = match scope_atom_equal((a1, b1)) {
    true => scope_atom_equal((a2, b2))
    false => match scope_atom_equal((a1, b2)) {
        true => scope_atom_equal((a2, b1))
        false => false
    }
}

pub apart_in_list : ((ScopeAtom, ScopeAtom), List<(ScopeAtom, ScopeAtom)>) -> Bool
apart_in_list (p, xs) = match xs {
    Nil => false
    Cons(x, rest) => match apart_pair_equal((p, x)) {
        true => true
        false => apart_in_list((p, rest))
    }
}

apart_subset : (List<(ScopeAtom, ScopeAtom)>, List<(ScopeAtom, ScopeAtom)>) -> Bool
apart_subset (a, b) = match a {
    Nil => true
    Cons(x, rest) => match apart_in_list((x, b)) {
        true => apart_subset((rest, b))
        false => false
    }
}

pub authority_equal : (AuthorityContract, AuthorityContract) -> Bool
authority_equal (AuthorityContract(sa, aa), AuthorityContract(sb, ab)) = match steps_subset((sa, sb)) {
    false => false
    true => match steps_subset((sb, sa)) {
        false => false
        true => match apart_subset((aa, ab)) {
            true => apart_subset((ab, aa))
            false => false
        }
    }
}
