"""Finite checks for DN-0098 (Python 3.10+, no dependencies).

This model enumerates authenticated certificate patterns and abstract handoff
transitions. Per-configuration consensus, state verification and historical
cryptographic permissions are premises rather than implemented protocols.
"""

from itertools import combinations, product

N = 4
F = 1
Q = 3
OLD = frozenset(range(N))
# The two alternative successor configurations have disjoint memberships
# from the old configuration and from each other.
SUCCESSORS = (frozenset(range(4, 8)), frozenset(range(8, 12)))


def subsets(items):
    ordered = tuple(sorted(items))
    return (frozenset(values) for size in range(len(ordered) + 1)
            for values in combinations(ordered, size))


def quorums(members):
    return tuple(map(frozenset, combinations(sorted(members), Q)))


def check_overlap():
    for shared in range(N + 1):
        new = frozenset(range(N - shared, 2 * N - shared))
        pairs = tuple(product(quorums(OLD), quorums(new)))
        universe = OLD | new
        stable_cases = 0
        stable_unsafe = 0
        stable_witness = None
        for old_quorum, new_quorum in pairs:
            for faulty in map(frozenset, combinations(sorted(universe), F)):
                stable_cases += 1
                if not (old_quorum & new_quorum) - faulty:
                    stable_unsafe += 1
                    stable_witness = (old_quorum, new_quorum, faulty)
        minimum = min(len(old_quorum & new_quorum) for old_quorum, new_quorum in pairs)
        assert minimum == max(0, 2 * Q - len(universe))
        assert (stable_unsafe == 0) == (2 * Q > len(universe) + F)
        print(f"Shared {shared}: minimum intersection {minimum}, "
              f"{stable_unsafe}/{stable_cases} pairs with no correct intersection")
        if shared == 3:
            assert stable_witness is not None
    # Faults can change between epochs. A common identity must be correct
    # at both times and retain the obligations of the direct-overlap protocol.
    mobile_cases = mobile_unsafe = 0
    for old_quorum, new_quorum in product(quorums(OLD), repeat=2):
        for old_fault, new_fault in product(OLD, repeat=2):
            mobile_cases += 1
            if not (old_quorum & new_quorum) - {old_fault, new_fault}:
                mobile_unsafe += 1
    assert mobile_unsafe
    print(f"Unchanged membership, changing fault identities: "
          f"{mobile_unsafe}/{mobile_cases} pairs lack a continuously correct member")


def old_certificates():
    # Three correct old members can endorse at most one final boundary
    # candidate. The faulty member can endorse both. This abstracts a final
    # consensus phase, not its cross-round implementation.
    for votes in product((None, 0, 1), repeat=N-F):
        for faulty in subsets((0, 1)):
            certified = frozenset(
                candidate for candidate in (0, 1)
                if votes.count(candidate) + (candidate in faulty) >= Q
            )
            assert len(certified) <= 1
            yield votes, faulty, certified


def ready_options(candidate, old_certified, require_anchor):
    # The new correct members may attest only after authenticating the
    # precise old boundary and checking their local state; the faulty one
    # can attest regardless. Removing the guard is a negative control.
    correct = tuple(sorted(SUCCESSORS[candidate]))[:-F]
    faulty = max(SUCCESSORS[candidate])
    possible = tuple(subsets(correct)) if candidate in old_certified or not require_anchor else (frozenset(),)
    for signers in possible:
        yield signers
        yield signers | {faulty}


def check_activation():
    cases = activated = stale_cases = 0
    unanchored_witness = stale_witness = None
    for votes, faulty, old_certified in old_certificates():
        for ready in product(*(ready_options(i, old_certified, True) for i in (0, 1))):
            cases += 1
            active = {i for i in old_certified if len(ready[i]) >= Q}
            assert len(active) <= 1
            assert all(i in old_certified for i in active)
            activated += bool(active)
            for i in active:
                # At least q-f correct replicas persisted the precise anchor.
                assert len(ready[i] - {max(SUCCESSORS[i])}) >= Q-F
        # Unsafe self-activation omits certification by the predecessor, and
        # new signers can accept unanchored readiness. They cannot establish
        # service authority merely by forming their own internal quorum.
        for ready in product(*(ready_options(i, old_certified, False) for i in (0, 1))):
            active = {i for i in (0, 1) if len(ready[i]) >= Q}
            if len(active) == 2:
                unanchored_witness = (old_certified, ready)
                break
        if old_certified:
            # After the certified reconfiguration position, no correct old
            # replica admits a next old-epoch vote. A faulty one can still sign.
            for stale_faulty in subsets((3,)):
                stale_cases += 1
                assert len(stale_faulty) < Q
            # Without the predecessor/epoch guard, honest old replicas can
            # continue their own log alongside a certified successor.
            for stale_signers in quorums(OLD):
                stale_witness = (old_certified, stale_signers)
                break
    assert unanchored_witness is not None and stale_witness is not None
    print(f"Anchored handoff: {cases} receipt patterns, {activated} activations, "
          f"{stale_cases} stale continuation patterns, no conflicting activation")
    print("Self-activation counterexample (old certificates, ready sets):", unanchored_witness)
    print("Unsealed continuation counterexample (old successor, old next-slot quorum):", stale_witness)


def check_historical_trust():
    # The old fault is 0. A previously conflicting round may have authentic
    # precommits from up to f correct replicas in the reference locking proof:
    # f+1 correct conflicting locks would prevent the later genuine decision.
    old_faulty = frozenset((0,))
    correct = OLD - old_faulty
    prior_options = tuple(s for s in subsets(correct) if len(s) <= F)
    safe_cases = unsafe_cases = fully_protected_cases = 0
    full_theft_witness = partial_erasure_witness = None
    for prior in prior_options:
        for protected in subsets(correct):
            for later_compromised in subsets(correct):
                # Abstract forward security: only an unprotected compromised
                # identity can generate additional historical endorsements.
                arbitrary = old_faulty | (later_compromised - protected)
                available_conflicting = prior | arbitrary
                forged = len(available_conflicting) >= Q
                if len(arbitrary) <= F:
                    safe_cases += 1
                    assert not forged
                if protected == correct:
                    fully_protected_cases += 1
                    assert not forged
                if forged:
                    unsafe_cases += 1
                    if not protected and len(later_compromised) == len(correct) and not prior:
                        full_theft_witness = (prior, protected, later_compromised, available_conflicting)
                    if len(protected) == Q-F and prior <= protected and prior:
                        partial_erasure_witness = (prior, protected, later_compromised, available_conflicting)
    assert full_theft_witness is not None and partial_erasure_witness is not None
    print(f"Historical trust: {safe_cases} patterns within original arbitrary-signing bound, "
          f"{fully_protected_cases} with all correct old keys protected, "
          f"{unsafe_cases} patterns permitting a conflicting old certificate")
    print("Full theft (genuine old alternate votes, protected keys, later stolen keys, conflicting signatures):",
          full_theft_witness)
    print("Partial erasure with reused genuine alternate vote:", partial_erasure_witness)


if __name__ == "__main__":
    check_overlap()
    check_activation()
    check_historical_trust()
