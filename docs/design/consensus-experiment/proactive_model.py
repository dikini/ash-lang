"""Finite checks for DN-0099 (Python 3.10+, no dependencies).

This is an abstract exposure, recovery and sharing model, not a proactive
cryptographic or mobile Byzantine consensus implementation. Cryptographic
freshness, protection, fencing, and certified state are supplied as premises.
"""

from collections import deque
from itertools import combinations, product
from typing import NamedTuple

NODES = frozenset(range(4))
F = 1
Q = 3
PERIODS = 3
QUORUMS = tuple(map(frozenset, combinations(sorted(NODES), Q)))


def lacks_correct_intersection(exposed):
    return any(not (left & right) - exposed for left, right in product(QUORUMS, repeat=2))


def check_exposures():
    traces = static_split = static_forge = stale_history_forge = 0
    renewed_split = retained_history_split = 0
    witness = None
    # One actively controlled replica (or none) per period. Compromise copies
    # its credential. Secure independent renewal prevents old copies from
    # authorizing the current domain; stale backups allow later exposure of
    # earlier domains. The adversary never gives up a copied credential.
    for targets in product((None,) + tuple(sorted(NODES)), repeat=PERIODS):
        traces += 1
        static_exposed = frozenset(i for i in targets if i is not None)
        fresh_exposed = tuple(frozenset() if target is None else frozenset((target,)) for target in targets)
        retained_exposed = tuple(
            frozenset(i for i in targets[period:] if i is not None)
            for period in range(PERIODS)
        )
        static_split += lacks_correct_intersection(static_exposed)
        static_forge += len(static_exposed) >= Q
        renewed_split += any(lacks_correct_intersection(s) for s in fresh_exposed)
        retained_history_split += any(lacks_correct_intersection(s) for s in retained_exposed)
        stale_history_forge += any(len(s) >= Q for s in retained_exposed)
        assert all(len(s) <= F for s in fresh_exposed)
        if len(static_exposed) >= Q:
            witness = targets
    assert not renewed_split and witness is not None
    print(f"Exposure: {traces} compromise schedules; static credentials lose correct "
          f"intersection in {static_split}, permit forged quorums in {static_forge}")
    print(f"Fresh isolated domains: {renewed_split} lost intersections; retained backups "
          f"break historical intersection in {retained_history_split}, "
          f"permit a forged old quorum in {stale_history_forge}")
    print(f"Static-key accumulation witness: {witness}")


class Recovery(NamedTuple):
    fenced: bool
    clean: bool
    certified_state: bool
    fresh_key: bool
    boundary: bool
    active: bool


START = Recovery(False, False, False, False, False, False)


def recovery_steps(state, require_all):
    if state.active:
        return
    if not state.fenced:
        yield "fence", state._replace(fenced=True)
    if state.fenced and not state.clean:
        yield "restore code", state._replace(clean=True)
    if state.clean and not state.certified_state:
        yield "verify state", state._replace(certified_state=True)
    if state.clean and not state.fresh_key:
        yield "fresh key", state._replace(fresh_key=True)
    if state.fenced and not state.boundary:
        yield "certified boundary", state._replace(boundary=True)
    if all(state[:5]) or (not require_all and state.clean):
        yield "activate", state._replace(active=True)
    # Interrupted recovery loses its local positive restoration evidence,
    # preserves fencing and responsibility, and cannot activate by itself.
    if state.fenced and any(state[1:5]):
        yield "interrupted recovery", Recovery(True, False, False, False, False, False)


def check_recovery(require_all):
    seen = {START: ()}
    queue = deque([START])
    transitions = active = 0
    while queue:
        state = queue.popleft()
        if state.active:
            active += 1
            if not all(state[:5]):
                assert not require_all
                print("Unsafe early activation:", " -> ".join(seen[state]))
                return
        for label, successor in recovery_steps(state, require_all):
            transitions += 1
            if successor not in seen:
                seen[successor] = seen[state] + (label,)
                queue.append(successor)
    assert require_all and active > 0
    print(f"Guarded recovery: {len(seen)} states, {transitions} transitions, {active} active state")


def check_availability():
    cases = ready = 0
    subsets = tuple(frozenset(s) for size in range(len(NODES)+1)
                    for s in combinations(sorted(NODES), size))
    for bad in (frozenset(), *(frozenset((i,)) for i in NODES)):
        for repairing in subsets:
            eligible = NODES - (bad | repairing)
            count_sufficient = len(NODES) - len(bad | repairing) >= Q
            assert count_sufficient == any(q <= eligible for q in QUORUMS)
            cases += 1
            ready += count_sufficient
    print(f"Potential correct quorum during recovery: {ready}/{cases} fault/repair patterns")


FIELD = 5
POSITIONS = (1, 2, 3)


def evaluate(poly, point):
    return sum(coefficient * point**degree for degree, coefficient in enumerate(poly)) % FIELD


def check_shares():
    # A toy Shamir-style sharing with threshold 3, over F_5. Shares at
    # positions 1, 2, 3 are observed in three different generations. The
    # honest refresh randomizes both nonconstant coefficients independently;
    # no refresh coefficients are disclosed in the secure profile.
    polynomials = tuple(product(range(FIELD), repeat=3))
    by_secret = {secret: tuple(p for p in polynomials if p[0] == secret)
                 for secret in range(FIELD)}
    cases = static_unique = fresh_all = 0
    for observed in product(range(FIELD), repeat=len(POSITIONS)):
        static = {p[0] for p in polynomials
                  if tuple(evaluate(p, point) for point in POSITIONS) == observed}
        assert len(static) == 1
        static_unique += 1
        counts = []
        for secret, candidates in by_secret.items():
            # Number of polynomial sequences with this secret and observations,
            # using independence instead of enumerating all 25^3 sequences.
            multiplicity = 1
            for point, value in zip(POSITIONS, observed):
                multiplicity *= sum(evaluate(p, point) == value for p in candidates)
            counts.append(multiplicity)
        assert len(set(counts)) == 1 and counts[0] > 0
        fresh_all += 1
        cases += 1
    # Algebraic preservation for every polynomial and zero-constant refresh.
    refreshes = tuple((0, a, b) for a, b in product(range(FIELD), repeat=2))
    refresh_cases = 0
    for old, delta in product(polynomials, refreshes):
        new = tuple((a+b) % FIELD for a, b in zip(old, delta))
        assert new[0] == old[0]
        for point in POSITIONS:
            assert evaluate(new, point) == (evaluate(old, point) + evaluate(delta, point)) % FIELD
        refresh_cases += 1
    # Publicly known refresh deltas defeat this independence: an adversary
    # normalizes observations back to the original polynomial by subtraction.
    original = (2, 4, 1)
    deltas = ((0, 0, 0), (0, 1, 3), (0, 2, 4))
    observed = tuple((evaluate(original, point) + evaluate(delta, point)) % FIELD
                     for point, delta in zip(POSITIONS, deltas))
    normalized = tuple((value - evaluate(delta, point)) % FIELD
                       for point, value, delta in zip(POSITIONS, observed, deltas))
    recovered = {p[0] for p in polynomials
                 if tuple(evaluate(p, point) for point in POSITIONS) == normalized}
    assert recovered == {original[0]}
    print(f"Toy sharing: {cases} observation vectors; static sharing identifies the secret in "
          f"{static_unique}, independent refresh leaves all secrets equally possible in {fresh_all}")
    print(f"Secret-preserving refresh: {refresh_cases} polynomial pairs; known refresh deltas recover secret {original[0]}")


if __name__ == "__main__":
    check_exposures()
    check_recovery(require_all=True)
    check_recovery(require_all=False)
    check_availability()
    check_shares()
