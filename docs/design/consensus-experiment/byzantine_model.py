"""Finite safety checks for DN-0097 (Python 3.10+, no dependencies).

The round model batches votes; every round completes before the next begins.
Correct signers may abstain and selectively receive existing certificates.
The Byzantine signer may endorse both values in either phase. Authentication,
durable signing state and certificate availability are abstract premises.
"""

from itertools import combinations, product
from typing import NamedTuple

HONEST = 3
VALUES = (1, 2)
ABSTAIN = 0
ROUNDS = 3
MAJORITY = 3


def subsets(items):
    return (selected for size in range(len(items) + 1) for selected in combinations(items, size))


def bit(value):
    return 1 << (value - 1)


class State(NamedTuple):
    locks: tuple[tuple[int, int], ...]
    highest_qc: tuple[int, int]
    decided: int


INITIAL = State(((0, 0),) * HONEST, (0, 0), 0)


def admissible(lock, value, highest_qc, keep_locks):
    lock_round, locked_value = lock
    return (
        value == ABSTAIN or not keep_locks or locked_value in (0, value)
        or highest_qc[value - 1] > lock_round
    )


def round_steps(state, round_number, quorum, keep_locks):
    honest_choices = [
        tuple(v for v in (ABSTAIN,) + VALUES if admissible(lock, v, state.highest_qc, keep_locks))
        for lock in state.locks
    ]
    for votes in product(*honest_choices):
        for faulty_prevotes in range(4):
            # The faulty identity counts once per value, even if it endorses both.
            qcs = tuple(
                v for v in VALUES
                if votes.count(v) + bool(faulty_prevotes & bit(v)) >= quorum
            )
            highest = tuple(
                round_number if v in qcs else state.highest_qc[v - 1] for v in VALUES
            )
            eligible = tuple(i for i, v in enumerate(votes) if v in qcs)
            for precommitters in subsets(eligible):
                locks = tuple(
                    (round_number, v) if i in precommitters else state.locks[i]
                    for i, v in enumerate(votes)
                )
                for faulty_precommits in range(4):
                    commits = tuple(
                        v for v in VALUES
                        if sum(votes[i] == v for i in precommitters)
                        + bool(faulty_precommits & bit(v)) >= quorum
                    )
                    decided = state.decided
                    for value in commits:
                        decided |= bit(value)
                    label = (round_number, votes, faulty_prevotes, qcs, precommitters,
                             faulty_precommits, commits)
                    yield label, State(locks, highest, decided)


def explore(quorum, keep_locks, expect_split):
    current = {INITIAL: ()}
    total_states, transitions, justified_unlocks, decided_states = 1, 0, 0, 0
    for round_number in range(1, ROUNDS + 1):
        next_round = {}
        for state, history in current.items():
            for label, successor in round_steps(state, round_number, quorum, keep_locks):
                transitions += 1
                if successor.decided == 3:
                    assert expect_split, (history, label)
                    print(f"Counterexample (quorum={quorum}, retain_locks={keep_locks}):")
                    for step in history + (label,):
                        print("  round, honest prevotes, faulty prevote mask, QCs, "
                              "honest precommitters, faulty precommit mask, commits =", step)
                    return
                if expect_split:
                    next_round.setdefault(successor, history + (label,))
                    continue
                assert state.decided & successor.decided == state.decided
                assert all(new[0] >= old[0] for old, new in zip(state.locks, successor.locks))
                if any(old[1] and value and old[1] != value for old, value in zip(state.locks, label[1])):
                    justified_unlocks += 1
                next_round.setdefault(successor, history + (label,))
        total_states += len(next_round)
        decided_states += sum(bool(state.decided) for state in next_round)
        current = next_round
    assert not expect_split, "weakened protocol should admit a split"
    # The model does reach a nontrivial legal switch justified by a higher QC.
    assert justified_unlocks > 0
    print(f"Locking: {total_states} round-boundary states, {transitions} labeled transitions; "
          f"{decided_states} decided states, {justified_unlocks} transitions with a justified vote change")


def check_quorums():
    comparisons = 0
    for faults in (0, 1, 2):
        members = set(range(3 * faults + 1))
        quorums = tuple(map(set, combinations(members, 2 * faults + 1)))
        for faulty in map(set, combinations(members, faults)):
            assert any(q <= members - faulty for q in quorums)
            for left, right in product(quorums, repeat=2):
                assert len(left - faulty) >= faults + 1
                assert (left & right) - faulty
                comparisons += 1
    print(f"Correct quorum intersection: {comparisons} comparisons for f=0,1,2")


def check_replication_and_replies():
    # Commands 1 and 2 increment by their identity once; repeated identities
    # return the cached original result. Decisions are assumed certified.
    prefix_cases = reply_cases = accepted = 0
    for log in product(VALUES, repeat=2):
        expected = sum(set(log))
        for indices in product(range(len(log) + 1), repeat=HONEST):
            correct_states = tuple(sum(set(log[:index])) for index in indices)
            # An independently materialized prefix reaches the same state and
            # preserves the once-per-request invariant.
            for i, index in enumerate(indices):
                total, seen = 0, set()
                for request in log[:index]:
                    if request not in seen:
                        total += request
                        seen.add(request)
                assert total == correct_states[i]
            for a, b in combinations(range(HONEST), 2):
                if indices[a] == indices[b]:
                    assert correct_states[a] == correct_states[b]
            prefix_cases += 1
            # A correct replica replies only if it applied the entire target
            # prefix, or may withhold. Byzantine replies can be any modeled
            # value, including multiple inconsistent authenticated replies.
            available = tuple((None, expected) if index == len(log) else (None,) for index in indices)
            for honest_replies in product(*available):
                for faulty_replies in subsets(tuple(range(5))):
                    reply_cases += 1
                    for result in range(5):
                        matching = honest_replies.count(result) + (result in faulty_replies)
                        if matching >= 2:  # f+1 distinct identities
                            assert result == expected
                            accepted += 1
    print(f"Replication: {prefix_cases} correct-prefix configurations; "
          f"{reply_cases} reply patterns, {accepted} accepted matching results")


if __name__ == "__main__":
    check_quorums()
    explore(MAJORITY, keep_locks=True, expect_split=False)
    explore(2, keep_locks=True, expect_split=True)
    explore(MAJORITY, keep_locks=False, expect_split=True)
    check_replication_and_replies()
