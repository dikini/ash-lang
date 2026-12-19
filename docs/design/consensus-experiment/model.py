"""Bounded abstract protocol checks for DN-0096 (Python 3.10+).

No dependency on the Ash compiler. Durable operations are atomic model steps.
Delayed messages are represented by arbitrary scheduling of prepare, issue and
accept transitions. A recorded response can be used after its sender crashes.
Repeated requests that leave state unchanged are omitted from the search.
"""

from collections import deque
from itertools import combinations, product
from typing import NamedTuple

REPLICAS = 3
BALLOTS = (1, 2)
VALUES = (1, 2)
MAJORITY = 2
ALL_ONLINE = (1 << REPLICAS) - 1
MISSING = -1
QUORUMS = tuple(combinations(range(REPLICAS), MAJORITY))


def member(mask, replica):
    return bool(mask & (1 << replica))


def replace_at(items, index, value):
    return items[:index] + (value,) + items[index + 1 :]


class Consensus(NamedTuple):
    online: int
    promises: tuple[int, ...]
    responses: tuple[int, ...]
    proposals: tuple[int, ...]
    acceptances: tuple[int, ...]


INITIAL_CONSENSUS = Consensus(
    ALL_ONLINE, (0,) * REPLICAS, (MISSING,) * (len(BALLOTS) * REPLICAS),
    (0,) * len(BALLOTS), (0,) * len(BALLOTS),
)


def last_accepted(state, replica):
    # Historical acceptance masks are retained for the safety observer.
    return max((b for b in BALLOTS if member(state.acceptances[b - 1], replica)), default=0)


def chosen_values(state):
    return {
        state.proposals[b - 1]
        for b in BALLOTS
        if state.acceptances[b - 1].bit_count() >= MAJORITY
    }


def consensus_steps(state, preserve_prior_value=True):
    for replica in range(REPLICAS):
        yield f"toggle availability of {replica}", state._replace(
            online=state.online ^ (1 << replica)
        )
        if not member(state.online, replica):
            continue
        for ballot in BALLOTS:
            index = (ballot - 1) * REPLICAS + replica
            if ballot > state.promises[replica]:
                yield f"prepare {ballot} at {replica}", state._replace(
                    promises=replace_at(state.promises, replica, ballot),
                    responses=replace_at(state.responses, index, last_accepted(state, replica)),
                )
            if (
                state.proposals[ballot - 1]
                and ballot >= state.promises[replica]
                and not member(state.acceptances[ballot - 1], replica)
            ):
                yield f"accept ballot {ballot} at {replica}", state._replace(
                    promises=replace_at(state.promises, replica, ballot),
                    acceptances=replace_at(
                        state.acceptances, ballot - 1,
                        state.acceptances[ballot - 1] | (1 << replica),
                    ),
                )
    for ballot in BALLOTS:
        if state.proposals[ballot - 1]:
            continue
        for quorum in QUORUMS:
            reports = tuple(state.responses[(ballot - 1) * REPLICAS + i] for i in quorum)
            if MISSING in reports:
                continue
            highest = max(reports)
            # In the negative control the proposer ignores accepted history.
            values = (state.proposals[highest - 1],) if highest and preserve_prior_value else VALUES
            for value in values:
                yield f"issue ballot {ballot} value {value} via {quorum}", state._replace(
                    proposals=replace_at(state.proposals, ballot - 1, value)
                )


def check_consensus_state(state):
    assert len(chosen_values(state)) <= 1
    assert all(value == 0 or value in VALUES for value in state.proposals)
    for replica in range(REPLICAS):
        assert last_accepted(state, replica) <= state.promises[replica]
        for ballot in BALLOTS:
            report = state.responses[(ballot - 1) * REPLICAS + replica]
            if report != MISSING:
                assert report < ballot <= state.promises[replica]
                assert report == 0 or member(state.acceptances[report - 1], replica)
    for ballot in BALLOTS:
        assert not state.acceptances[ballot - 1] or state.proposals[ballot - 1] in VALUES


def check_agreement():
    queue = deque([INITIAL_CONSENSUS])
    seen = {INITIAL_CONSENSUS}
    transitions = chosen = unavailable = 0
    while queue:
        state = queue.popleft()
        check_consensus_state(state)
        chosen += bool(chosen_values(state))
        unavailable += state.online.bit_count() < MAJORITY
        for _, successor in consensus_steps(state):
            # Distinct labeled transitions may reach the same successor.
            transitions += 1
            assert chosen_values(state) <= chosen_values(successor)
            if successor not in seen:
                seen.add(successor)
                queue.append(successor)
    print(f"Agreement: {len(seen)} states, {transitions} transitions; "
          f"{chosen} with a chosen value, {unavailable} without an online majority")


def find_unsafe_trace():
    queue = deque([INITIAL_CONSENSUS])
    parents = {INITIAL_CONSENSUS: None}
    while queue:
        state = queue.popleft()
        if len(chosen_values(state)) > 1:
            trace = []
            while parents[state] is not None:
                state, label = parents[state]
                trace.append(label)
            print("Ignoring prior accepted values produces a split:")
            for label in reversed(trace):
                print(f"  {label}")
            return
        for label, successor in consensus_steps(state, preserve_prior_value=False):
            if successor not in parents:
                parents[successor] = (state, label)
                queue.append(successor)
    raise AssertionError("expected a counterexample to the weakened rule")


# Two requests with fixed identities and increments, possibly repeated in log
# slots. Root log choices are assumed agreed; this is a separate application
# model rather than a multi-instance Paxos implementation.
COMMANDS = (1, 2)
LOG_LENGTH = 2


class Replica(NamedTuple):
    index: int
    total: int
    results: tuple[int, int]


class Replication(NamedTuple):
    online: int
    log: tuple[int, ...]
    replicas: tuple[Replica, ...]


EMPTY_REPLICA = Replica(0, 0, (0, 0))
INITIAL_REPLICATION = Replication(ALL_ONLINE, (), (EMPTY_REPLICA,) * REPLICAS)


def replica_steps(state):
    if len(state.log) < LOG_LENGTH:
        for command in COMMANDS:
            yield state._replace(log=state.log + (command,))
    for replica, local in enumerate(state.replicas):
        yield state._replace(online=state.online ^ (1 << replica))
        if not member(state.online, replica) or local.index == len(state.log):
            continue
        request = state.log[local.index]
        total, results = local.total, local.results
        if results[request - 1] == 0:
            total += request
            results = replace_at(results, request - 1, total)
        # Atomic durable application of the logical state, result and index.
        new_local = Replica(local.index + 1, total, results)
        yield state._replace(replicas=replace_at(state.replicas, replica, new_local))


def check_replication_state(state):
    for replica in state.replicas:
        assert replica.index <= len(state.log)
        prefix = state.log[:replica.index]
        # Independent reference: sum unique request increments, and compute
        # each request's original result using its first occurrence.
        assert replica.total == sum(set(prefix))
        for request in COMMANDS:
            result = sum(set(prefix[:prefix.index(request) + 1])) if request in prefix else 0
            assert replica.results[request - 1] == result
    for left, right in combinations(state.replicas, 2):
        if left.index == right.index:
            assert left == right


def check_replication():
    queue = deque([INITIAL_REPLICATION])
    seen = {INITIAL_REPLICATION}
    transitions = caught_up = duplicates = 0
    while queue:
        state = queue.popleft()
        check_replication_state(state)
        caught_up += len(state.log) == LOG_LENGTH and all(
            replica.index == LOG_LENGTH for replica in state.replicas
        )
        duplicates += len(state.log) > len(set(state.log)) and any(
            replica.index == LOG_LENGTH for replica in state.replicas
        )
        for successor in replica_steps(state):
            transitions += 1
            assert successor.log[:len(state.log)] == state.log
            if successor not in seen:
                seen.add(successor)
                queue.append(successor)
    assert duplicates > 0
    print(f"Replication: {len(seen)} states, {transitions} transitions; "
          f"{caught_up} fully applied, {duplicates} with a repeated applied request")
    # Without a durable request-result cache, applying the log [1, 1]
    # would add 1 twice, although both positions have valid chosen values.
    assert sum((1, 1)) != sum(set((1, 1)))


def check_quorums():
    for failures in (0, 1, 2):
        members = set(range(2 * failures + 1))
        quorums = tuple(map(set, combinations(members, failures + 1)))
        assert all(left & right for left, right in product(quorums, repeat=2))
        for down in combinations(members, failures):
            assert any(quorum <= members - set(down) for quorum in quorums)
    print("Quorum intersection and availability checked for 1, 3 and 5 acceptors")


if __name__ == "__main__":
    check_quorums()
    check_agreement()
    find_unsafe_trace()
    check_replication()
