#!/usr/bin/env python3
"""Finite sequential witness experiment governed by evidence-construction.md.

Owner preparation and completion are atomic and successful in this model.
The owner contracts below are trusted assumptions, not derived semantic laws.
This is not Ash execution, compiler inference, or a proof about failures,
suspension, arbitrary polymorphism, or external resources.
The model API assumes callers do not forge or directly mutate certificate or
issuance fields, or deep-copy the world. Python does not enforce linearity or
provide a security boundary.
"""

from dataclasses import dataclass, field


class Rejected(Exception):
    """The requested certificate or use does not meet the model's checks."""


@dataclass
class Owner:
    live: bool = True


@dataclass
class CaptureState:
    required_entries: int
    remaining: int
    entries: int = 0
    closed: bool = False


@dataclass
class World:
    owners: dict[str, Owner] = field(default_factory=dict)
    trace: list[str] = field(default_factory=list)
    capture: CaptureState | None = None


@dataclass(frozen=True)
class Support:
    # A trusted owner contract: no owner, a fresh owner per branch, or an
    # outside owner shared by every branch. A clone also leaves a template.
    strategy: str
    references: tuple[tuple[str, str], ...] = ()
    # Interpretation of each saved reference at branch entry. All occurrences
    # of a source subject must agree on its selected branch or outside port.
    realization: tuple[tuple[str, str], ...] = ()
    close_witness: bool = True
    close_interpreter: bool = True


@dataclass
class Certificate:
    support: Support
    world: World
    owner: Owner | None = None

    # Aliased certificate handles consult the same capture ledger.
    @property
    def state(self) -> CaptureState:
        assert self.world.capture is not None
        return self.world.capture

    @property
    def remaining(self) -> int:
        return self.state.remaining

    @property
    def entries(self) -> int:
        return self.state.entries

    @property
    def closed(self) -> bool:
        return self.state.closed

    def check_owner(self) -> None:
        key = {"clone": "template", "share": "outside"}.get(self.support.strategy)
        if key is None:
            return
        if self.world.owners.get(key) is not self.owner:
            raise Rejected("capture owner changed")
        if not self.owner.live:
            raise Rejected("capture owner no longer live")

    def enter(self, reply: bool) -> int:
        # All checks precede use, including access to the outside owner.
        if self.closed or self.remaining == 0:
            raise Rejected("no remaining entry")
        self.check_owner()

        # The residual budget is consumed, not copied into each branch.
        self.state.remaining -= 1
        next_id = self.entries
        while f"branch-{next_id}" in self.world.owners:
            next_id += 1
        branch_id = f"branch-{next_id}"
        self.state.entries += 1
        if self.support.strategy == "clone":
            self.world.owners[branch_id] = Owner()
            actual = {name: branch_id for name, _ in self.support.realization}
            assert len(set(actual.values())) == 1
            assert all(self.world.owners[target].live for target in actual.values())
            self.world.trace.append(f"use:{actual['use']}")
        elif self.support.strategy == "share":
            actual = {name: "outside" for name, _ in self.support.realization}
            assert all(self.world.owners[target].live for target in actual.values())
            self.world.trace.append(f"use:{actual['use']}")

        self.world.trace.append("true" if reply else "false")
        answer = 1 if reply else 2
        if self.support.strategy == "clone":
            # The cleanup reference follows the same branch realization.
            cleanup_owner = actual["cleanup"]
            assert self.world.owners[cleanup_owner].live
            self.world.trace.append(f"close:{cleanup_owner}")
            self.world.owners[cleanup_owner].live = False
        return answer

    def close(self) -> None:
        if self.closed or self.entries != self.state.required_entries:
            raise Rejected("close does not satisfy the exact-use policy")
        self.check_owner()
        if self.support.strategy == "clone":
            self.world.trace.append("close:template")
            self.world.owners["template"].live = False
        self.state.closed = True


def construct(support: Support, world: World, *, demand: int, budget: int) -> Certificate:
    """Link trusted contracts and check a finite exact demand before use."""
    if world.capture is not None:
        raise Rejected("capture already issued")
    if demand < 0 or budget < 0 or demand > budget:
        raise Rejected("demand exceeds the available budget")
    if not support.close_witness:
        raise Rejected("retained capture requires close evidence")
    if support.strategy not in {"none", "clone", "share"}:
        raise Rejected("unknown owner contract")
    if support.strategy == "clone" and not support.close_interpreter:
        raise Rejected("missing close interpreter")

    references = dict(support.references)
    realization = dict(support.realization)
    if len(references) != len(support.references) or len(realization) != len(support.realization):
        raise Rejected("duplicate reference occurrence")
    if references.keys() != realization.keys():
        raise Rejected("unlinked reference")

    subject = {"none": None, "clone": "template", "share": "outside"}[support.strategy]
    port = {"none": None, "clone": "branch", "share": "outside"}[support.strategy]
    if support.strategy == "none" and references:
        raise Rejected("resource-free support has owner references")
    if support.strategy != "none":
        if subject not in world.owners or not world.owners[subject].live:
            raise Rejected("owner is not live")
        if "use" not in references or (support.strategy == "clone" and "cleanup" not in references):
            raise Rejected("required occurrence is missing")
        if any(target != subject for target in references.values()):
            raise Rejected("unsupported source owner")
        if any(target != port for target in realization.values()):
            raise Rejected("incompatible aliases or owner strategy")
    owner = world.owners[subject] if subject is not None else None
    world.capture = CaptureState(demand, demand)
    return Certificate(support, world, owner)


def reject(action, expected: str) -> None:
    try:
        action()
    except Rejected as error:
        assert str(error) == expected, str(error)
    else:
        raise AssertionError(f"expected rejection: {expected}")


def main() -> None:
    pure = World(trace=["prefix"])
    cert = construct(Support("none"), pure, demand=2, budget=2)
    left = cert.enter(True)
    assert left == 1
    reject(cert.close, "close does not satisfy the exact-use policy")
    right = cert.enter(False)
    assert right == 2
    assert left + right == 3
    assert cert.remaining == 0
    before = pure.trace.copy()
    reject(lambda: cert.enter(True), "no remaining entry")
    assert pure.trace == before == ["prefix", "true", "false"]
    cert.close()
    reject(cert.close, "close does not satisfy the exact-use policy")
    print("PASS exact two entries, third rejected, choice result 3 and observed trace")

    from copy import copy

    alias_world = World()
    cert = construct(Support("none"), alias_world, demand=2, budget=2)
    alias = copy(cert)
    assert cert.enter(True) == 1 and alias.remaining == 1
    assert alias.enter(False) == 2 and cert.remaining == 0
    reject(lambda: cert.enter(True), "no remaining entry")
    alias.close()
    reject(cert.close, "close does not satisfy the exact-use policy")
    assert alias_world.trace == ["true", "false"]
    print("PASS shallow certificate aliases share one residual ledger")

    clone = Support("clone", (("use", "template"), ("cleanup", "template")),
                    (("use", "branch"), ("cleanup", "branch")))
    owned = World(owners={"template": Owner()})
    cert = construct(clone, owned, demand=2, budget=2)
    assert cert.enter(True) == 1
    assert cert.enter(False) == 2
    assert owned.owners["template"].live
    cert.close()
    assert owned.trace == ["use:branch-0", "true", "close:branch-0",
                           "use:branch-1", "false", "close:branch-1", "close:template"]
    assert not any(owner.live for owner in owned.owners.values())
    print("PASS independent owners: branch references agree and each owner closes once")

    existing = Owner()
    collision = World(owners={"template": Owner(), "branch-0": existing})
    cert = construct(clone, collision, demand=1, budget=1)
    assert cert.enter(True) == 1
    assert collision.owners["branch-0"] is existing and existing.live
    assert collision.trace == ["use:branch-1", "true", "close:branch-1"]
    cert.close()
    assert existing.live
    print("PASS branch allocation preserves an existing branch-0 owner")

    shared = Support("share", (("use", "outside"),), (("use", "outside"),))
    outside = World(owners={"outside": Owner()})
    cert = construct(shared, outside, demand=2, budget=2)
    assert cert.enter(True) + cert.enter(False) == 3
    cert.close()
    assert outside.owners["outside"].live
    assert outside.trace == ["use:outside", "true", "use:outside", "false"]
    expired = World(owners={"outside": Owner()})
    cert = construct(shared, expired, demand=1, budget=1)
    expired.owners["outside"].live = False
    reject(lambda: cert.enter(True), "capture owner no longer live")
    assert expired.trace == [] and cert.remaining == 1
    print("PASS shared outside owner remains live; expired owner rejected before entry")

    issued_world = World(owners={"template": Owner()})
    cert = construct(clone, issued_world, demand=1, budget=1)
    reject(lambda: construct(clone, issued_world, demand=1, budget=1), "capture already issued")
    assert cert.remaining == 1 and issued_world.trace == []
    original = issued_world.owners["template"]
    issued_world.owners["template"] = Owner()
    reject(lambda: cert.enter(True), "capture owner changed")
    assert cert.remaining == 1 and cert.entries == 0 and issued_world.trace == []
    assert original.live and issued_world.owners["template"].live

    for support, key in ((clone, "template"), (shared, "outside")):
        replaced = World(owners={key: Owner()})
        cert = construct(support, replaced, demand=1, budget=1)
        assert cert.enter(True) == 1
        before = replaced.trace.copy()
        replaced.owners[key] = Owner()
        reject(cert.close, "capture owner changed")
        assert replaced.trace == before and cert.remaining == 0 and not cert.closed
    print("PASS duplicate issuance and owner replacement rejected before entry or close")

    invalid_world = World(owners={"template": Owner()})
    bad_alias = Support("clone", clone.references, (("use", "branch"), ("cleanup", "template")))
    reject(lambda: construct(bad_alias, invalid_world, demand=2, budget=2),
           "incompatible aliases or owner strategy")
    no_interpreter = Support("clone", clone.references, clone.realization, close_interpreter=False)
    reject(lambda: construct(no_interpreter, invalid_world, demand=2, budget=2),
           "missing close interpreter")
    reject(lambda: construct(clone, invalid_world, demand=3, budget=2),
           "demand exceeds the available budget")
    assert invalid_world.trace == [] and invalid_world.owners["template"].live
    print("PASS incompatible alias, missing interpreter and excess demand rejected before use")

    no_close = Support("clone", clone.references, clone.realization, close_witness=False)
    reject(lambda: construct(no_close, invalid_world, demand=0, budget=0),
           "retained capture requires close evidence")
    cert = construct(clone, invalid_world, demand=0, budget=0)
    cert.close()
    assert invalid_world.trace == ["close:template"]
    assert not invalid_world.owners["template"].live
    print("PASS zero entries require admitted close and close the retained owner")


if __name__ == "__main__":
    main()
