#!/usr/bin/env python3
"""Bounded experiment governed by section 6 of generic-witness-calculus.md.

This is not Ash execution or a compiler. Component operations and their laws
are trusted inputs. The experiment checks their finite descriptors and traces;
it does not prove those laws or extract descriptors from source programs.
It models successful, sequential runs with value operands, no nested capture,
no suspension or failure, and no mutation except the displayed owner lifecycle.
Branch interpreter checks use the residual stack after each captured owner
frame. Template close uses only the surviving outside interpreter stack in
this bounded model. Demand is the supplied singleton trace, not a certificate
derived from a clause. This is not a general evaluator for OWNER-Return.
Python callers must not forge, mutate, or deep-copy certificates or worlds.
"""

from copy import copy
from dataclasses import dataclass, field, replace


class Rejected(Exception):
    pass


@dataclass(frozen=True)
class Frame:
    kind: str
    name: str
    effect: tuple[str, ...] = ()
    admission: str = ""


def select(stack, effect):
    """Select the nearest exact handler, retaining its admission and prefix."""
    for index, frame in enumerate(stack):
        if frame.kind == "handler" and frame.effect == effect:
            if not frame.admission:
                raise Rejected("missing handler admission")
            return stack[: index + 1], stack[index + 1 :]
    raise Rejected("missing interpreter")


def restore(capture, outer, proposed):
    if proposed != capture + outer:
        raise Rejected("shallow or reordered restoration")
    return proposed


@dataclass(frozen=True)
class Component:
    name: str
    subject: str
    authority: str             # owned in capture, or shared outside
    realization: str           # branch:<subject>, or outside:<subject>
    depends: tuple[str, ...] = ()
    reads: tuple[str, ...] = ()
    writes: tuple[str, ...] = ()
    effect: tuple[str, ...] = ()
    interpreter: str = ""


@dataclass(frozen=True)
class Port:
    name: str
    subject: str
    realization: str


@dataclass(frozen=True)
class Descriptor:
    components: tuple[Component, ...]
    ports: tuple[Port, ...]
    prepare: tuple[str, ...]
    close: tuple[str, ...]
    demand: tuple[str, ...] = ("R", "R", "D", "F")
    policy: tuple[str, ...] = ("R", "R", "D", "F")


@dataclass
class Owner:
    subject: str
    live: bool = True


@dataclass
class Ledger:
    remaining: tuple[str, ...]
    busy: bool = False
    entries: int = 0


@dataclass
class World:
    owners: dict[str, Owner]
    capture: tuple[Frame, ...]
    outside: tuple[Frame, ...]
    requested: tuple[str, ...]
    trace: list[tuple] = field(default_factory=list)
    ledger: Ledger | None = None


def handler_identity(stack, effect):
    capture, _ = select(stack, effect)
    return capture[-1].name


def link(desc, world, capture, outside):
    """One validator for finite components; reject before issuing authority."""
    if capture != world.capture or outside != world.outside:
        raise Rejected("capture does not match selection")
    if select(capture + outside, world.requested) != (capture, outside):
        raise Rejected("capture does not match selection")
    branch_stack = capture + outside
    close_stack = outside
    components = {c.subject: c for c in desc.components}
    if len(components) != len(desc.components):
        raise Rejected("duplicate owner subject")
    if world.ledger is not None:
        raise Rejected("duplicate capture ledger")
    if desc.demand != desc.policy:  # singleton trace languages in this model
        raise Rejected("demand exceeds policy")
    if len(set(desc.prepare)) != len(desc.prepare) or set(desc.prepare) != set(components):
        raise Rejected("invalid preparation schedule")
    owned = {c.subject for c in desc.components if c.authority == "owned"}
    if len(set(desc.close)) != len(desc.close) or set(desc.close) != owned:
        raise Rejected("invalid close schedule")
    if len({p.name for p in desc.ports}) != len(desc.ports):
        raise Rejected("duplicate port")

    for c in desc.components:
        expected = {"owned": "branch:", "outside": "outside:"}.get(c.authority)
        if expected is None or c.realization != expected + c.subject:
            raise Rejected("invalid authority or realization")
        source = c.subject + (":template" if c.authority == "owned" else ":outside")
        if source not in world.owners or not world.owners[source].live:
            raise Rejected("owner unavailable")
        if world.owners[source].subject != c.subject:
            raise Rejected("owner subject mismatch")
        if not set(c.depends) <= components.keys():
            raise Rejected("unresolved dependency")
        if not set(c.reads) <= ({c.subject} | set(c.depends)) or not set(c.writes) <= {c.subject}:
            raise Rejected("unsupported interference")
        for dependency in c.depends:
            if desc.prepare.index(dependency) >= desc.prepare.index(c.subject):
                raise Rejected("invalid preparation order")
            if dependency in owned and c.subject in owned:
                if desc.close.index(c.subject) >= desc.close.index(dependency):
                    raise Rejected("invalid close order")
        if c.effect and c.authority == "owned":
            owner_frame = Frame("owner", c.subject)
            if owner_frame not in capture:
                raise Rejected("missing captured owner frame")
            owner_position = branch_stack.index(owner_frame)
            remaining_stack = branch_stack[owner_position + 1 :]
            if handler_identity(remaining_stack, c.effect) != c.interpreter:
                raise Rejected("wrong branch interpreter")
            if handler_identity(close_stack, c.effect) != c.interpreter:
                raise Rejected("wrong close interpreter")

    actual_close_order = tuple(f.name for f in capture if f.kind == "owner")
    if actual_close_order != desc.close:
        raise Rejected("capture owner order mismatch")

    for port in desc.ports:
        if port.subject not in components or port.realization != components[port.subject].realization:
            raise Rejected("incoherent port realization")

    # Store the actual owner objects as well as their identities, so replacing
    # an owner under the same name cannot silently reuse the certificate.
    subjects = {c.subject: world.owners[c.subject + (":template" if c.authority == "owned" else ":outside")]
                for c in desc.components}
    world.ledger = Ledger(desc.policy)
    return Certificate(desc, world, subjects, capture, outside)


@dataclass
class Certificate:
    descriptor: Descriptor
    world: World
    subjects: dict[str, Owner]
    capture: tuple[Frame, ...]
    outside: tuple[Frame, ...]

    def check(self, action, capture, outside):
        if (capture != self.capture or outside != self.outside or
                capture != self.world.capture or outside != self.world.outside or
                select(capture + outside, self.world.requested) != (capture, outside)):
            raise Rejected("capture does not match selection")
        ledger = self.world.ledger
        if ledger is None or ledger.busy or not ledger.remaining or ledger.remaining[0] != action:
            raise Rejected("action not permitted by residual policy")
        for component in self.descriptor.components:
            name = component.subject + (":template" if component.authority == "owned" else ":outside")
            owner = self.world.owners.get(name)
            if owner is not self.subjects[component.subject] or not owner.live:
                raise Rejected("owner changed or expired")
        return ledger

    def replay(self, reply, capture, outside):
        ledger = self.check("R", capture, outside)
        restore(capture, outside, capture + outside)
        ledger.busy = True  # reserve before branch entry; no re-entry in this model
        branch = {}
        by_subject = {c.subject: c for c in self.descriptor.components}
        for subject in self.descriptor.prepare:
            c = by_subject[subject]
            if c.authority == "outside":
                branch[subject] = subject + ":outside"
            else:
                name = subject + ":branch:" + str(ledger.entries)
                if name in self.world.owners:
                    raise AssertionError("trusted fresh supply exhausted")
                self.world.owners[name] = Owner(subject)
                branch[subject] = name
        targets = {p.name: branch[p.subject] for p in self.descriptor.ports}
        assert targets["p"] == targets["q"]
        self.world.trace.append(("use", targets["p"]))
        # This is an explicit branch trace operation, not exposure of the
        # otherwise internal continuation reply.
        self.world.trace.append(("emit", "true" if reply else "false"))
        for subject in (frame.name for frame in capture if frame.kind == "owner"):
            c = by_subject[subject]
            assert all(self.world.owners[branch[d]].live for d in c.depends)
            if c.depends:  # The example's saved cleanup port is q.
                assert targets["q"] == branch[c.depends[0]]
                assert self.world.owners[targets["q"]].live
            owner = self.world.owners[branch[subject]]
            assert owner.live
            self.world.trace.append(("close", subject, branch[subject]))
            owner.live = False
        ledger.entries += 1
        ledger.remaining = ledger.remaining[1:]
        ledger.busy = False
        return 1 if reply else 2

    def close(self, capture, outside):
        ledger = self.check("D", capture, outside)
        by_subject = {c.subject: c for c in self.descriptor.components}
        for subject in self.descriptor.close:
            c = by_subject[subject]
            assert all(self.subjects[d].live for d in c.depends)
            assert self.subjects[subject].live
            self.world.trace.append(("close", subject, subject + ":template"))
            self.subjects[subject].live = False
        ledger.remaining = ledger.remaining[1:]

    def finish(self, answer):
        ledger = self.world.ledger
        if ledger is None or ledger.busy or ledger.remaining != ("F",):
            raise Rejected("clause cannot finish")
        if any(self.subjects[c.subject].live for c in self.descriptor.components if c.authority == "owned"):
            raise Rejected("outstanding captured owner")
        ledger.remaining = ()
        # The host provides the example's computed answer; this is not an
        # evaluator for the calculus's clause expression or `add` operation.
        self.world.trace.append(("result", answer))


def reject(action, expected):
    try:
        action()
    except Rejected as error:
        assert str(error) == expected, str(error)
    else:
        raise AssertionError("expected rejection: " + expected)


def observable(trace):
    return [(event[0], event[1]) if event[0] != "use" else ("use",)
            for event in trace]


def main():
    ask, other, audit = ("Ask", "Int"), ("Ask", "Bool"), ("Audit",)
    stack = (Frame("let", "pending"), Frame("handler", "crossed", other, "cert-crossed"),
             Frame("handler", "selected", ask, "cert-selected"),
             Frame("handler", "outer", ask, "cert-outer"),
             Frame("handler", "audit", audit, "cert-audit"))
    capture, outside = select(stack, ask)
    assert [f.name for f in capture] == ["pending", "crossed", "selected"]
    assert handler_identity(outside, ask) == "outer"
    restored = restore(capture, outside, capture + outside)
    assert handler_identity(restored, ask) == "selected"
    reject(lambda: restore(capture, outside, capture[:-1] + outside),
           "shallow or reordered restoration")
    reject(lambda: restore(capture, outside, (capture[0], capture[2], capture[1]) + outside),
           "shallow or reordered restoration")
    print("PASS nearest exact selection, outside clause, deep ordered restoration")

    base_capture = capture
    b = Component("dependent", "B", "owned", "branch:B", ("A",), ("A",), ("B",), audit, "audit")
    for authority in ("owned", "outside"):
        owners = (Frame("owner", "B"),)
        if authority == "owned":
            owners += (Frame("owner", "A"),)
        capture = base_capture[:-1] + owners + base_capture[-1:]
        a_target = ("branch:" if authority == "owned" else "outside:") + "A"
        a = Component("provider", "A", authority, a_target, writes=("A",))
        ports = (Port("p", "A", a_target), Port("q", "A", a_target))
        desc = Descriptor((a, b), ports, ("A", "B"), ("B", "A") if authority == "owned" else ("B",))
        aname = "A:template" if authority == "owned" else "A:outside"
        def make_world(saved=capture, outer=outside):
            return World({aname: Owner("A"), "B:template": Owner("B")}, saved, outer, ask)

        world = make_world()

        def after_b(saved, frame):
            position = saved.index(Frame("owner", "B")) + 1
            return saved[:position] + (frame,) + saved[position:]

        bad_alias = replace(desc, ports=(ports[0], replace(ports[1], realization="wrong")))
        reject(lambda: link(bad_alias, world, capture, outside), "incoherent port realization")
        reject(lambda: link(desc, world, capture[:-1], outside), "capture does not match selection")
        audit_frame = Frame("handler", "audit", audit, "cert-audit")
        branch_only = after_b(capture, audit_frame)
        no_close_world = make_world(branch_only, outside[:-1])
        reject(lambda: link(desc, no_close_world, branch_only, outside[:-1]), "missing interpreter")
        other_audit = Frame("handler", "other-audit", audit, "cert-other-audit")
        wrong_branch_capture = after_b(capture, other_audit)
        wrong_branch_world = make_world(wrong_branch_capture, outside)
        reject(lambda: link(desc, wrong_branch_world, wrong_branch_capture, outside),
               "wrong branch interpreter")
        wrong_close_outer = (other_audit,) + outside[:-1]
        wrong_close_world = make_world(branch_only, wrong_close_outer)
        reject(lambda: link(desc, wrong_close_world, branch_only, wrong_close_outer),
               "wrong close interpreter")
        if authority == "owned":
            reject(lambda: link(replace(desc, close=("A", "B")), world, capture, outside),
                   "invalid close order")
            # The proposed schedule respects the dependency, but the actual
            # captured frame order would close its provider first.
            reversed_owners = base_capture[:-1] + tuple(reversed(owners)) + base_capture[-1:]
            reversed_world = make_world(reversed_owners, outside)
            reject(lambda: link(desc, reversed_world, reversed_owners, outside),
                   "capture owner order mismatch")
            assert reversed_world.ledger is None and reversed_world.trace == []
        # A handler already passed when B returns cannot intercept its action.
        inner_capture = (other_audit,) + capture
        inner_world = make_world(inner_capture, outside)
        link(desc, inner_world, inner_capture, outside)
        assert inner_world.trace == []
        assert world.trace == [] and world.ledger is None

        certificate = link(desc, world, capture, outside)
        alias = copy(certificate)
        reject(lambda: link(desc, world, capture, outside), "duplicate capture ledger")
        reject(lambda: certificate.replay(True, capture[:-1], outside), "capture does not match selection")
        assert world.trace == [] and world.ledger.remaining == desc.policy
        first = certificate.replay(True, capture, outside)
        assert alias.world.ledger.remaining == ("R", "D", "F")
        second = alias.replay(False, capture, outside)
        assert first + second == 3
        before = world.trace.copy()
        reject(lambda: certificate.replay(True, capture, outside), "action not permitted by residual policy")
        assert world.trace == before
        certificate.close(capture, outside)
        alias.finish(first + second)
        reject(lambda: certificate.close(capture, outside), "action not permitted by residual policy")
        branch_trace = [("use",), ("emit", "true"), ("close", "B")]
        if authority == "owned":
            branch_trace += [("close", "A")]
        branch_trace += [("use",), ("emit", "false"), ("close", "B")]
        if authority == "owned":
            branch_trace += [("close", "A")]
        expected = branch_trace + [("close", "B")]
        if authority == "owned":
            expected += [("close", "A")]
        expected += [("result", 3)]
        assert observable(world.trace) == expected
        assert world.owners[aname].live == (authority == "outside")
        assert not world.owners["B:template"].live
        print("PASS", authority, "generic linking, two aliases, answer 3 and close trace")

    print("PASS position-specific interpreter, owner order, alias and close checks")


if __name__ == "__main__":
    main()
