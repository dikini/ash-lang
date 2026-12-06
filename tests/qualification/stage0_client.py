#!/usr/bin/env python3
"""Exercise the split workflow and checked hole contexts through MCP Inspector."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shlex
import subprocess
import time

PROVIDER = """import @builtin.integer as I
import trust as Trust
pub split : Int -> I.SplitResult ensures match result {
    I.Parts((q, r)) => arg = I.add((I.mul((256, q)), r)) and 0 <= q and 0 <= r and r < 256
    I.Negative => arg < 0
}
split input = ?body
pub faulty : Int -> I.SplitResult
faulty input = faulty_impl(input)
faulty_impl : Int -> I.SplitResult
faulty_impl input = I.Parts((0, 0))
"""
ENTRY = """import @builtin.integer as I
import provider as P
main : Unit -> Int ensures result = 257
main () = match P.split(257) {
    I.Parts((q, r)) => I.add((I.mul((256, q)), r))
    I.Negative => 0
}
"""
TRUST = """pub trusted : Unit -> Int
trusted () = 0
"""
ASSUMED = """private_obligation : Unit -> Int ensures result = 99 by unsafe assume
private_obligation () = 0
pub trusted : Unit -> Int
trusted () = private_obligation(())
"""
BAD_FILL = "I.Parts((0, 0))"
GOOD_FILL = "I.split_base256(input)"
ASSUMED_FILL = "{\n    unsafe assume false\n    I.Parts((0, 0))\n}"
SEED = "9f26531f2a76e85b"
FIXTURE = {"kind": "fixture",
           "expected": {"kind": "result", "value": "257", "value_type": "Int"}}
SCOPE_PROVIDERS = ("scoped_native.ash", "scoped_resource.ash")
SCOPE_ENTRIES = {
    "scope-live": """import scoped_resource as R
main : Unit -> Unit
main () = scope<S> {
    let (owner, view) : (R.Ready<S>, R.View<S>) = R.acquire(())
    ?body
}
""",
    "scope-closed": """import scoped_resource as R
main : Unit -> Unit
main () = scope<S> {
    let (owner, view) : (R.Ready<S>, R.View<S>) = R.acquire(())
    let closed : Unit = R.close(owner)
    ?body
}
""",
    "scope-fresh": """main : Unit -> Unit
main () = scope<S> {
    scope<S> {
        ?body
    }
}
""",
    "scope-linear": """linear type Ticket = Ticket(Int)
spend : Ticket -> Int
spend (Ticket(amount)) = amount
pick : Ticket -> Int
pick ticket = scope<S> {
    let carried : Ticket = ticket
    ?body
}
main : Unit -> Int
main () = pick(Ticket(17))
""",
}

CONTEXT_SOURCES = {
    "guarded_provider.ash": "pub guarded : Bool -> Int requires arg\nguarded ready = 42\n",
    "call-goal.ash": """import guarded_provider as P
main : Unit -> Int
main () = P.guarded({
    ?choice
})
""",
}
for context, prefix in (
    ("premise-active", "    unsafe assume 0 <= selected\n"),
    ("premise-expired", "    let finished = {\n        unsafe assume 0 <= selected\n        ()\n    }\n"),
):
    CONTEXT_SOURCES[f"{context}.ash"] = (
        "no prelude\nprobe : Int -> Unit\nprobe input = {\n    let selected = input\n"
        f"{prefix}    ?tail\n}}\nmain : Unit -> Unit\nmain () = ()\n"
    )

REPLAY_CASES = {
    "plan": ("""import plan as PlanApi
pick : Unit -> PlanApi.Plan<[PlanApi.Close]>
pick () = {
    let full = PlanApi.example(())
    let (prefix, suffix) = PlanApi.split(full)
    ?body
}
main : Unit -> Int
main () = PlanApi.value(pick(()))
""", ["PlanApi.stripRead(full)", "suffix"], "17"),
    "row": ("""interface IFailure<H, A> {
    fail : (H, Unit) -> A
}
effect Failure handler<H, A> uses IFailure<H, A>
impl IFailure<Unit -> Int, Int> {
    fail (on_error, value) = on_error value
}
fallback : Unit -> Int
fallback () = 42
identity : Int -> Int
identity n = n
run : ((Unit -> Int, Int -> Int) -> Int) -> Int
run body = body (fallback, identity)
fn main(ignored : Unit) -> Int {
    ?body
}
""", [
        "perform Failure.fail (())",
        "handle (Failure) using (run) {\n    let _ : Int = perform Failure.fail (())\n    0\n}",
    ], "42"),
}
LAW_PROVIDER = """import @builtin.integer as I
pub law Associative<A>(op : (A, A) -> A) = forall (x : A, y : A, z : A). op(op(x, y), z) = op(x, op(y, z))
pub interface Combine<A> {
    combine : (A, A) -> A
    law Associative<A>(combine)
}
pub impl Combine<Int> {
    combine (left, right) = BODY
}
"""

def integer(value):
    return {"kind": "int", "value": str(value)}


def property_request(subject, minimum="1", maximum="65536", **fields):
    return {
        "kind": "property",
        "property": {"kind": "contract", "declaration": "provider.split"},
        "subject": subject,
        "generator": {"kind": "integer_range", "minimum": minimum, "maximum": maximum},
        "shrinker": "structural",
        "cases": 8,
        "shrink_steps": 32,
        **fields,
    }


def write_json(path, data):
    path.write_text(json.dumps(data, indent=2) + "\n")


def checksum(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def unwrap(invocation):
    while isinstance(invocation, dict):
        if "schema_version" in invocation and "coverage" in invocation:
            return invocation
        if invocation.get("structuredContent"):
            return invocation["structuredContent"]
        if invocation.get("content"):
            for block in invocation["content"]:
                if block.get("type") == "text":
                    try:
                        return json.loads(block["text"])
                    except (KeyError, json.JSONDecodeError):
                        continue
        invocation = invocation.get("result")
    raise AssertionError("MCP response has no Ash tooling payload")


def check_scope_inspections(workspace, call, test):
    inspected = {}
    for case in (*SCOPE_ENTRIES, "scope-linked"):
        entry = workspace / f"{case}.ash"
        skeleton = call(f"{case}-skeleton", "check_skeleton", {"entry": entry.name})
        assert skeleton["status"] == "incomplete" and skeleton["revision"], skeleton
        reached, = skeleton["holes"]
        selector = {"file": str(entry), "offset": entry.read_bytes().index(b"?body"),
                    "label": "body"}
        assert {key: reached[key] for key in selector} == selector, reached
        revision = skeleton["revision"]
        report = call(f"{case}-inspect", "inspect_hole",
                      {"revision": revision, "hole": selector, "expanded": True})
        assert report["status"] == "checked" and report["revision"] == revision, report
        hole, = report["holes"]
        assert {key: hole[key] for key in selector} == selector, hole
        inspected[case] = {"revision": revision, "hole": selector, "request": hole["request"]}

    for case, phase, binding_name in (("scope-live", "Live", "owner"),
                                      ("scope-closed", "Closed", "view")):
        request = inspected[case]["request"]
        scope, = request["obligations"]["scope_phases"]
        assert scope["phase"] == phase, request
        binding = next(item for item in request["bindings"] if item["name"] == binding_name)
        assert scope["scope"] and scope["scope"] in binding["retained_support"], request

    fresh = inspected["scope-fresh"]["request"]["obligations"]
    outer, inner = fresh["scope_phases"]
    assert outer["phase"] == inner["phase"] == "Unissued", fresh
    assert outer["scope"] and inner["scope"] and outer["scope"] != inner["scope"], fresh
    pair, = fresh["scope_apartness"]
    assert len(pair) == 2 and set(pair) == {outer["scope"], inner["scope"]}, fresh
    linear = inspected["scope-linear"]
    bindings = {binding["name"]: binding for binding in linear["request"]["bindings"]}
    assert bindings["ticket"]["residual_use"] == "no_further_use", bindings
    assert bindings["carried"]["residual_use"] == "exactly_once", bindings
    trials = call("scope-linear-candidates", "check_candidates", {
        "revision": linear["revision"], "hole": linear["hole"],
        "candidates": ["0", "spend(carried)"],
    })
    assert [trial["status"] for trial in trials["trials"]] == ["rejected", "checked"], trials
    linear["selection"] = trials["selection"]
    selected = call("scope-linear-replay", "check_skeleton", {
        "entry": "scope-linear.ash", "replay": trials["selection"],
    })
    assert selected["status"] == "checked", selected
    observed = test("scope-linear-fixture", selected["revision"], {
        "kind": "fixture", "expected": {"kind": "result", "value": "17", "value_type": "Int"},
    })
    assert observed["test"]["status"] == "passed", observed
    linear["selected_revision"] = selected["revision"]
    linear["test"] = observed["test"]

    linked = inspected["scope-linked"]
    finish = next(binding for binding in linked["request"]["bindings"] if binding["name"] == "finish")
    assert not finish["copy"] and not finish["drop"] and finish["retained_support"], finish
    trials = call("scope-linked-candidates", "check_candidates", {
        "revision": linked["revision"], "hole": linked["hole"],
        "candidates": ["F.null(())", "finish(())"],
    })
    assert [trial["status"] for trial in trials["trials"]] == ["rejected", "checked"], trials
    assert trials["trials"][0]["diagnostics"][0]["reason"] == "type.value-usage", trials
    selected = call("scope-linked-replay", "check_skeleton", {
        "entry": "scope-linked.ash", "replay": trials["selection"],
    })
    assert selected["status"] == "checked", selected
    linked["selection"] = trials["selection"]
    linked["selected_revision"] = selected["revision"]
    return inspected


def check_contract_inspections(workspace, call, test):
    def inspect(case, label):
        entry = workspace / f"{case}.ash"
        opened = call(f"{case}-skeleton", "check_skeleton", {"entry": entry.name})
        assert opened["status"] == "incomplete" and opened["revision"], opened
        [hole] = opened["holes"]
        selector = {"file": str(entry), "offset": entry.read_bytes().index(f"?{label}".encode()),
                    "label": label}
        assert {key: hole[key] for key in selector} == selector, hole
        target = {"revision": opened["revision"], "hole": selector}
        inspected = call(f"{case}-inspect", "inspect_hole", target)
        assert inspected["status"] == "checked" and inspected["revision"] == opened["revision"], inspected
        return target, inspected["holes"][0]["request"]["obligations"]

    results = {}
    for case in ("premise-active", "premise-expired"):
        target, obligations = inspect(case, "tail")
        premises = obligations["active_scoped_assumptions"]
        checked = call(f"{case}-candidates", "check_candidates", {**target, "candidates": ["()"]})
        [trial] = checked["trials"]
        assert trial["status"] == "checked", checked
        [notice] = trial["notices"]
        assert notice["code"] == "contract.assumed", notice
        if case == "premise-active":
            [premise] = premises
            assert premise["proposition"] == "0 <= selected", premise
            assert premise["identity"] == notice["identity"], (premise, notice)
            assert premise["proposition_range"][0] == notice["offset"], (premise, notice)
        else:
            assert premises == [], premises
        results[case] = {"premises": premises, "completed_notice": notice}

    target, obligations = inspect("call-goal", "choice")
    goal = obligations["pending_call_precondition"]
    assert Path(goal["file"]) == workspace / "guarded_provider.ash", goal
    assert goal["precondition"] == "arg", goal
    trials = call("call-goal-candidates", "check_candidates", {**target, "candidates": ["false", "true"]})
    assert [trial["status"] for trial in trials["trials"]] == ["rejected", "checked"], trials
    assert trials["trials"][0]["diagnostics"][0]["reason"] == "contract.precondition", trials
    replay = call("call-goal-replay", "check_skeleton", {"entry": "call-goal.ash", "replay": trials["selection"]})
    assert replay["status"] == "checked", replay
    observed = test("call-goal-fixture", replay["revision"], {
        "kind": "fixture", "expected": {"kind": "result", "value": "42", "value_type": "Int"},
    })
    assert observed["test"]["status"] == "passed", observed
    results["call-goal"] = {"goal": goal, "selection": trials["selection"], "test": observed["test"]}
    return results


def check_connected_cases(workspace, call, test):
    results = {}
    for name, (source, candidates, expected) in REPLAY_CASES.items():
        entry = workspace / f"case-{name}.ash"
        opened = call(f"{name}-skeleton", "check_skeleton", {"entry": entry.name})
        assert opened["status"] == "incomplete", opened
        reached, = opened["holes"]
        hole = {key: reached[key] for key in ("file", "offset", "label")}
        assert hole == {"file": str(entry), "offset": source.index("?body"), "label": "body"}
        target = {"revision": opened["revision"], "hole": hole}
        report = call(f"{name}-inspect", "inspect_hole", target)
        assert report["status"] == "checked", report
        request = report["holes"][0]["request"]
        if name == "plan":
            assert "[Read, Close]" in json.dumps(request["obligations"]["index_equations"]), request
        else:
            assert request["effect_row"] == "{}", request
        batch = call(f"{name}-candidates", "check_candidates", {**target, "candidates": candidates})
        assert [trial["status"] for trial in batch["trials"]] == ["rejected", "checked"], batch
        selected = call(f"{name}-replay", "check_skeleton",
                        {"entry": entry.name, "replay": batch["selection"]})
        assert selected["status"] == "checked", selected
        result = test(f"{name}-fixture", selected["revision"], {
            "kind": "fixture",
            "expected": {"kind": "result", "value": expected, "value_type": "Int"},
        })
        assert result["test"]["status"] == "passed", result
        results[name] = {"revision": selected["revision"], "test": result["test"]}
    selected = call("law-skeleton", "check_skeleton", {"entry": "law_good_entry.ash"})
    assert selected["status"] == "checked", selected
    result = test("law-test", selected["revision"], {
        "kind": "fixture",
        "expected": {"kind": "result", "value": "17", "value_type": "Int"},
    })
    assert result["test"]["status"] == "passed", result
    observed_law = test("law-property", selected["revision"], {
        "kind": "property",
        "property": {"kind": "law", "instance": "P.Associative<Int>(wrapped)"},
        "generator": {"kind": "samples", "values": [{
            "kind": "tuple", "fields": [integer(8), integer(9), integer(10)],
        }]},
        "shrinker": "none", "cases": 1, "seed": SEED,
    })
    assert observed_law["status"] == "checked" and observed_law["test"]["status"] == "passed", observed_law
    wrong = call("law-wrong", "check_skeleton", {"entry": "law_bad_entry.ash"})
    assert wrong["status"] == "rejected", wrong
    assert wrong["diagnostics"][0]["reason"] == "contract.law-open", wrong
    results["selected_interface_law"] = {
        "revision": selected["revision"], "test": result["test"], "property": observed_law["test"],
        "negative": wrong["diagnostics"][0],
    }
    return results


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--ash", required=True, type=Path)
    parser.add_argument("--mcpdo", required=True, type=Path)
    parser.add_argument("--evidence", required=True, type=Path)
    args = parser.parse_args()
    evidence = args.evidence.resolve()
    evidence.mkdir(parents=True, exist_ok=False)
    workspace = evidence / "workspace"
    workspace.mkdir()
    ash = args.ash.resolve()
    mcpdo = args.mcpdo.absolute()
    provider = workspace / "provider.ash"
    entry = workspace / "entry.ash"
    trust = workspace / "trust.ash"
    provider.write_text(PROVIDER)
    entry.write_text(ENTRY)
    trust.write_text(TRUST)
    fixtures = Path(__file__).resolve().parents[1] / "fixtures" / "value-usage"
    for name in SCOPE_PROVIDERS:
        (workspace / name).write_bytes((fixtures / name).read_bytes())
    for case, source in SCOPE_ENTRIES.items():
        (workspace / f"{case}.ash").write_text(source)
    full_scope = (fixtures / "scoped_entry.ash").read_text()
    call_source = "let snapshot = finish(())"
    assert full_scope.count(call_source) == 1
    (workspace / "scope-linked.ash").write_text(full_scope.replace(
        call_source, "let snapshot : F.Address = {\n            ?body\n        }"
    ))
    for name, (source, _, _) in REPLAY_CASES.items():
        (workspace / f"case-{name}.ash").write_text(source)
    for name, source in CONTEXT_SOURCES.items():
        (workspace / name).write_text(source)
    plan = fixtures.parent / "polymorphism" / "indexed-plan.ash"
    (workspace / "plan.ash").write_bytes(plan.read_bytes())
    for mode, body in (("good", "I.add((left, right))"),
                       ("bad", "I.add((left, I.mul((2, right))))")):
        module = f"law_{mode}"
        (workspace / f"{module}.ash").write_text(LAW_PROVIDER.replace("BODY", body))
        (workspace / f"{module}_entry.ash").write_text(
            f"import {module} as P\nimport {module} (impl Combine)\n"
            "pub wrapped : (Int, Int) -> Int\nwrapped pair = P.combine(pair)\n"
            "main : Unit -> Int ensures result = 17\nmain () = P.combine((8, 9))\n"
        )
    results = evidence / "test-results"
    cache = evidence / "module-cache"
    phase = []
    environment = dict(os.environ, LC_ALL="C")
    private = subprocess.run([mcpdo, "private"], env=environment, capture_output=True,
                             text=True, timeout=15, check=True)
    for line in private.stdout.splitlines():
        if line.startswith("export "):
            key, value = shlex.split(line)[1].split("=", 1)
            environment[key] = value

    def pins():
        return {"ash": str(ash), "client": str(mcpdo.resolve()),
                "sources": {path.name: checksum(path) for path in workspace.glob("*.ash")}}

    def run(label, command, decode=True, codes=(0,)):
        started = time.monotonic()
        result = subprocess.run(command, env=environment, capture_output=True, timeout=60, check=False)
        (evidence / f"{label}.stdout").write_bytes(result.stdout)
        (evidence / f"{label}.stderr").write_bytes(result.stderr)
        write_json(evidence / f"{label}.run.json",
                   {"argv": [str(part) for part in command], "exit": result.returncode,
                    "elapsed_seconds": time.monotonic() - started})
        assert result.returncode in codes, (label, result.returncode, result.stderr.decode())
        return json.loads(result.stdout) if decode else result.stdout

    def mcp(label, *arguments, **kwargs):
        return run(label, [mcpdo, "--format", "json", "--config", evidence / "mcp.json",
                           *arguments], **kwargs)

    def call(label, tool, parameters):
        return unwrap(mcp(label, "--connection", "ash", "tools/call", tool,
                          "--tool-args-json", json.dumps(parameters, separators=(",", ":")),
                          codes=(0, 1, 2)))

    def open_entry(label, **options):
        return call(label, "check_skeleton", {"entry": entry.name, **options})

    def test(label, revision, spec):
        return call(label, "run_spec_test", {"revision": revision, "spec": spec})

    write_json(evidence / "mcp.json", {"mcpServers": {"ash": {
        "command": str(ash),
        "args": ["mcp", "--workspace", str(workspace), "--cache-dir", str(cache),
                 "--result-dir", str(results)],
    }}})
    initial_pins = pins()
    write_json(evidence / "pins-initial.json", initial_pins)
    try:
        version = run("client-version", [mcpdo, "--version"], decode=False).decode().strip()
        mcp("client-connect", "connect", "ash")
        protocol = mcp("client-connection", "connections/show", "ash")
        tools = json.dumps(mcp("client-tools", "--connection", "ash", "tools/list"))
        assert all(tool in tools for tool in ("check_skeleton", "inspect_hole",
                                              "check_candidates", "run_spec_test"))
        skeleton = open_entry("split-skeleton")
        assert skeleton["status"] == "incomplete", skeleton
        incomplete = test("split-incomplete-test", skeleton["revision"], FIXTURE)
        assert incomplete["status"] == "incomplete" and incomplete["test"] is None, incomplete
        hole = next(item for item in skeleton["holes"] if item["label"] == "body")
        selector = {key: hole[key] for key in ("file", "offset", "label")}
        result = call("split-inspect", "inspect_hole",
                      {"revision": skeleton["revision"], "hole": selector, "expanded": True})
        assert result["status"] == "checked", result
        request = result["holes"][0]["request"]
        assert "r < 256" in json.dumps(request), request
        trials = call("split-candidates", "check_candidates",
                      {"revision": skeleton["revision"], "hole": selector,
                       "candidates": [BAD_FILL, GOOD_FILL]})
        assert [trial["expression"] for trial in trials["trials"]] == [BAD_FILL, GOOD_FILL], trials
        assert [trial["status"] for trial in trials["trials"]] == ["rejected", "checked"], trials
        assert any("postcondition" in diagnostic["reason"]
                   for diagnostic in trials["trials"][0]["diagnostics"]), trials
        replay = trials["selection"]
        assert replay["index"] == 1, replay
        write_json(evidence / "split-replay.json", replay)
        selected = open_entry("split-replay", replay=replay)
        assert selected["status"] == "checked", selected
        fixture_result = test("split-fixture", selected["revision"], FIXTURE)
        assert fixture_result["test"]["status"] == "passed", fixture_result
        write_json(evidence / "split-fixture.json", FIXTURE)
        cli_fixture = run("split-cli-fixture", [ash, "test", "--workspace", workspace,
                          "--cache-dir", cache, "--result-dir", results,
                          "--replay-input", evidence / "split-replay.json",
                          "--spec-input", evidence / "split-fixture.json", entry.name])
        assert cli_fixture["test"] == fixture_result["test"], cli_fixture
        phase.append("skeleton, inspected contract, rejected/checked candidates, exact replay and fixture")
        assumed = call("split-assumed-fill", "check_candidates", {
            "revision": skeleton["revision"], "hole": selector, "candidates": [ASSUMED_FILL],
        })
        assumed_trial, = assumed["trials"]
        assert assumed_trial["status"] == "checked" and assumed_trial["notices"], assumed
        assumed_replay = assumed["selection"]
        write_json(evidence / "split-assumed-fill-replay.json", assumed_replay)
        assuming = open_entry("split-assumed-fill-replay", replay=assumed_replay)
        assert assuming["status"] == "checked" and assuming["notices"], assuming
        assumed_result = test("split-assumed-fill-fixture", assuming["revision"], {
            "kind": "fixture", "expected": {"kind": "result", "value": "0", "value_type": "Int"},
        })
        assert assumed_result["test"]["status"] == "passed", assumed_result
        strict_base = open_entry("split-assumed-fill-strict-base", assumption_policy="deny")
        assert strict_base["status"] == "incomplete", strict_base
        strict_trial = call("split-assumed-fill-strict", "check_candidates", {
            "revision": strict_base["revision"], "hole": selector, "candidates": [ASSUMED_FILL],
        })
        denied, = strict_trial["trials"]
        assert denied["status"] == "rejected" and strict_trial["selection"] is None, strict_trial
        assert denied["diagnostics"][0]["reason"] == "contract.assumed", denied
        phase.append("assumption-dependent fill under Allow and strict admission")
        correct = property_request("provider.split", boundary=[
            integer(-19), integer(0), integer(255), integer(256), integer(511),
            integer("170141183460469231731687303715884105728"),
        ])
        good = test("property-correct", selected["revision"], correct)
        assert good["test"]["status"] == "passed", good
        observed_seed = good["test"]["seed"]
        record = json.loads((results / "runs" / good["test"]["receipt"]).read_text())
        assert record["seed"] == observed_seed
        repeated = test("property-fresh", selected["revision"], correct)
        assert repeated["test"]["seed"] != observed_seed and not repeated["test"]["cached"]
        faulty = property_request("provider.faulty", seed=SEED)
        bad = test("property-faulty", selected["revision"], faulty)
        assert bad["test"]["status"] == "counterexample", bad
        typed = bad["test"]["counterexample"]
        same = test("property-cached", selected["revision"],
                    {**faulty, "exact_replay": bad["test"]["fingerprint"]})
        assert same["test"]["cached"] and same["test"]["counterexample"] == typed, same
        seeded = test("property-seeded", selected["revision"],
                      {**faulty, "exact_replay": bad["test"]["fingerprint"], "force_rerun": True})
        assert not seeded["test"]["cached"] and seeded["test"]["counterexample"] == typed, seeded
        concrete = test("property-concrete", selected["revision"],
                        {**faulty, "concrete": typed["original"]})
        assert concrete["test"]["counterexample"]["original"] == typed["original"], concrete
        phase.append("split contract property, seed persistence, typed counterexample, cache and replay")
        provider.write_text(PROVIDER.replace("faulty_impl input = I.Parts((0, 0))",
                                             "faulty_impl input = I.Parts((0, 1))"))
        write_json(evidence / "pins-provider-edit.json", pins())
        stale = open_entry("split-stale-replay", replay=replay)
        assert stale["status"] == "stale", stale
        changed = open_entry("split-changed", selections=[replay["candidate"]])
        assert changed["status"] == "checked", changed
        provider_edit = test("property-provider-edit", changed["revision"], faulty)
        assert not provider_edit["test"]["cached"]
        assert provider_edit["test"]["fingerprint"] != bad["test"]["fingerprint"]
        phase.append("stale selection and provider-body result invalidation")
        trust.write_text(ASSUMED)
        write_json(evidence / "pins-assumption-edit.json", pins())
        allowing = open_entry("split-assuming", selections=[replay["candidate"]])
        assert allowing["status"] == "checked" and allowing["notices"], allowing
        first = test("property-assuming", allowing["revision"], faulty)
        again = test("property-assuming-warm", allowing["revision"], faulty)
        assert first["test"]["status"] == "counterexample" and again["test"]["cached"], again
        strict = open_entry("split-strict", selections=[replay["candidate"]], assumption_policy="deny")
        assert strict["status"] == "rejected" and strict["notices"], strict
        blocked = test("property-strict", strict["revision"], faulty)
        assert blocked["status"] == "rejected" and blocked["test"] is None, blocked
        phase.append("private transitive assumption under allowing and strict policies")
        scope_inspections = check_scope_inspections(workspace, call, test)
        contract_inspections = check_contract_inspections(workspace, call, test)
        connected_cases = check_connected_cases(workspace, call, test)
        phase.append("reached Scope, checked premises and a pending imported precondition")
        final_pins = pins()
        assert final_pins["ash"] == initial_pins["ash"]
        assert final_pins["client"] == initial_pins["client"]
        scope_files = [*SCOPE_PROVIDERS, "scope-linked.ash", *CONTEXT_SOURCES,
                       *(f"{case}.ash" for case in SCOPE_ENTRIES)]
        assert all(final_pins["sources"][name] == initial_pins["sources"][name]
                   for name in scope_files)
        write_json(evidence / "result.json", {"client_version": version, "protocol": protocol,
                                             "passed": phase, "pins_final": final_pins,
                                             "scope_inspections": scope_inspections,
                                             "contract_inspections": contract_inspections,
                                             "connected_cases": connected_cases})
        print(evidence / "result.json")
    finally:
        try:
            mcp("client-stop", "daemon", "stop")
        except (AssertionError, subprocess.TimeoutExpired) as error:
            print("Private MCP client cleanup failed:", error)


if __name__ == "__main__":
    main()
