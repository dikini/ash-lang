#!/usr/bin/env python3
"""Verify handler selection and effect admission through the native Stage-1 CLI."""

import json
import os
from pathlib import Path
from tempfile import TemporaryDirectory

from resource_accounting import ResourceLog, sha256, tool_identity


ROOT = Path(__file__).resolve().parents[2]
ASH1 = Path(os.environ.get("ASH1_BIN", str(ROOT / "stage1/scripts/ash1"))).resolve()

FIXED = """interface IPass<H, E, A> {
    pass : (H, E) -> A
}
effect Pass<E> handler<H, A> uses IPass<H, E, A>
impl IPass<Unit, E, Int> {
    pass (_, _) = 42
}
call<E> : E -> Int ! {Pass<E>}
using (Pass<E> : Unit) answering Int
call value = perform Pass<E>.pass (value)
finish : Int -> Int
finish value = value
run : ((Unit, Unit, Int -> Int) -> Int) -> Int
run body = body ((), (), finish)
main : Unit -> Int
"""

PREDICATE_HEADER = "main () = handle matching (IPass.pass : Bool, IPass.pass : Int) using (run) {\n"

PREDICATE_LET = PREDICATE_HEADER + """\
    let b = true
    let n = 2
    match b {
        true => call b
        false => call n
    }
}
"""

PREDICATE_MATCH = PREDICATE_HEADER + """\
    match (true, 2) {
        (b, n) => match b {
            true => call b
            false => call n
        }
    }
}
"""

ABSENT_EXACT = """main () = handle (Pass<Bool>, Pass<Int>) using (run) {
    let b = true
    call b
}
"""

FETCH = """interface IFetch<H, A> {
    fetch : (H, Unit, Int -> A) -> A
}
effect Fetch handler<H, A> uses IFetch<H, A>
impl IFetch<Unit, Int> {
    fetch ((), (), next) = next 2
}
"""

EFFECTFUL_ARGUMENT = FETCH + FIXED + """main () = handle (Fetch, Pass<Int>) using (run) {
    call (perform Fetch.fetch ())
}
"""

THREE_SLOTS = (FETCH + FIXED).replace(
    "Unit, Unit, Int -> Int", "Unit, Unit, Unit, Int -> Int"
).replace("body ((), (), finish)", "body ((), (), (), finish)")

EFFECTFUL_LET = """main () = handle matching (IFetch.fetch, IPass.pass : Bool, IPass.pass : Int) using (run) {
    let n = perform Fetch.fetch ()
    let b = true
    match b {
        true => call b
        false => call n
    }
}
"""

EFFECTFUL_MATCH = """main () = handle matching (IFetch.fetch, IPass.pass : Bool, IPass.pass : Int) using (run) {
    match perform Fetch.fetch () {
        n => match true {
            true => call true
            false => call n
        }
    }
}
"""

KINDS = """type Box<A> = Box(A)
interface IRead<H, A> {
    read : (H, Int) -> A
}
effect Read<F : Type -> Type> handler<H, A> uses IRead<H, A>
impl IRead<Unit, Int> {
    read ((), value) = value
}
finish : Int -> Int
finish value = value
run : ((Unit, Int -> Int) -> Int) -> Int
run body = body ((), finish)
main : Unit -> Int
main () = handle (Read<Box>) using (run) {
    perform Read<Box>.read (42)
}
"""


LATE_ORDINARY_KEY = """interface IRead<H, E, A> {
    read : (H, Unit, E -> A) -> A
}

effect Read<E> handler<H, A> uses IRead<H, E, A>

impl IRead<Unit, Bool, Int> {
    read ((), (), k) = k true
}

pick<E> : Unit -> E ! {Read<E>} where IRead<Unit, E, Int>
using (Read<E> : Unit) answering Int
pick () = perform Read<E>.read ()

finish : Int -> Int
finish value = value

run : ((Unit, Int -> Int) -> Int) -> Int
run body = body ((), finish)

main : Unit -> Int
main () = handle (Read<Bool>) using (run) {
    let b = pick ()
    match b {
        true => 41
        false => 42
    }
}
"""

LATE_HANDLER_RESULT = """interface IRead<H, E, A> {
    read : (H, Unit, E -> A) -> A
}

effect Read<E> handler<H, A> uses IRead<H, E, A>

impl IRead<Unit, Bool, Bool> {
    read ((), (), k) = k true
}

pick<E> : Unit -> E ! {Read<E>} where IRead<Unit, E, E>
using (Read<E> : Unit) answering E
pick () = perform Read<E>.read ()

finish<A> : A -> A
finish value = value

run<A> : ((Unit, A -> A) -> A) -> A
run body = body ((), finish)

main : Unit -> Int
main () = {
    let b = handle matching (IRead.read) using (run) {
        pick ()
    }
    match b {
        true => 41
        false => 42
    }
}
"""

def verify(path, resources, *, value=None, reason=None, forbidden=None):
    observed = json.loads(resources.check_output([ASH1, "run", path], phase="stage1-run", fixture=path))
    if reason is None:
        passed = observed["exit_code"] == 0 and observed["stdout"] == value
    else:
        reasons = {diag["reason"] for diag in observed["diagnostics"]}
        passed = observed["exit_code"] == 1 and reason in reasons and forbidden not in reasons
    if not passed:
        raise SystemExit(f"FAIL {path.name} {observed}")
    print(f"PASS {path.name}")


def main():
    default_launcher = (ROOT / "stage1/scripts/ash1").resolve()
    candidate_bin = ROOT / "stage1/build/ash1" if ASH1 == default_launcher else ASH1
    resources = ResourceLog("effects", {"candidate": tool_identity(ASH1),
                                        "candidate_binary": tool_identity(candidate_bin),
                                        "suite_sha256": sha256(__file__)})
    restricted = ROOT / "tests/fixtures/interface-effects/coalesced_restricted.ash"
    verify(restricted, resources, reason="type.value-usage")
    determined = ROOT / "tests/fixtures/interface-effects/determined_shared_scope.ash"
    determined_source = determined.read_text()
    determined_value = {"value": "(41, 41) : (Int, Int)"}
    verify(determined, resources, **determined_value)
    exact_selectors = "(Pass<Bool>, Pass<Int>)"
    scoped_body = """    handle (Pass<Bool>, Pass<Int>) using (run) {
        match branch {
            true => ask (convert (1))
            false => perform Pass<Int>.pass (0)
        }
    }
"""
    cases = [
        ("late-ordinary-key", LATE_ORDINARY_KEY, {"value": "41 : Int"}),
        ("late-handler-result-key", LATE_HANDLER_RESULT, {"value": "41 : Int"}),
        ("late-predicate-key", LATE_ORDINARY_KEY.replace(
            "handle (Read<Bool>) using", "handle matching (IRead.read) using",
        ), {"value": "41 : Int"}),
        ("determined-reversed-selectors", determined_source.replace(
            exact_selectors, "(Pass<Int>, Pass<Bool>)",
        ), determined_value),
        ("determined-literal", determined_source.replace(
            "true => ask (convert (1))", "true => ask true",
        ), determined_value),
        ("determined-local", determined_source.replace(
            "true => ask (convert (1))",
            "true => {\n                let converted = convert (1)\n                ask converted\n            }",
        ), determined_value),
        ("determined-typed-local", determined_source.replace(
            "true => ask (convert (1))",
            "true => {\n                let converted : Bool = convert (1)\n                ask converted\n            }",
        ), determined_value),
        ("determined-qualified-predicate", determined_source.replace(
            "handle " + exact_selectors, "handle matching (IPass.pass : Bool, IPass.pass : Int)",
        ).replace(
            "((Handler, Int -> Int) -> Int)", "((Handler, Handler, Int -> Int) -> Int)",
        ).replace(
            "body (Handler(41), finish)", "body (Handler(41), Handler(41), finish)",
        ), determined_value),
        ("determined-predicate", determined_source.replace(
            scoped_body,
            "    handle matching (IPass.pass) using (run) {\n        ask (convert (1))\n    }\n",
        ), determined_value),
        ("determined-no-source", determined_source.replace(
            "impl Convert<Int, Bool>", "impl Convert<Bool, Bool>",
        ), {"reason": "constraint.ambiguous"}),
        ("determined-conflict", determined_source.replace(
            exact_selectors, "(Pass<Int>)",
        ).replace(
            "true => ask (convert (1))",
            "true => {\n                let converted : Int = convert (1)\n                ask converted\n            }",
        ), {"reason": "constraint.determination-conflict"}),
        ("coalesced", restricted.read_text().replace("affine ", ""), {"value": "42 : Int"}),
        ("bound-call-keys", FIXED + PREDICATE_LET, {"value": "42 : Int"}),
        ("pattern-call-keys", FIXED + PREDICATE_MATCH, {"value": "42 : Int"}),
        ("absent-exact-key", FIXED + ABSENT_EXACT, {"reason": "type.missing-handler-selection"}),
        ("checked-effectful-argument", EFFECTFUL_ARGUMENT, {"value": "42 : Int"}),
        ("effectful-let-key", THREE_SLOTS + EFFECTFUL_LET, {"value": "42 : Int"}),
        ("effectful-match-key", THREE_SLOTS + EFFECTFUL_MATCH, {"value": "42 : Int"}),
        ("effectful-infix-key", THREE_SLOTS + EFFECTFUL_LET.replace(
            "let n = perform Fetch.fetch ()", "let n = 0 + (perform Fetch.fetch ())",
        ), {"value": "42 : Int"}),
        ("effectful-tuple-key", THREE_SLOTS + EFFECTFUL_LET.replace(
            "let n = perform Fetch.fetch ()", "let (n, _) = (perform Fetch.fetch (), ())",
        ), {"value": "42 : Int"}),
        ("higher-kinded-key", KINDS, {"value": "42 : Int"}),
        ("wrong-kind-key", KINDS.replace("Read<Box>", "Read<Int>"), {"reason": "kind.argument"}),
        ("unknown-key-type", KINDS.replace("Read<Box>", "Read<Unknown>"), {
            "reason": "resolve.unknown-type", "forbidden": "kind.argument",
        }),
    ]
    with TemporaryDirectory() as directory:
        root = Path(directory)
        start = determined_source.index("interface Convert")
        end = determined_source.index("ask<E>")
        conversion = determined_source[start:end].replace(
            "interface Convert", "pub interface Convert",
        ).replace(
            "impl Convert", "pub impl Convert",
        )
        (root / "conversion.ash").write_text(conversion)
        (root / "facade.ash").write_text("pub import conversion (Convert, convert, impl Convert)\n")
        cases.append((
            "determined-reexport",
            "import facade (convert, impl Convert)\n" + determined_source[:start] + determined_source[end:],
            determined_value,
        ))
        for name, source, expected in cases:
            path = root / f"{name}.ash"
            path.write_text(source)
            verify(path, resources, **expected)


if __name__ == "__main__":
    main()
