#!/usr/bin/env python3
"""Verify handler selection and effect admission through the native Stage-1 CLI."""

import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory


ROOT = Path(__file__).resolve().parents[2]
ASH1 = ROOT / "stage1/scripts/ash1"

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


def verify(path, *, value=None, reason=None, forbidden=None):
    observed = json.loads(subprocess.check_output([ASH1, "run", path], text=True))
    if reason is None:
        passed = observed["exit_code"] == 0 and observed["stdout"] == value
    else:
        reasons = {diag["reason"] for diag in observed["diagnostics"]}
        passed = observed["exit_code"] == 1 and reason in reasons and forbidden not in reasons
    if not passed:
        raise SystemExit(f"FAIL {path.name} {observed}")
    print(f"PASS {path.name}")


def main():
    restricted = ROOT / "tests/fixtures/interface-effects/coalesced_restricted.ash"
    verify(restricted, reason="type.value-usage")
    cases = [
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
        for name, source, expected in cases:
            path = Path(directory) / f"{name}.ash"
            path.write_text(source)
            verify(path, **expected)


if __name__ == "__main__":
    main()
