#!/usr/bin/env python3
"""Compare focused Stage-1 run regressions with the pinned Stage-0 oracle."""

import argparse
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory


ROOT = Path(__file__).resolve().parents[2]
ASH1 = ROOT / "stage1/scripts/ash1"

ENTRY_CASES = {
    "main-domain": ("main : Int -> Int\nmain value = value\n", "entry.main-domain"),
    "main-constrained": (
        "interface Marker<A> {\n    marker : A -> Bool\n}\n"
        "main : Unit -> Int where Marker<Int>\nmain () = 42\n",
        "entry.main-constrained",
    ),
    "main-polymorphic": (
        "type Phantom<A> = Phantom\nmain<A> : Unit -> Phantom<A>\nmain () = Phantom\n",
        "entry.main-polymorphic",
    ),
    "main-precedence": (
        "interface Marker<A> {\n    marker : A -> Bool\n}\n"
        "main : Int -> Int where Marker<Int>\nmain value = value\n",
        "entry.main-domain",
    ),
    "missing-local-main": (
        "import dep (main)\nmarker : Unit -> Int\nmarker () = 0\n",
        "entry.missing-main",
    ),
    "private-local-main": (
        "import dep (main as imported_main)\nmain : Unit -> Int\nmain () = 42\n", None
    ),
}

PATTERN_CASES = {
    "refutable-let": (
        "type Maybe =\n    None\n    | Some(Int)\nmain : Unit -> Int\nmain () = {\n"
        "    let Some(value) = Some(1)\n    value\n}\n",
        "pattern.refutable-binding",
    ),
    "irrefutable-let": (
        "type Only = Only(Int)\nmain : Unit -> Int\nmain () = {\n"
        "    let Only(value) = Only(42)\n    let (a, _) = (value, ())\n    a\n}\n", None
    ),
    "equation-arity": (
        "type Flag =\n    Off\n    | On\nchoose : Flag -> Int -> Int\nchoose Off value = value\n"
        "choose On = fn(value) {\n    value\n}\nmain : Unit -> Int\nmain () = choose On 42\n",
        "equation.arity",
    ),
    "excess-equation-arguments": (
        "f : Unit -> Int\nf () () = 42\nmain : Unit -> Int\nmain () = 42\n",
        "equation.arity",
    ),
    "later-equation-column": (
        "choose : Unit -> Bool -> Int\nchoose () true = 0\nchoose () false = 42\n"
        "main : Unit -> Int\nmain () = choose () false\n", None
    ),
    "redundant-boolean": (
        "main : Unit -> Int\nmain () = match true {\n    true => 1\n    false => 2\n    false => 3\n}\n",
        "coverage.redundant-case",
    ),
    "redundancy-precedes-arm-type": (
        "main : Unit -> Int\nmain () = match true {\n    true => 1\n    false => 2\n    false => false\n}\n",
        "coverage.redundant-case",
    ),
    "complete-boolean": (
        "main : Unit -> Int\nmain () = match true {\n    true => 42\n    false => 0\n}\n", None
    ),
}


SCORE = """type Option<A> =
    None
    | Some(A)

interface Score<A> {
    score<X> : (A, X) -> Int
}

impl Score<Int> {
    score (value, ignored) = value
}

impl Score<Option<A>> where Score<A> {
    score (None, ignored) = 4
    score (Some(value), ignored) = {
        let empty : Option<A> = None
        score((empty, ignored)) * 10 + score((value, ignored))
    }
}

main : Unit -> Int
"""

EVIDENCE_CASES = {
    "exact-current-evidence": (SCORE + "main () = score((Some(2), true))\n", "42 : Int"),
    "nested-polymorphic-adapters": (SCORE + "main () = score((Some(Some(2)), true))\n", "82 : Int"),
    "direct-polymorphic-forwarding": ("""interface Forward<I> {
    forward<A> : (I, A) -> A
}

impl Forward<Int> {
    forward (owner, value) = value
}

inner<I> : I -> Int where Forward<I>
inner owner = forward((owner, 1))

outer<I> : I -> Int where Forward<I>
outer owner = inner(owner)

main : Unit -> Int
main () = outer(42)
""", "1 : Int"),
}

TRACE_ALIAS = """import events as Codes
import events (R as Alias)
type P<T : Trace> = P(Int)
convert : P<[Codes.R, Codes.S]> -> P<[Alias] ++ [Codes.S, Codes.R]>
convert (P(n)) = P(n)
main : Unit -> P<[Codes.R, Codes.S, Alias]>
main () = {
    let source : P<[Alias] ++ [Codes.S]> = P(42)
    convert(source)
}
"""

TRACE_MISMATCH = """import events as Codes
index event R
type P<T : Trace> = P(Int)
convert : P<[Codes.R]> -> Int
convert (P(n)) = n
main : Unit -> Int
main () = {
    let source : P<[R]> = P(42)
    convert(source)
}
"""

OBSERVATION_CASES = {
    "trace-order-and-defining-identity": (TRACE_ALIAS, "P(42) : P<[R, S, R]>"),
    "different-trace-identity": (TRACE_MISMATCH, ("type.argument", "type.mismatch")),
    "unicode-and-bytes": (
        r'import @builtin.string as S' + "\nmain : Unit -> (String, Bytes)\n"
        + r'main () = ("é héllo 世界\0\n", S.to_utf8("a\0\n"))' + "\n",
        r'("e\u{301} héllo 世界\0\n", [97, 0, 10]) : (String, Bytes)',
    ),
    "constructor-function": (
        "type Item = Full(Int)\nmain : Unit -> (Int -> Item, Int)\nmain () = (Full, 42)\n",
        "(<function>, 42) : (Int -> Item, Int)",
    ),
    "byte-contents": (
        'import @builtin.string as S\nmain : Unit -> (Bytes, Bytes, Bytes)\n'
        'main () = (S.to_utf8(""), S.to_utf8("a"), S.to_utf8("b"))\n',
        "([], [97], [98]) : (Bytes, Bytes, Bytes)",
    ),
    "constructor-and-newtype-values": (
        "newtype Pair = Pair((Int, Bool))\ntype Item = Full(Int)\n"
        "main : Unit -> (Item, Pair)\nmain () = (Full(42), Pair((7, true)))\n",
        "(Full(42), (7, true)) : (Item, Pair)",
    ),
    "nested-newtype-representation": (
        "newtype Pair = Pair((Int, Bool))\ntype Observation = Obs(Pair)\n"
        "main : Unit -> Observation\nmain () = Obs(Pair((42, true)))\n",
        "Obs(42, true) : Observation",
    ),
}

U32_CASES = {
    "u32-conversion-bounds": ("""import @builtin.machine as M
main : Unit -> (M.U32Conversion, M.U32Conversion, M.U32Conversion)
main () = (M.u32_from_int(0), M.u32_from_int(4294967295), M.u32_from_int(4294967296))
""", "(U32Converted(0), U32Converted(4294967295), U32OutOfRange) : "
      "(U32Conversion, U32Conversion, U32Conversion)"),
    "u32-div-rem": ("""import @builtin.machine as M
word : Int -> M.U32
word n = match M.u32_from_int(n) {
    M.U32Converted(result) => result
    M.U32OutOfRange => word(0)
}
main : Unit -> (M.U32, Int, M.U32Arithmetic, M.U32Arithmetic, M.U32Arithmetic, M.U32Arithmetic)
main () = {
    let high = word(4294967295)
    let zero = word(0)
    let two = word(2)
    (high, M.u32_to_int(high), M.u32_div((high, two)), M.u32_rem((high, two)), M.u32_div((high, zero)), M.u32_rem((high, zero)))
}
""", "(4294967295, 4294967295, U32Value(2147483647), U32Value(1), U32ZeroDivisor, U32ZeroDivisor) : "
      "(U32, Int, U32Arithmetic, U32Arithmetic, U32Arithmetic, U32Arithmetic)"),
    "u32-arithmetic": ("""import @builtin.machine as M
word : Int -> M.U32
word n = match M.u32_from_int(n) {
    M.U32Converted(result) => result
    M.U32OutOfRange => word(0)
}
main : Unit -> (M.U32Arithmetic, M.U32Arithmetic, M.U32Arithmetic)
main () = {
    let high = word(4294967295)
    let zero = word(0)
    let two = word(2)
    (M.u32_add((high, two)), M.u32_sub((zero, two)), M.u32_mul((high, high)))
}
""", "(U32Value(1), U32Value(4294967294), U32Value(1)) : "
      "(U32Arithmetic, U32Arithmetic, U32Arithmetic)"),
    "u32-comparisons": ("""import @builtin.machine as M
word : Int -> M.U32
word n = match M.u32_from_int(n) {
    M.U32Converted(result) => result
    M.U32OutOfRange => word(0)
}
main : Unit -> (M.I32, M.I32, M.I32, M.I32, M.I32, M.I32, M.I32, M.I32, M.I32, M.I32, M.I32, M.I32)
main () = {
    let high = word(4294967295)
    let two = word(2)
    (M.u32_eq((high, high)), M.u32_eq((high, two)),
     M.u32_ne((high, two)), M.u32_ne((high, high)),
     M.u32_lt((two, high)), M.u32_lt((high, two)),
     M.u32_le((high, high)), M.u32_le((high, two)),
     M.u32_gt((high, two)), M.u32_gt((two, high)),
     M.u32_ge((high, high)), M.u32_ge((two, high)))
}
""", "(1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0) : "
      "(I32, I32, I32, I32, I32, I32, I32, I32, I32, I32, I32, I32)"),
}

EFFECTFUL_LET = """type Maybe =
    None
    | Some(Int)
interface IGet<H, A> {
    get : (H, Unit, Maybe -> A) -> A
}
effect Get handler<H, A> uses IGet<H, A>
impl IGet<Unit, Int> {
    get ((), (), resume) = resume (Some(42))
}
finish : Int -> Int
finish x = x
run : ((Unit, Int -> Int) -> Int) -> Int
run body = body ((), finish)
main : Unit -> Int
main () = handle (Get) using (run) {
    let Some(value) = perform Get.get ()
    value
}
"""

PATTERN_CASES["refutable-effectful-let"] = (EFFECTFUL_LET, "pattern.refutable-binding")

CONVERSION = """pub interface Convert<From, To> where From -> To {
    convert : From -> To
}
pub impl Convert<Int, Bool> {
    convert _ = true
}
pub converted : Unit -> Bool
converted () = convert(1)
"""
INVISIBLE_IMPL = ("constraint.unsatisfied", "type.unsatisfied-constraint")


def conversion_case(imports, expr="convert(1)", outcome="true : Bool"):
    return (imports + f"\nmain : Unit -> Bool\nmain () = {expr}\n", outcome)


VISIBILITY_CASES = {
    "method-only": conversion_case("import conversion (convert)", outcome=INVISIBLE_IMPL),
    "qualified-method": conversion_case("import conversion as Conv", "Conv.convert(1)", INVISIBLE_IMPL),
    "explicit-implementation": conversion_case("import conversion (convert, impl Convert)"),
    "private-implementation": conversion_case("import hidden (convert, impl Convert)", outcome=INVISIBLE_IMPL),
    "selected-facade": conversion_case("import facade (convert, impl Convert)"),
    "selected-diamond": conversion_case("import facade (convert, impl Convert)\nimport other (impl Convert)"),
    "dependency-local-implementation": conversion_case("import hidden (converted)", "converted ()"),
    "unselected-transitive-implementation": conversion_case(
        "import names (convert)", outcome=INVISIBLE_IMPL,
    ),
    "unselected-sibling-implementation": (
        "import provider (visible, Mark)\nimport interface_only (convert)\n"
        "main : Unit -> Bool\nmain () = convert(Mark)\n", INVISIBLE_IMPL,
    ),
}

ORDINARY_MISMATCH = """convert : Int -> Int
convert value = value
main : Unit -> Int
main () = convert(true)
"""

TRACE_FALLBACK_MISMATCH = """import trace_provider (P, convert)
index event R
main : Unit -> Int
main () = {
    let source : P<[R]> = P(42)
    convert(source)
}
"""


def check_human(candidate, root):
    examples = [
        ("trace-human", TRACE_MISMATCH, "9:13", "`source` has type `P<[R]>`, but `convert` expects `P<[Codes.R]>`.",
         "The expected `R` is declared in `events` and the found `R` in"),
        ("trace-alias-human", TRACE_MISMATCH.replace("import events as Codes", "import event_facade (Renamed)").replace("Codes.R", "Renamed"),
         "9:13", "`source` has type `P<[R]>`, but `convert` expects `P<[Renamed]>`.",
         "The expected `R` is declared in `events` and the found `R` in"),
        ("trace-defining-module-human", TRACE_FALLBACK_MISMATCH,
         "6:13", "`source` has type `P<[R]>`, but `convert` expects `P<[events.R]>`.",
         "The expected `R` is declared in `events` and the found `R` in"),
        ("ordinary-human", ORDINARY_MISMATCH, "4:19",
         "`true` has type `Bool`, but `convert` expects `Int`.", None),
    ]
    for name, source, location, message, note in examples:
        path = root / (name + ".ash")
        path.write_text(source)
        wire = observe([candidate, "run"], path)
        primary = wire["diagnostics"][0]["primary"]
        span = source.encode()[primary["byte_start"]:primary["byte_end"]].decode()
        assert span == ("true" if note is None else "source"), wire
        result = subprocess.run([candidate, "run", "--message-format", "human", path], capture_output=True, text=True)
        assert result.returncode == 1, result
        assert f":{location}: {message}" in result.stdout, result.stdout
        assert "reason: type.mismatch" in result.stdout, result.stdout
        if note is not None:
            assert note in result.stdout and str(path) in result.stdout, result.stdout
        else:
            assert "declared in" not in result.stdout, result.stdout
        print(f"PASS {name}")

    renamed = root / "trace-same-event.ash"
    renamed.write_text(TRACE_ALIAS.replace("import events (R as Alias)", "import event_facade (Renamed as Alias)"))
    result = subprocess.run([candidate, "run", "--message-format", "human", renamed], capture_output=True, text=True)
    assert (result.returncode, result.stdout) == (0, "P(42) : P<[R, S, R]>\n"), result
    print("PASS trace-same-event")


def observe(argv, path):
    return json.loads(subprocess.check_output([*argv, path], cwd=ROOT, text=True))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--oracle", default="ash-diff")
    parser.add_argument("--candidate", default=str(ASH1))
    parser.add_argument("--group", choices=("entry", "pattern", "evidence", "observation", "u32", "visibility", "human"))
    args = parser.parse_args()
    groups = {
        "entry": ENTRY_CASES,
        "pattern": PATTERN_CASES,
        "evidence": EVIDENCE_CASES,
        "observation": OBSERVATION_CASES,
        "u32": U32_CASES,
        "visibility": VISIBILITY_CASES,
        "human": {},
    }
    cases = groups[args.group] if args.group else {
        name: case for group in groups.values() for name, case in group.items()
    }
    failures = []
    with TemporaryDirectory() as directory:
        root = Path(directory)
        (root / "dep.ash").write_text("pub main : Unit -> Int\nmain () = 99\n")
        (root / "events.ash").write_text("pub index event R\npub index event S\n")
        (root / "event_facade.ash").write_text("pub import events (R as Renamed)\n")
        (root / "trace_provider.ash").write_text(
            "import events as Codes\npub type P<T : Trace> = P(Int)\n"
            "pub convert : P<[Codes.R]> -> Int\nconvert (P(n)) = n\n"
        )
        (root / "conversion.ash").write_text(CONVERSION)
        (root / "hidden.ash").write_text(CONVERSION.replace("pub impl", "impl"))
        (root / "facade.ash").write_text("pub import conversion (Convert, convert, impl Convert)\n")
        (root / "other.ash").write_text("pub import conversion (Convert, impl Convert)\n")
        (root / "names.ash").write_text("pub import conversion (Convert, convert)\n")
        (root / "interface_only.ash").write_text(CONVERSION.split("pub impl", 1)[0])
        (root / "provider.ash").write_text(
            "import interface_only (Convert, convert)\npub type Mark = Mark\n"
            "pub impl Convert<Mark, Bool> {\n    convert _ = true\n}\n"
            "pub visible : Unit -> Bool\nvisible () = convert(Mark)\n"
        )
        for name, (source, outcome) in cases.items():
            path = root / (name + ".ash")
            path.write_text(source)
            expected = observe([args.oracle, "oracle", "run"], path)
            observed = observe([args.candidate, "run"], path)
            if isinstance(outcome, tuple):
                oracle_reason, candidate_reason = outcome
                assert expected["exit_code"] == 1 and expected["diagnostics"][0]["reason"] == oracle_reason, expected
                matches = observed["exit_code"] == 1 and not observed["stdout"] and any(
                    diagnostic["reason"] == candidate_reason for diagnostic in observed["diagnostics"]
                )
            elif outcome is None or " : " in outcome:
                assert expected["exit_code"] == 0 and expected["stdout"] == (outcome or "42 : Int"), expected
                matches = observed == expected
            else:
                assert expected["exit_code"] == 1 and expected["diagnostics"][0]["reason"] == outcome, expected
                matches = observed == expected
            if not matches:
                failures.append(name)
                print(f"FAIL {name}\n  stage0 {expected}\n  stage1 {observed}")
            else:
                print(f"PASS {name}")
        if args.group in (None, "human"):
            check_human(args.candidate, root)
    if failures:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
