#!/usr/bin/env python3
"""Compare focused Stage-1 run regressions with the pinned Stage-0 oracle."""

import argparse
import json
import os
from pathlib import Path
from tempfile import TemporaryDirectory

from resource_accounting import ResourceLog, sha256, tool_identity


ROOT = Path(__file__).resolve().parents[2]
ASH1 = Path(os.environ.get("ASH1_BIN", str(ROOT / "stage1/scripts/ash1"))).resolve()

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
    "lexical-capture-and-disjoint-scopes": ("""interface Read<A> {
    read : A -> Int
}
use_read : A -> Int where Read<A>
use_read value = read(value)
main : Unit -> Int
main () = {
    newtype Token = Token(Unit)
    let bias = 20
    let f = {
        with Read<Token> {
            read ignored = bias + 1
        }
        read
    }
    let g = {
        with Read<Token> {
            read ignored = bias + 1
        }
        use_read
    }
    f(Token(())) + g(Token(()))
}
""", "42 : Int"),
    "lexical-determination-and-constructor-key": ("""type Box<A> = Box(A)
interface Convert<A, B> where A -> B {
    convert : A -> B
}
main : Unit -> Int
main () = {
    newtype Token = Token(Int)
    with Convert<Box<Token>, Int> {
        convert (Box(Token(n))) = n
    }
    convert(Box(Token(42)))
}
""", "42 : Int"),
    "lexical-closure-identity-free": ("""interface Read<A> {
    read : A -> Int
}
main : Unit -> Int
main () = {
    let f : Unit -> Int = {
        newtype Token = Token(Unit)
        with Read<Token> {
            read ignored = 42
        }
        let t = Token(())
        fn(()) {
            read(t)
        }
    }
    f(())
}
""", "42 : Int"),
    "lexical-effectful-block": ("""interface IAsk<H, A> {
    ask : (H, Unit, Int -> A) -> A
}
effect Ask handler<H, A> uses IAsk<H, A>
impl IAsk<Unit, Int> {
    ask (_, (), k) = k(40)
}
interface Read<A> {
    read : A -> Int
}
run_ask : Unit -> Int ! {Ask}
using (Ask : Unit) answering Int
run_ask () = {
    newtype Token = Token(Int)
    let base = perform Ask.ask (())
    with Read<Token> {
        read (Token(n)) = base + n
    }
    read(Token(2))
}
finish : Int -> Int
finish x = x
run : ((Unit, Int -> Int) -> Int) -> Int
run body = body ((), finish)
main : Unit -> Int
main () = handle (Ask) using (run) {
    run_ask(())
}
""", "42 : Int"),
    "lexical-missing-local-key": ("""interface Read<A> {
    read : A -> Int
}
newtype Token = Token(Int)
main : Unit -> Int
main () = {
    with Read<Token> {
        read ignored = 42
    }
    read(Token(0))
}
""", "evidence.missing-local-key"),
    "lexical-duplicate": ("""interface Read<A> {
    read : A -> Int
}
main : Unit -> Int
main () = {
    newtype Token = Token(Int)
    with Read<Token> {
        read ignored = 1
    }
    with Read<Token> {
        read ignored = 2
    }
    read(Token(0))
}
""", "evidence.duplicate"),
    "lexical-determination-conflict": ("""interface Conv<A, B> where A -> B {
    conv : A -> B
}
main : Unit -> Int
main () = {
    newtype Token = Token(Int)
    with Conv<Token, Int> {
        conv ignored = 1
    }
    with Conv<Token, Bool> {
        conv ignored = true
    }
    conv(Token(0))
}
""", "evidence.determination-conflict"),
    "lexical-missing-method": ("""interface Two<A> {
    first : A -> Int
    second : A -> Int
}
main : Unit -> Int
main () = {
    newtype Token = Token(Unit)
    with Two<Token> {
        first ignored = 1
    }
    first(Token(()))
}
""", "evidence.missing-method"),
    "lexical-escape-rejected": ("""interface Read<A> {
    read : A -> Int
}
main : Unit -> Int
main () = {
    let f = {
        newtype Token = Token(Unit)
        with Read<Token> {
            read ignored = 42
        }
        let t = Token(())
        let reader = read
        let _ = reader(t)
        reader
    }
    0
}
""", "type.local-nominal-escape"),
    "lexical-arity-rejected": ("""interface Read<A> {
    read : A -> Int
}
main : Unit -> Int
main () = {
    newtype Token = Token(Unit)
    with Read<Token, Int> {
        read ignored = 42
    }
    0
}
""", "interface.argument-count"),
    "lexical-kind-rejected": ("""interface Fun<F : Type -> Type> {
    fun_id : F<Int> -> Int
}
main : Unit -> Int
main () = {
    newtype Token = Token(Unit)
    with Fun<Token> {
        fun_id ignored = 42
    }
    0
}
""", "kind.argument"),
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

MATCHER_FORMS = """pub syntax wrap $value:expr => {
    $value
}
pub syntax infix (pair) $left:expr !!! $right:expr => {
    ($left, $right)
}
pub syntax declaration: (item) $name:ident => {
    pub $name : Unit -> Int
    $name () = 1
}
"""

TOKEN_COPY_FORMS = """import @builtin.compiler.syntax as Syntax
pub syntax copy $value:expr => using expand
expand : Syntax.Input -> Syntax.MacroResult ! {Syntax.Ops}
expand input = match Syntax.capture(input, 0) {
    Syntax.Captured(Syntax.ExpressionCapture(value)) => expose(Syntax.expression_syntax(value), Syntax.invocation_origin(input))
    _ => Syntax.Rejected(Syntax.MacroDiagnostic("capture", Syntax.invocation_origin(input), Syntax.NoOrigins))
}
expose : (Syntax.Syntax, Syntax.Origin) -> Syntax.MacroResult ! {Syntax.Ops}
expose (tree, origin) = match tree {
    Syntax.Syntax(Syntax.MoreNodes(Syntax.TokenNode(token, token_origin), Syntax.NoNodes)) => copy_token((token, token_origin))
    _ => Syntax.Rejected(Syntax.MacroDiagnostic("shape", origin, Syntax.NoOrigins))
}
copy_token : (Syntax.Token, Syntax.Origin) -> Syntax.MacroResult ! {Syntax.Ops}
copy_token (token, origin) = match Syntax.make_token(Syntax.token_kind(token), Syntax.token_spelling(token)) {
    Syntax.MadeToken(copied) => Syntax.Expanded(Syntax.Syntax(Syntax.MoreNodes(Syntax.TokenNode(copied, origin), Syntax.NoNodes)))
    Syntax.InvalidToken => Syntax.Rejected(Syntax.MacroDiagnostic("spelling", origin, Syntax.NoOrigins))
}
"""

SYNTAX_CASES = {
    "reserved-local-binder": (
        "import matcher_forms (syntax wrap)\nmain : Unit -> Int\nmain () = {\n    let wrap = 7\n    42\n}\n",
        "resolve.import-conflict",
    ),
    "reserved-parameter-binder": (
        "import matcher_forms (syntax wrap)\nf : Int -> Int\nf wrap = 42\nmain : Unit -> Int\nmain () = f 7\n",
        "resolve.import-conflict",
    ),
    "renamed-matcher": (
        "import matcher_forms (syntax wrap as choose)\nmain : Unit -> Int\nmain () = {\n    let wrap = 42\n    choose wrap\n}\n",
        "42 : Int",
    ),
    "infix-selector-term": (
        "import matcher_forms (syntax pair)\npair : Unit -> Int\npair () = 42\nmain : Unit -> Int\nmain () = pair ()\n",
        "42 : Int",
    ),
    "source-reserved-reference": (
        "import matcher_forms (syntax item)\nmain : Unit -> Int\nmain () = item\n",
        "resolve.import-conflict",
    ),
    "constructed-caller-reserved-name": (
        "import matcher_forms (syntax item)\nimport syntax_constructed_ops (syntax bind_caller)\n"
        "main : Unit -> Int\nmain () = bind_caller 0 in 42\n",
        "42 : Int",
    ),
    "captured-written-reserved-name": (
        "import matcher_forms (syntax item)\nimport syntax_constructed_ops (syntax bind_caller)\n"
        "main : Unit -> Int\nmain () = bind_caller 0 in item\n",
        "resolve.import-conflict",
    ),
    "captured-string-token-spelling": (
        "import token_copy_forms (syntax copy)\nmain : Unit -> String\n"
        + r'main () = copy "é\r\n\t\0\"\\世界"' + "\n",
        r'"e\u{301}\r\n\t\0\"\\世界" : String',
    ),
    "constructed-caller-definition-origin": (
        "import constructed_caller_probe (syntax ref_caller)\nmain : Unit -> Int\nmain () = ref_caller 0\n",
        "resolve.unknown-name",
    ),
    "helper-owned-quotation-private-access": (
        "import helper_quote_macro (syntax use_helper)\nmain : Unit -> Int\nmain () = {\n    let x = use_helper 0\n    x\n}\n",
        "42 : Int",
    ),
    "helper-owned-quotation-direct-private-rejected": (
        "import helper_quote_provider (emit)\nmain : Unit -> Int\nmain () = private_value ()\n",
        "resolve.unknown-name",
    ),
}

DECLARATION_CAPTURES = (
    "declaration-capture/main.ash",
    "declaration-service/parse/handled.ash",
    "declaration-service/parse/no-expansion.ash",
    "declaration-service/parse/node.ash",
    "declaration-service/parse/plain.ash",
    "declaration-service/parse/quoted-inspect.ash",
    "declaration-service/parse/type-invalid.ash",
    "declaration-service/parse/unresolved.ash",
    "declaration-service/quote/emitted.ash",
    "declaration-service/quote/source_control.ash",
    "declaration-service/repeated/declaration.ash",
    "declaration-service/repeated/nested.ash",
    "derive-source-forward/main.ash",
)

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


def check_human(candidate, root, resources):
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
        wire = observe([candidate, "run"], path, resources)
        primary = wire["diagnostics"][0]["primary"]
        span = source.encode()[primary["byte_start"]:primary["byte_end"]].decode()
        assert span == ("true" if note is None else "source"), wire
        result = resources.run([candidate, "run", "--message-format", "human", path],
                               cwd=ROOT, phase="stage1-human", fixture=path)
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
    result = resources.run([candidate, "run", "--message-format", "human", renamed],
                           cwd=ROOT, phase="stage1-human", fixture=renamed)
    assert (result.returncode, result.stdout) == (0, "P(42) : P<[R, S, R]>\n"), result
    print("PASS trace-same-event")


def observe(argv, path, resources):
    phase = "stage0-oracle" if argv[1] == "oracle" else "stage1-run"
    return json.loads(resources.check_output([*argv, path], cwd=ROOT,
                                             phase=phase, fixture=path))


def check_declaration_captures(oracle, candidate, resources):
    fixtures = Path("tests/fixtures/surface-macros")
    for name in DECLARATION_CAPTURES:
        path = fixtures / name
        expected = observe([oracle, "oracle", "run"], path, resources)
        actual = observe([candidate, "run"], path, resources)
        assert expected["exit_code"] == 0 and expected["stdout"] == "42 : Int", expected
        assert actual == expected, (path, expected, actual)
        print(f"PASS {name}")

    for name in ("empty", "two"):
        path = fixtures / "declaration-service/parse" / (name + ".ash")
        expected = observe([oracle, "oracle", "run"], path, resources)
        actual = observe([candidate, "run"], path, resources)
        assert expected["exit_code"] == 1 and expected["diagnostics"][0]["reason"] == "parse.unexpected-token", expected
        assert actual == expected, (path, expected, actual)
        print(f"PASS declaration-parse-{name}")

    rejected = resources.run(
        [candidate, "run", "--message-format", "human", fixtures / "entry_reject_ops.ash"],
        cwd=ROOT, phase="stage1-human", fixture=fixtures / "entry_reject_ops.ash",
    )
    assert rejected.returncode == 1, rejected
    assert "expected a positive value" in rejected.stdout and "reason: syntax.rejected" in rejected.stdout, rejected.stdout
    print("PASS authored-syntax-rejection")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--oracle", default="ash-diff")
    parser.add_argument("--candidate", default=str(ASH1))
    parser.add_argument("--group", choices=("entry", "pattern", "evidence", "observation", "u32", "visibility", "syntax", "human"))
    args = parser.parse_args()
    tools = {"oracle": tool_identity(args.oracle, version=True, cwd=ROOT),
             "candidate": tool_identity(args.candidate, cwd=ROOT), "suite_sha256": sha256(__file__)}
    tools["stage0"] = tool_identity(Path(tools["oracle"]["path"]).with_name("ash"), version=True, cwd=ROOT)
    default_launcher = (ROOT / "stage1/scripts/ash1").resolve()
    if tools["candidate"]["path"] == str(default_launcher):
        tools["candidate_binary"] = tool_identity(ROOT / "stage1/build/ash1")
    else:
        tools["candidate_binary"] = tool_identity(tools["candidate"]["path"])
    resources = ResourceLog("run-parity", tools)
    groups = {
        "entry": ENTRY_CASES,
        "pattern": PATTERN_CASES,
        "evidence": EVIDENCE_CASES,
        "observation": OBSERVATION_CASES,
        "u32": U32_CASES,
        "visibility": VISIBILITY_CASES,
        "syntax": SYNTAX_CASES,
        "human": {},
    }
    cases = groups[args.group] if args.group else {
        name: case for group in groups.values() for name, case in group.items()
    }
    failures = []
    with TemporaryDirectory() as directory:
        root = Path(directory)
        (root / "dep.ash").write_text("pub main : Unit -> Int\nmain () = 99\n")
        (root / "matcher_forms.ash").write_text(MATCHER_FORMS)
        (root / "token_copy_forms.ash").write_text(TOKEN_COPY_FORMS)
        (root / "syntax_constructed_ops.ash").write_text(
            (ROOT / "tests/fixtures/surface-macros/syntax_constructed_ops.ash").read_text()
        )
        (root / "constructed_caller_probe.ash").write_text(
            "import @builtin.compiler.syntax as Syntax\n"
            "missing_in_caller : Unit -> Int\nmissing_in_caller () = 99\n"
            "pub syntax ref_caller $x:expr => using expand\n"
            "expand : Syntax.Input -> Syntax.MacroResult ! {Syntax.Ops}\n"
            "expand input = {\n"
            "    let origin = Syntax.definition_origin(input)\n"
            "    match Syntax.caller_identifier(input, \"missing_in_caller\", origin) {\n"
            "        Syntax.MadeIdentifier(name) => Syntax.Expanded(Syntax.Syntax(Syntax.MoreNodes(Syntax.IdentifierNode(name, origin), Syntax.NoNodes)))\n"
            "        _ => Syntax.Rejected(Syntax.MacroDiagnostic(\"bad\", origin, Syntax.NoOrigins))\n"
            "    }\n"
            "}\n"
        )
        (root / "helper_quote_provider.ash").write_text(
            "import @builtin.compiler.syntax as Syntax\n"
            "private_value : Unit -> Int\nprivate_value () = 42\n"
            "pub emit : Unit -> Syntax.ExpressionFragment\n"
            "emit () = syntax { private_value () }\n"
        )
        (root / "helper_quote_macro.ash").write_text(
            "import @builtin.compiler.syntax as Syntax\n"
            "import helper_quote_provider (emit)\n"
            "pub syntax use_helper $x:expr => using expand\n"
            "expand : Syntax.Input -> Syntax.MacroResult ! {Syntax.Ops}\n"
            "expand input = {\n"
            "    let origin = Syntax.invocation_origin(input)\n"
            "    Syntax.Expanded(Syntax.Syntax(Syntax.MoreNodes(Syntax.ExpressionNode(emit (), origin), Syntax.NoNodes)))\n"
            "}\n"
        )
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
            expected = observe([args.oracle, "oracle", "run"], path, resources)
            observed = observe([args.candidate, "run"], path, resources)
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
            check_human(args.candidate, root, resources)
        if args.group in (None, "syntax"):
            check_declaration_captures(args.oracle, args.candidate, resources)
    if failures:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
