#!/usr/bin/env python3
"""Differential algebraic-index and machine-numeric checks for TASK-0119."""
import os
import shutil
import subprocess
import tempfile
from pathlib import Path

from resource_accounting import ResourceLog, sha256, tool_identity
from test_qualified_parity import reasons_from_output, stage1_run_result

ROOT = Path(__file__).resolve().parents[2]
ASH = Path(shutil.which(os.environ.get("ASH_BIN", "ash"))).resolve()
ASH1 = Path(os.environ.get("ASH1_BIN", str(ROOT / "stage1/scripts/ash1"))).resolve()
FIXTURES = ROOT / "tests/fixtures"
MACHINE = FIXTURES / "machine-numerics"
POLY = FIXTURES / "polymorphism"
CABI = ROOT / "libraries/cabi/linux-x64"
ROOT_ARGS = ["--root", f"std={ROOT / 'libraries/std'}", "--root", f"cabi={CABI}", "--root", f"lib={ROOT / 'libraries'}"]

INDEX_HEADER = """index event Read
index event Close
index unit Metre
index unit Second
type Plan<T : Trace> = Plan(Int)
type Quantity<D : Dimension> = Quantity(Int)
"""
INDEXED_ARGUMENT = """import api as Api
index event Read
type Plan<T : Trace> = Plan(Unit)
item : Unit -> Plan<[Read]>
item () = Plan(())
main : Unit -> Int
main () = Api.forward (item ())
"""
FLOAT_HEADER = "import @builtin.machine as M\n"

INDEX_POSITIVES = {
    "canonical": INDEX_HEADER + """sequence : Plan<[Read] ++ ([] ++ [Close])> -> Plan<[Read, Close]>
sequence plan = plan
cancel : Quantity<(Metre / Second) * Second> -> Quantity<Metre / 1>
cancel quantity = quantity
main : Unit -> (Int, Int)
main () = match (sequence(Plan(17)), cancel(Quantity(23))) {
    (Plan(n), Quantity(k)) => (n, k)
}
""",
    "dimension-inference": INDEX_HEADER + """input : Unit -> Quantity<Metre * Second>
input () = Quantity(17)
strip<D : Dimension> : Quantity<D * Second> -> Quantity<D>
strip (Quantity(number)) = Quantity(number)
value : Quantity<Metre> -> Int
value (Quantity(number)) = number
main : Unit -> Int
main () = {
    let measured = strip(input(()))
    value(measured)
}
""",
    "negative-coefficient": INDEX_HEADER + """input : Unit -> Quantity<Metre / Second>
input () = Quantity(31)
strip<D : Dimension> : Quantity<Metre / D> -> Quantity<D>
strip (Quantity(number)) = Quantity(number)
value : Quantity<Second> -> Int
value (Quantity(number)) = number
main : Unit -> Int
main () = value(strip(input(())))
""",
    "nominal-index-preservation": INDEX_HEADER + """identity<A> : A -> A
identity x = x
item : Unit -> Plan<[Read]>
item () = Plan(42)
value : Plan<[Read]> -> Int
value (Plan(number)) = number
main : Unit -> Int
main () = value(identity(item(())))
""",
    "trace-suffix": """import plan as P
remainder : Unit -> P.Plan<[P.Close]>
remainder () = {
    let full = P.example(())
    let rest = P.stripRead(full)
    rest
}
main : Unit -> Int
main () = P.value(remainder(()))
""",
    "private-event": "import plan as P\nmain : Unit -> Int\nmain () = P.consumeSecret(P.makeSecret(()))\n",
    "reexported-event": """import plan as P
import facade (Input)
read : Unit -> P.Plan<[Input, P.Close]>
read () = P.example(())
main : Unit -> Int
main () = P.value(read(()))
""",
    "deferred-trace-split": """import plan as P
main : Unit -> Int
main () = {
    let (prefix, suffix) = P.split(P.example(()))
    let chosen : P.Plan<[P.Close]> = suffix
    let first : P.Plan<[P.Read]> = prefix
    P.value(chosen) + P.value(first)
}
""",
    "plain-effect-key": "import api as Api\nmain : Unit -> Int\nmain () = Api.forward(())\n",
    "constant-effect-key": INDEXED_ARGUMENT.replace("import api", "import api_constant"),
    "imported-dimension-identity": """import units as U
import unit_facade (Distance)
type Amount<D : Dimension> = Amount(Int)
measure : Amount<Distance / U.Second> -> Int
measure (Amount(n)) = n
source : Unit -> Amount<U.Metre / U.Second>
source () = Amount(42)
main : Unit -> Int
main () = measure(source(()))
""",
    "generalized-local-trace": INDEX_HEADER + """strip<T : Trace> : Plan<[Read] ++ T> -> Plan<T>
strip (Plan(n)) = Plan(n)
first : Unit -> Plan<[Read, Close]>
first () = Plan(17)
second : Unit -> Plan<[Read, Read]>
second () = Plan(25)
value<T : Trace> : Plan<T> -> Int
value (Plan(n)) = n
main : Unit -> Int
main () = {
    let relay = fn(plan) {
        strip(plan)
    }
    value(relay(first(()))) + value(relay(second(())))
}
""",
    "generalized-local-cps": "import @builtin.machine as M\n" + INDEX_HEADER + """strip<T : Trace> : Plan<[Read] ++ T> -> Plan<T>
strip (Plan(n)) = Plan(n)
first : Unit -> Plan<[Read, Close]>
first () = Plan(17)
second : Unit -> Plan<[Read, Read]>
second () = Plan(25)
value<T : Trace> : Plan<T> -> Int
value (Plan(n)) = n
main : Unit -> M.I32Arithmetic
main () = M.i32_handle(fn(_) {
    let relay = fn(plan) {
        strip(plan)
    }
    let total = value(relay(first(()))) + value(relay(second(())))
    match (M.i32_from_int total, M.i32_from_int 0) {
        (M.I32Converted(a), M.I32Converted(b)) => M.i32_checked_add(a, b)
        _ => M.i32_checked_add(word(()), word(()))
    }
})
word : Unit -> M.I32
word () = match M.i32_from_int 0 {
    M.I32Converted(n) => n
    _ => word(())
}
""",
    "generalized-local-capture": INDEX_HEADER + """strip<T : Trace> : Plan<[Read] ++ T> -> Plan<T>
strip (Plan(n)) = Plan(n)
source : Unit -> Plan<[Read, Close]>
source () = Plan(17)
value<T : Trace> : Plan<T> -> Int
value (Plan(n)) = n
main : Unit -> Int
main () = {
    let captured = Plan(25)
    let relay = fn(plan) {
        (strip(plan), captured)
    }
    let chosen : Plan<[Read]> = captured
    let (a, b) = relay(source(()))
    value(a) + value(b)
}
""",
    "deferred-dimension-split": INDEX_HEADER + """split<D : Dimension, E : Dimension> : Quantity<D * E> -> (Quantity<D>, Quantity<E>)
split (Quantity(n)) = (Quantity(n), Quantity(n))
source : Unit -> Quantity<Metre * Second>
source () = Quantity(21)
main : Unit -> Int
main () = {
    let (a, b) = split(source(()))
    let Quantity(x) : Quantity<Metre> = a
    let Quantity(y) : Quantity<Second> = b
    x + y
}
""",
}

INDEX_NEGATIVES = {
    "trace-order": (("type.definition-result", "type.mismatch"), """import plan as P
read : Unit -> P.Plan<[P.Close, P.Read]>
read () = P.example(())
main : Unit -> Int
main () = 0
"""),
    "distinct-event": (("type.definition-result", "type.mismatch"), """import plan as P
import other as O
read : Unit -> P.Plan<[O.Read, P.Close]>
read () = P.example(())
main : Unit -> Int
main () = 0
"""),
    "private-event-lookup": ("resolve.unavailable-export", "import plan as P\nshow : P.Plan<[P.Secret]> -> Int\nshow _ = 0\nmain : Unit -> Int\nmain () = 0\n"),
    "dimension-mismatch": (("type.definition-result", "type.mismatch"), INDEX_HEADER + """bad : Quantity<Metre> -> Quantity<Second>
bad value = value
main : Unit -> Int
main () = 0
"""),
    "oversaturated-index-owner": ("kind.not-applicable", INDEX_HEADER + "bad : Plan<[Read], Int> -> Int\nbad _ = 0\nmain : Unit -> Int\nmain () = 0\n"),
    "unit-as-event": ("resolve.type-kind", INDEX_HEADER + "bad : Plan<[Metre]> -> Int\nbad _ = 0\nmain : Unit -> Int\nmain () = 0\n"),
    "event-as-value-type": ("resolve.type-kind", INDEX_HEADER + "bad : Read -> Int\nbad _ = 0\nmain : Unit -> Int\nmain () = 0\n"),
    "unresolved-exponent": ("type.index-unresolved", INDEX_HEADER + """square<D : Dimension> : Quantity<D * D> -> Int
square (Quantity(n)) = n
source : Unit -> Quantity<Metre * Metre>
source () = Quantity(42)
main : Unit -> Int
main () = square(source(()))
"""),
    "cancelled-binder": ("kind.unused-index-parameter", """type Quantity<D : Dimension> = Quantity(Int)
forget<D : Dimension> : Quantity<D / D> -> Int
forget (Quantity(number)) = number
main : Unit -> Int
main () = 0
"""),
    "unsolved-split": ("type.index-unresolved", """import plan as P
main : Unit -> Int
main () = {
    let pieces = P.split(P.example(()))
    0
}
"""),
    "private-effect-key": ("type.indexed-key", INDEXED_ARGUMENT),
    "reexported-effect-restriction": ("type.indexed-key", INDEXED_ARGUMENT.replace("import api", "import api_facade")),
    "local-relay-effect-restriction": ("type.indexed-key", INDEXED_ARGUMENT.replace("import api", "import api_relay")),
    "unused-local-effect-restriction": ("type.indexed-key", INDEXED_ARGUMENT.replace("import api", "import api_latent").replace("Api.forward", "Api.wrap")),
    "unused-recursive-effect-restriction": ("type.indexed-key", INDEXED_ARGUMENT.replace("import api", "import api_latent_rec").replace("Api.forward", "Api.wrap")),
    "unused-newtype-effect-restriction": ("type.indexed-key", INDEXED_ARGUMENT.replace("import api", "import api_latent_type").replace("Api.forward", "Api.wrap")),
    "latent-constructor-effect-restriction": ("type.indexed-key", """index event Read
type Plan<T : Trace> = Plan(Unit)
interface IPass<H, A> {
    pass : (H, Unit) -> A
}
effect Pass<E> handler<H, A> uses IPass<H, A>
type Wrapper<T> = Wrapper(Unit -> Int ! {Pass<T>})
    | Empty
inspect<E> : Wrapper<E> -> Int
inspect (Wrapper(_)) = 41
inspect Empty = 42
item : Unit -> Wrapper<Plan<[Read]>>
item () = Empty
main : Unit -> Int
main () = inspect(item(()))
"""),
    "unused-lexical-evidence": ("type.indexed-key", """index event Read
type Plan<T : Trace> = Plan(Unit)
interface Explain<K, V> where K -> V {
    describe : (K, V) -> Int
}
lift<E> : E -> Int
lift value = {
    newtype Key = Key(Unit)
    with Explain<Key, E> {
        describe _ = 42
    }
    42
}
item : Unit -> Plan<[Read]>
item () = Plan(())
main : Unit -> Int
main () = lift(item(()))
"""),
    "fixed-handler-index-key": ("type.indexed-key", """index event Read
type Plan<T : Trace> = Plan(Unit)
interface IPass<H, A> {
    pass : (H, Unit) -> A
}
effect Pass<E> handler<H, A> uses IPass<H, A>
item : Unit -> Plan<[Read]>
item () = Plan(())
identity<X> : X -> X
identity x = x
run : ((Plan<[Read]>, Int -> Int) -> Int) -> Int
run body = body(item(()), identity)
action : Unit -> Int ! {Pass<Unit>}
using (Pass<Unit> : Plan<[Read]>) answering Int
action () = 42
main : Unit -> Int
main () = handle (Pass<Unit>) using (run) {
    action ()
}
"""),
    "inferred-interface-key": ("type.indexed-key", """index event Read
type Plan<T : Trace> = Plan(Unit)
interface Explain<K> {
    explain : K -> Int
}
impl Explain<Unit> {
    explain _ = 42
}
item : Unit -> Plan<[Read]>
item () = Plan(())
main : Unit -> Int
main () = explain(item(()))
"""),
    "dependent-interface-key": (("kind.index-free-argument", "type.indexed-key"), """index event Read
type Plan<T : Trace> = Plan(Unit)
interface Select<K, V> where K -> V {
    select : K -> V
}
main : Unit -> Int where Select<Unit, Plan<[Read]>>
main () = 42
"""),
    "method-local-key": ("type.indexed-key", """index event Read
type Plan<T : Trace> = Plan(Int)
interface I<K> {
    pick<T> : (K, T) -> Int
}
impl I<Unit> {
    pick (_, _) = 42
}
call<T> : T -> Int where I<Unit>
call value = pick ((), value)
item : Unit -> Plan<[Read]>
item () = Plan(42)
main : Unit -> Int
main () = call(item(()))
"""),
}

MACHINE_POSITIVES = {
    "integer-widths": FLOAT_HEADER + """main : Unit -> (Int, Int, Int, Int, Int, Int, Int, Int, Int, Int)
main () = match (M.i8_from_int 127, M.i16_from_int 32767, M.i32_from_int 2147483647, M.i64_from_int 9223372036854775807, M.isize_from_int 9223372036854775807, M.u8_from_int 255, M.u16_from_int 65535, M.u32_from_int 4294967295, M.u64_from_int 18446744073709551615, M.usize_from_int 18446744073709551615) {
    (M.I8Converted(a), M.I16Converted(b), M.I32Converted(c), M.I64Converted(d), M.ISizeConverted(e), M.U8Converted(f), M.U16Converted(g), M.U32Converted(h), M.U64Converted(i), M.USizeConverted(j)) => (M.i8_to_int a, M.i16_to_int b, M.i32_to_int c, M.i64_to_int d, M.isize_to_int e, M.u8_to_int f, M.u16_to_int g, M.u32_to_int h, M.u64_to_int i, M.usize_to_int j)
    _ => main ()
}
""",
    "explicit-machine-constructor": FLOAT_HEADER + """main : Unit -> M.I64Arithmetic
main () = match M.i64_from_int 42 {
    M.I64Converted(value) => M.I64Value(value)
    _ => M.I64Unrepresentable
}
""",
    "integer-arithmetic": FLOAT_HEADER + """main : Unit -> (M.I64Arithmetic, M.I64Arithmetic, M.U64Arithmetic, M.U64Arithmetic, M.CLongLongArithmetic, M.CULongLongArithmetic, Int)
main () = match (M.i64_from_int 9223372036854775807, M.i64_from_int 1, M.u64_from_int 18446744073709551615, M.u64_from_int 2, M.c_long_long_from_int 9, M.c_long_long_from_int 2, M.c_ulong_long_from_int 18446744073709551615, M.c_ulong_long_from_int 1) {
    (M.I64Converted(max), M.I64Converted(one), M.U64Converted(umax), M.U64Converted(two), M.CLongLongConverted(a), M.CLongLongConverted(b), M.CULongLongConverted(x), M.CULongLongConverted(y)) => (M.i64_add(max, one), M.i64_div(max, one), M.u64_add(umax, two), M.u64_mul(umax, umax), M.c_long_long_rem(a, b), M.c_ulong_long_add(x, y), M.i32_to_int(M.u64_lt(two, umax)))
    _ => main ()
}
""",
    "qualified-float-context": FLOAT_HEADER + """main : Unit -> Int
main () = {
    let x : affine M.F32 = 1.0
    let pair : affine (M.F32, M.F64) = (1.0, 2.0)
    42
}
""",
    "float-macro-widths": FLOAT_HEADER + """import pair (syntax pair)
main : Unit -> (M.F32, M.F64)
main () = 1.5 !!! 2.5
""",
    "integer-conversion-boundaries": FLOAT_HEADER + """main : Unit -> (M.I8Conversion, M.U8Conversion, M.I64Conversion, M.U64Conversion)
main () = (M.i8_from_int 128, M.u8_from_int 256, M.i64_from_int 9223372036854775808, M.u64_from_int 18446744073709551616)
""",
    "oversized-integer-conversion": FLOAT_HEADER + """main : Unit -> (M.I64Conversion, M.U64Conversion, M.F64Conversion)
main () = (M.i64_from_int 340282366920938463463374607431768211456, M.u64_from_int 340282366920938463463374607431768211456, M.f64_from_bits 340282366920938463463374607431768211456)
""",
    "computed-oversized-conversion": FLOAT_HEADER + """import @builtin.integer as I
import @std.core.ord (sub_int)
main : Unit -> (M.U64Conversion, M.U64Conversion)
main () = {
    let wide = I.mul((18446744073709551616, 18446744073709551616))
    let canceled = sub_int((wide, 340282366920938463463374607431768211455))
    (M.u64_from_int wide, M.u64_from_int canceled)
}
""",
    "integer-exact-observation": FLOAT_HEADER + """import @builtin.integer as I
import @builtin.bytes as B
import @std.core.ord (negate_int)
main : Unit -> (Int, Int, Bool, Bool, Bool)
main () = {
    let wide = I.mul((18446744073709551616, 18446744073709551616))
    let appended = match B.append_byte((B.empty(()), 18446744073709551616)) {
        B.InvalidByte => true
        _ => false
    }
    let indexed = match B.at((B.empty(()), wide)) {
        B.InvalidIndex => true
        _ => false
    }
    (wide, negate_int(wide), I.equal((wide, 340282366920938463463374607431768211456)), appended, indexed)
}
""",
    "signed-division-boundaries": FLOAT_HEADER + """import @std.core.ord (negate_int)
main : Unit -> (M.I64Arithmetic, M.I64Arithmetic, M.I64Arithmetic, M.I64Arithmetic, M.I64Arithmetic)
main () = match (M.i64_from_int(negate_int(9223372036854775808)), M.i64_from_int(negate_int(1)), M.i64_from_int(negate_int(7)), M.i64_from_int(3), M.i64_from_int(0)) {
    (M.I64Converted(minimum), M.I64Converted(minus_one), M.I64Converted(negative), M.I64Converted(three), M.I64Converted(zero)) => (M.i64_div(minimum, minus_one), M.i64_rem(minimum, minus_one), M.i64_div(negative, three), M.i64_rem(negative, three), M.i64_div(three, zero))
    _ => main ()
}
""",
    "float-subnormal-bits": FLOAT_HEADER + """main : Unit -> (Int, Int, Int, Int)
main () = match (M.f32_from_bits 1, M.f64_from_bits 1, M.f32_from_bits 0, M.f64_from_bits 0) {
    (M.F32Converted(a), M.F64Converted(b), M.F32Converted(c), M.F64Converted(d)) => (M.f32_to_bits a, M.f64_to_bits b, M.f32_to_bits c, M.f64_to_bits d)
    _ => main ()
}
""",
    "float-subnormal-literal": FLOAT_HEADER + f"""main : Unit -> (Int, Int)
main () = {{
    let small : M.F32 = 0.{"0" * 44}1
    let tiny : M.F64 = 0.{"0" * 323}5
    (M.f32_to_bits small, M.f64_to_bits tiny)
}}
""",
    "float-display-extremes": FLOAT_HEADER + """main : Unit -> (M.F32, M.F32, M.F64, M.F64)
main () = match (M.f32_from_bits 1, M.f32_from_bits 2139095039, M.f64_from_bits 1, M.f64_from_bits 9218868437227405311) {
    (M.F32Converted(a), M.F32Converted(b), M.F64Converted(c), M.F64Converted(d)) => (a, b, c, d)
    _ => main ()
}
""",
    "float-rounding": FLOAT_HEADER + """main : Unit -> (Int, Int)
main () = {
    let single : M.F32 = 1.00000005960464477539062500000000000000000001
    let double : M.F64 = 1.00000000000000011102230246251565404236316680908203125
    (M.f32_to_bits single, M.f64_to_bits double)
}
""",
    "float-bits": FLOAT_HEADER + """main : Unit -> (Int, Int, Int, Int)
main () = match (M.f32_from_bits 2147483648, M.f64_from_bits 9223372036854775808, M.f32_from_bits 2143289345, M.f64_from_bits 9221120237041090626) {
    (M.F32Converted(a), M.F64Converted(b), M.F32Converted(c), M.F64Converted(d)) => (M.f32_to_bits a, M.f64_to_bits b, M.f32_to_bits c, M.f64_to_bits d)
    _ => main ()
}
""",
}

MACHINE_NEGATIVES = {
    "float-width-inference": ("type.float-literal-width", FLOAT_HEADER + "main : Unit -> Int\nmain () = {\n    let one = 1.0\n    M.f64_to_bits one\n}\n"),
    "float-int-mismatch": ("type.float-literal-width", "main : Unit -> Int\nmain () = 1.0\n"),
    "mixed-float-widths": (("type.definition-result", "type.mismatch"), FLOAT_HEADER + "main : Unit -> M.F64\nmain () = {\n    let one : M.F32 = 1.0\n    one\n}\n"),
    "division-inferred-width": ("type.float-literal-width", FLOAT_HEADER + """import @cabi.float_status as F
import @cabi.float_status (syntax division, impl Div)
main : Unit -> Unit ! {F.Compute32, F.Compute64, F.ReadStatus}
main () = {
    let _ = 1.0 / 10.0
    ()
}
"""),
    "division-mixed-width": (("type.argument", "type.binding-initializer"), FLOAT_HEADER + """import @cabi.float_status as F
import @cabi.float_status (syntax division, impl Div)
main : Unit -> Unit ! {F.Compute32, F.Compute64, F.ReadStatus}
main () = {
    let one : M.F32 = 1.0
    let quotient : F.Outcome<M.F64> = one / 10.0
    ()
}
"""),
    "f32-infinite-literal": ("type.float-literal-range", FLOAT_HEADER + "main : Unit -> M.F32\nmain () = 1000000000000000000000000000000000000000.0\n"),
}


def write_case(directory, name, source):
    entry = directory / f"{name}.ash"
    entry.write_text(source)
    return entry


def report(ok, category, name, detail):
    print(f"{'PASS' if ok else 'FAIL'} {category}:{name}: {detail}", flush=True)
    return ok


def run_pair(resources, name, entry):
    oracle = resources.run(["timeout", "60", ASH, "run", *ROOT_ARGS, str(entry)], phase=f"run-{name}-oracle", fixture=entry)
    stage1 = resources.run(["timeout", "60", ASH1, "run", *ROOT_ARGS, str(entry)], phase=f"run-{name}-stage1", fixture=entry)
    rc, stdout = stage1_run_result(stage1)
    ok = oracle.returncode == stage1.returncode == rc == 0 and oracle.stdout.strip() == stdout
    detail = f"exit=({oracle.returncode}, {rc}) stdout=({oracle.stdout.strip()!r}, {stdout!r})"
    if not ok:
        detail += f" stderr=({oracle.stderr.strip()!r}, {stage1.stderr.strip()!r})"
    return report(ok, "run", name, detail)


def reject_pair(resources, name, reason, entry):
    oracle = resources.run([ASH, "--message-format", "json", "check", *ROOT_ARGS, "--deny-assumed", str(entry)], phase=f"reject-{name}-oracle", fixture=entry)
    candidate = resources.run([ASH1, "check", *ROOT_ARGS, "--deny-assumed", str(entry)], phase=f"reject-{name}-stage1", fixture=entry)
    a = reasons_from_output(oracle.stdout + "\n" + oracle.stderr)
    b = reasons_from_output(candidate.stdout + "\n" + candidate.stderr)
    oracle_reason, candidate_reason = (reason, reason) if isinstance(reason, str) else reason
    ok = oracle.returncode == candidate.returncode == 1 and oracle_reason in a and candidate_reason in b
    return report(ok, "reject", name, f"exit=({oracle.returncode}, {candidate.returncode}) reasons=({sorted(a)}, {sorted(b)})")


def compile_archive(directory, name, sources):
    objects = []
    for i, source in enumerate(sources):
        output = directory / f"{name}-{i}.o"
        subprocess.run(["clang-21", "-std=c11", "-O2", "-ffp-model=strict", "-fno-builtin", "-c", str(source), "-o", str(output)], check=True)
        objects.append(output)
    archive = directory / f"lib{name}.a"
    subprocess.run(["ar", "crs", str(archive), *map(str, objects)], check=True)
    return archive


def native_pair(resources, name, entry, directory, native_inputs=(), golden=None):
    outputs = []
    for compiler, label, flag in ((ASH, "oracle", "--output"), (ASH1, "stage1", "-o")):
        binary = directory / f"{name}-{label}"
        command = [compiler, "build", "--backend", "standalone", *ROOT_ARGS, "--deny-assumed", *native_inputs, flag, str(binary), str(entry)]
        build = resources.run(command, phase=f"native-{name}-{label}-build", fixture=entry)
        if build.returncode != 0:
            return report(False, "native", name, f"{label} build exit={build.returncode} stderr={build.stderr.strip()!r}")
        outputs.append(resources.run(["timeout", "60", str(binary)], phase=f"native-{name}-{label}-exec", fixture=binary))
    oracle, candidate = outputs
    ok = oracle.returncode == candidate.returncode == 0 and oracle.stdout.strip() == candidate.stdout.strip()
    detail = f"exit=({oracle.returncode}, {candidate.returncode}) stdout=({oracle.stdout.strip()!r}, {candidate.stdout.strip()!r})"
    if native_inputs:
        binary = directory / f"{name}-evaluator"
        cache = Path(os.environ.get("CARGO_TARGET_DIR", str(ROOT / "target"))) / "ffi-native-hosts"
        build = resources.run([ASH, "build", "--backend", "evaluator", *ROOT_ARGS, "--deny-assumed",
                               "--cargo-target-dir", str(cache), *native_inputs, "--output", str(binary), str(entry)],
                              phase=f"native-{name}-evaluator-build", fixture=entry)
        if build.returncode != 0:
            return report(False, "native", name, f"evaluator build exit={build.returncode} stderr={build.stderr.strip()!r}")
        evaluator = resources.run(["timeout", "60", str(binary)], phase=f"native-{name}-evaluator-exec", fixture=binary)
        ok = ok and evaluator.returncode == 0 and evaluator.stdout.strip() == oracle.stdout.strip().split(" : ", 1)[0]
        detail += f" evaluator=({evaluator.returncode}, {evaluator.stdout.strip()!r})"
    if golden is not None:
        ok = ok and oracle.stdout.strip().split(" : ", 1)[0] == golden
        detail += f" reference={golden!r}"
    return report(ok, "native", name, detail)


def main():
    resources = ResourceLog("index-numeric-parity", {"oracle": tool_identity(ASH, version=True), "candidate": tool_identity(ASH1), "suite_sha256": sha256(__file__)})
    outcomes = []
    with tempfile.TemporaryDirectory(prefix="ash-index-numeric-") as temporary:
        work = Path(temporary)
        shutil.copy2(POLY / "indexed-plan.ash", work / "plan.ash")
        shutil.copy2(POLY / "private-index-key.ash", work / "api.ash")
        producer = (work / "api.ash").read_text()
        write_case(work, "api_constant", producer.replace("Pass<E>", "Pass<Unit>").replace("effect Pass<Unit>", "effect Pass<E>", 1))
        write_case(work, "units", "pub index unit Metre\npub index unit Second\n")
        write_case(work, "unit_facade", "pub import units (Metre as Distance)\n")
        write_case(work, "api_facade", "pub import api (forward)\n")
        write_case(work, "api_relay", producer.replace("forward value = pick value", "forward value = {\n    let relay = fn(input) {\n        pick input\n    }\n    relay value\n}"))
        write_case(work, "api_latent", producer + """\npub wrap<E> : E -> Int
wrap _ = {
    let latent : Unit -> Int ! {Pass<E>} = fn(()) {
        42
    }
    42
}
""")
        write_case(work, "pair", "pub syntax infix (pair) $left:expr !!! $right:expr => {\n    ($left, $right)\n}\n")
        latent = (work / "api_latent.ash").read_text()
        write_case(work, "api_latent_rec", latent.replace("let latent :", "let rec latent :"))
        write_case(work, "api_latent_type", latent.replace("let latent : Unit -> Int ! {Pass<E>} = fn(()) {\n        42\n    }", "newtype Latent = Latent(Unit -> Int ! {Pass<E>})"))
        write_case(work, "other", "pub index event Read\n")
        write_case(work, "facade", "pub import plan (Read as Input)\n")
        for name, source in INDEX_POSITIVES.items():
            entry = write_case(work, name, source)
            outcomes.append(run_pair(resources, name, entry))
            if name in ("canonical", "dimension-inference", "trace-suffix", "deferred-trace-split", "deferred-dimension-split", "imported-dimension-identity", "generalized-local-trace", "generalized-local-capture", "generalized-local-cps"):
                outcomes.append(native_pair(resources, name, entry, work))
        for name, (reason, source) in INDEX_NEGATIVES.items():
            outcomes.append(reject_pair(resources, name, reason, write_case(work, f"neg-{name}", source)))
        outcomes.append(run_pair(resources, "trace-forwarding", POLY / "trace-forwarding.ash"))
        for name, source in MACHINE_POSITIVES.items():
            entry = write_case(work, name, source)
            outcomes.append(run_pair(resources, name, entry))
            outcomes.append(native_pair(resources, name, entry, work))
        for name, (reason, source) in MACHINE_NEGATIVES.items():
            outcomes.append(reject_pair(resources, name, reason, write_case(work, f"neg-{name}", source)))
        for name in ("checked", "direct_checked", "direct_checked_operands"):
            entry = MACHINE / f"{name}.ash"
            outcomes.append(run_pair(resources, name, entry))
            outcomes.append(native_pair(resources, name, entry, work))
        outcomes.append(reject_pair(resources, "unhandled-checked", ("effect.row-union-ambiguous", "type.effect-row-mismatch"), MACHINE / "reject_unhandled_checked.ash"))
        libm = subprocess.check_output(["cc", "-print-file-name=libm.so.6"], text=True).strip()
        assert Path(libm).is_file()
        for name, sources in (
            ("scalars", [MACHINE / "scalars.c"]),
            ("float_status", [CABI / "float_status.c", MACHINE / "float_environment.c"]),
            ("float_literals", [CABI / "float_status.c"]),
            ("float_division_notation", [CABI / "float_status.c"]),
        ):
            archive = compile_archive(work, name, sources)
            golden = None
            if name == "scalars":
                reference = work / "scalar-reference"
                subprocess.run(["clang-21", "-std=c11", "-fno-builtin", "-DREFERENCE", str(MACHINE / "scalars.c"), "-lm", "-o", str(reference)], check=True)
                golden = subprocess.check_output([reference], text=True).strip()
            outcomes.append(native_pair(resources, name, MACHINE / f"{name}.ash", work, ["--native-static", str(archive), "--native-shared", libm], golden))
    print(f"{sum(outcomes)}/{len(outcomes)} index/numeric parity checks passed")
    return 0 if all(outcomes) else 1


if __name__ == "__main__":
    raise SystemExit(main())
