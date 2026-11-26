"""Build and verify the shared DN-0071 handler in separate LLVM objects."""

import ctypes as c
import re
import subprocess


OPS = ("xor", "and")
TRIPLE = 'target triple = "x86_64-pc-linux-gnu"\n\n'


def adapter(observed=False):
    ir = TRIPLE
    arguments = ["accept", "payload", "flip", "mask"]
    for op in OPS:
        ir += f"declare i1 @shared_{op}(i1, i1, i1, i1)\n"
        params = ", ".join(f"i32 %{arg}" for arg in arguments)
        ir += f"define i32 @test_shared_{op}({params}) {{\n"
        for arg in arguments:
            ir += f"  %{arg}_bit = trunc i32 %{arg} to i1\n"
        bits = ", ".join(f"i1 %{arg}_bit" for arg in arguments)
        ir += f"  %result = call i1 @shared_{op}({bits})\n"
        ir += "  %extended = zext i1 %result to i32\n  ret i32 %extended\n}\n"
    if observed:
        ir += """
@shared_success_count = global i32 0
@shared_success_reply = global i8 0

define hidden void @shared_observe(i1 %reply) {
  %count = load volatile i32, ptr @shared_success_count
  %next = add i32 %count, 1
  store volatile i32 %next, ptr @shared_success_count
  %value = zext i1 %reply to i8
  store volatile i8 %value, ptr @shared_success_reply
  ret void
}
"""
    return ir


class Native:
    def __init__(self, directory, entry, tools, form="ordinary"):
        self.directory = directory
        directory.mkdir()
        self.caller = entry.with_suffix(f".{form}.caller.ll")
        self.method = entry.with_suffix(f".{form}.method.ll")
        self.clang = [tools.clang, "--target=x86_64-pc-linux-gnu", "-Werror"]
        self.opt = tools.opt
        adapter_ir = directory / "adapter.ll"
        adapter_ir.write_text(adapter(form.endswith(".observed")))
        self.adapter = directory / "adapter.o"
        subprocess.run([*self.clang, "-fPIC", "-O2", "-c", adapter_ir, "-o", self.adapter], check=True)

        bitcodes = []
        for source in (self.caller, self.method):
            bitcode = directory / f"{source.stem}.bc"
            subprocess.run([tools.llvm_as, source, "-o", bitcode], check=True)
            bitcodes.append(bitcode)
        self.joined = directory / "joined.bc"
        subprocess.run(["llvm-link-21", *bitcodes, "-o", self.joined], check=True)
        subprocess.run([self.opt, "-passes=verify", "-disable-output", self.joined], check=True)

    def compile(self, source, obj, level):
        subprocess.run(
            [*self.clang, f"-{level}", "-fPIC", "-fstack-usage", "-c", source, "-o", obj],
            check=True,
        )

    def objects(self, level):
        caller = self.directory / f"caller-{level}.o"
        method = self.directory / f"method-{level}.o"
        self.compile(self.caller, caller, level)
        self.compile(self.method, method, level)
        return caller, method

    def link(self, image, objects, shared=True):
        parts = ["-shared"] if shared else []
        subprocess.run([*self.clang, *parts, self.adapter, *objects, "-o", image], check=True)

    def combined(self):
        ir = self.directory / "combined-O2.ll"
        subprocess.run([self.opt, "-passes=default<O2>,verify", "-S", self.joined, "-o", ir],
                       check=True)
        obj = self.directory / "combined-O2.o"
        self.compile(self.joined, obj, "O2")
        return obj


def check_matrix(image, rows, observed=False):
    library = c.CDLL(str(image))
    if observed:
        count = c.c_uint32.in_dll(library, "shared_success_count")
        reply = c.c_uint8.in_dll(library, "shared_success_reply")
    for op in OPS:
        worker = getattr(library, f"test_shared_{op}")
        worker.argtypes = [c.c_int] * 4
        worker.restype = c.c_int
        for row in rows:
            if row["op"] != op:
                continue
            if observed:
                count.value, reply.value = 0, 255
            assert worker(*row["inputs"]) == row["expected"], row
            if observed:
                expected = row["reply"]
                assert count.value == int(expected is not None), row
                assert reply.value == (255 if expected is None else int(expected)), row


def disassemble(image, symbol):
    return subprocess.check_output(
        ["llvm-objdump-21", "-d", f"--disassemble-symbols={symbol}", image], text=True,
    )


def reaches_callback(image):
    method = disassemble(image, "shared_ask")
    indirect = re.search(r"\b(?:callq?|jmpq?)\s+\*", method) is not None
    return {
        op: indirect and re.search(
            r"\b(?:callq?|jmpq?)\s+.*<shared_ask>", disassemble(image, f"shared_{op}"),
        ) is not None
        for op in OPS
    }


def verify(native, rows):
    for level in ("O0", "O2"):
        image = native.directory / f"split-{level}.so"
        native.link(image, native.objects(level))
        check_matrix(image, rows)
        callbacks = reaches_callback(image)
        if level == "O0":
            assert all(callbacks.values()), callbacks
        print(f"Shared ordinary split -{level}: 32 results agree, reaches callback {callbacks}")
    image = native.directory / "combined-O2.so"
    native.link(image, (native.combined(),))
    check_matrix(image, rows)
    print(f"Shared ordinary combined -O2: 32 results agree, reaches callback {reaches_callback(image)}")

def verify_local(directory, entry, tools, rows):
    local = Native(directory / "shared-local", entry, tools, "local")
    caller = local.caller.read_text()
    method = local.method.read_text()
    assert caller.count("call i8 @shared_ask_step(") == 2
    assert caller.count("br i1 %step_resume") == 2
    assert "alloca" not in caller and "{ ptr, ptr }" not in caller
    assert "call" not in method
    for level in ("O0", "O2"):
        image = local.directory / f"split-{level}.so"
        local.link(image, local.objects(level))
        check_matrix(image, rows)
        for symbol in ("shared_xor", "shared_and", "shared_ask_step"):
            code = disassemble(image, symbol)
            assert not re.search(r"\b(?:callq?|jmpq?)\s+\*", code), code
        print(f"Shared local split -{level}: 32 results agree with no indirect transfer")
    for form in ("ordinary", "local"):
        observed = Native(directory / f"shared-{form}-observed", entry, tools, f"{form}.observed")
        for level in ("O0", "O2"):
            image = observed.directory / f"split-{level}.so"
            observed.link(image, observed.objects(level))
            check_matrix(image, rows, observed=True)
            print(f"Shared {form} observed -{level}: 32 success counts and replies agree")
