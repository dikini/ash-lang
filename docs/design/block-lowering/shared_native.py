"""Build and verify the shared DN-0071 handler in separate LLVM objects."""

import ctypes as c
import re
import subprocess


OPS = ("xor", "and")
TRIPLE = 'target triple = "x86_64-pc-linux-gnu"\n\n'


def adapter():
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
        adapter_ir.write_text(adapter())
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
        self.compile(ir, obj, "O2")
        return obj


def check_matrix(image, rows):
    library = c.CDLL(str(image))
    for op in OPS:
        worker = getattr(library, f"test_shared_{op}")
        worker.argtypes = [c.c_int] * 4
        worker.restype = c.c_int
        for row in rows:
            if row["op"] == op:
                assert worker(*row["inputs"]) == row["expected"], row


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
