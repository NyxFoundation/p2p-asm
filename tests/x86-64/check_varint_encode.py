#!/usr/bin/env python3
"""Check the proven encoder against independent, Lean and native results."""

import ctypes
import hashlib
import json
from pathlib import Path

from check_varint import CONTEXT, ROOT, run
from varint_encode_cases import cases, reference

BUILD = ROOT / ".lake/build/native/p2p-varint-encode"
ASSEMBLY = ROOT / "asm/x86-64/generated/nyx_p2p_v1_encode_varint.s"


def check_emission() -> str:
    generated = run([str(ROOT / ".lake/build/bin/emit-p2p-encode")]).stdout
    assert generated == ASSEMBLY.read_bytes(), "assembly differs from proved Program"
    digest = hashlib.sha256(generated).hexdigest()
    manifest = (ASSEMBLY.parent / "P2P_SHA256SUMS").read_text().splitlines()
    assert manifest.count(f"{digest}  {ASSEMBLY.name}") == 1
    return digest


def check_oracle(values: list[int]) -> list[bytes]:
    output = run([str(ROOT / ".lake/build/bin/p2p-varint-encode-oracle")],
                 input="\n".join(map(str, values)) + "\n", text=True).stdout.splitlines()
    expected = [reference(value) for value in values]
    actual = [bytes(map(int, line.split())) for line in output]
    assert actual == expected, "Lean differs from independent u64 encoder"
    return expected


def compile_library(compiler: str, assembly: Path, name: str) -> ctypes.CDLL:
    path = BUILD / f"{name}.so"
    run([compiler, "-Wall", "-Wextra", "-Werror", "-shared", "-fPIC", "-o", str(path),
         str(assembly), "tests/x86-64/varint_encode_abi.s"])
    library = ctypes.CDLL(str(path))
    library.nyx_p2p_test_encode_abi.argtypes = [ctypes.POINTER(CONTEXT)]
    library.nyx_p2p_test_encode_abi.restype = ctypes.c_uint64
    return library


def check_native(library: ctypes.CDLL, values: list[int], expected: list[bytes]) -> None:
    for value, wanted in zip(values, expected, strict=True):
        original = b"\xa5" * 8 + bytes((57 + index * 197) % 256 for index in range(10))
        original += b"\x5a" * 8
        memory = ctypes.create_string_buffer(original)
        context = CONTEXT(*(0x1122334455660000 + i for i in range(32)))
        context[10], context[11] = value, ctypes.addressof(memory) + 8
        before = list(context)
        status = library.nyx_p2p_test_encode_abi(ctypes.byref(context))
        assert status == 0 and tuple(context[10:13]) == (0, len(wanted), 0), value
        assert list(context[:10]) == before[:10] and list(context[13:]) == before[13:]
        assert memory.raw == original[:8] + wanted + original[8 + len(wanted):] + b"\x00"


def check_guards(compiler: str) -> int:
    binary = BUILD / f"memory-{compiler}"
    run([compiler, "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror", "-Iinclude",
         "tests/x86-64/varint_encode_memory.c", "tests/x86-64/varint_encode_abi.s",
         str(ASSEMBLY), "-o", str(binary)])
    return int(run([str(binary)], text=True).stdout.strip())


def check_mutations(values: list[int], expected: list[bytes]) -> int:
    source = ASSEMBLY.read_text()
    changes = [("andq $127", "andq $63"), ("orq $128", "orq $64"),
               ("shrq $7", "shrq $6"), ("cmpq $128", "cmpq $129"),
               ("movb %al", "movq %rax")]
    for index, (old, new) in enumerate(changes):
        assert old in source, f"mutation anchor absent: {old}"
        path = BUILD / f"mutant-{index}.s"
        path.write_text(source.replace(old, new, 1))
        library = compile_library("gcc", path, f"mutant-{index}")
        try:
            check_native(library, values, expected)
        except AssertionError:
            continue
        raise AssertionError(f"mutated encoder {index} escaped the native oracle")
    return len(changes)


def main() -> None:
    BUILD.mkdir(parents=True, exist_ok=True)
    digest = check_emission()
    values = cases()
    expected = check_oracle(values)
    reports = []
    for compiler in ("gcc", "clang"):
        check_native(compile_library(compiler, ASSEMBLY, compiler), values, expected)
        reports.append({"compiler": compiler, "differential_cases": len(values),
                        "guard_page_cases": check_guards(compiler)})
    report = {"sha256": digest, "native": reports,
              "rejected_mutants": check_mutations(values, expected)}
    (BUILD / "report.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report))


if __name__ == "__main__":
    main()
