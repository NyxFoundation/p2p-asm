#!/usr/bin/env python3
"""Check deterministic output, independent/Lean/native results, ABI and memory."""

import ctypes
import hashlib
import json
from pathlib import Path
import subprocess

from varint_cases import cases, reference

ROOT = Path(__file__).resolve().parents[2]
BUILD = ROOT / ".lake/build/native/p2p-varint"
ASSEMBLY = ROOT / "asm/x86-64/generated/nyx_p2p_v1_decode_varint.s"
CHECKSUM = ROOT / "asm/x86-64/generated/P2P_SHA256SUMS"
CONTEXT = ctypes.c_uint64 * 32


def run(arguments: list[str], **kwargs) -> subprocess.CompletedProcess:
    return subprocess.run(arguments, cwd=ROOT, check=True, capture_output=True, **kwargs)


def check_emission() -> str:
    generated = run([str(ROOT / ".lake/build/bin/emit-p2p")]).stdout
    assert generated == ASSEMBLY.read_bytes(), "assembly differs from proved Program"
    digest = hashlib.sha256(generated).hexdigest()
    entries = [line.split("  ", 1) for line in CHECKSUM.read_text().splitlines()]
    assert len(entries) == 2 and all(len(entry) == 2 for entry in entries)
    checksums = {name: checksum for checksum, name in entries}
    assert set(checksums) == {"nyx_p2p_v1_decode_varint.s", "nyx_p2p_v1_encode_varint.s"}
    assert checksums[ASSEMBLY.name] == digest
    return digest


def check_oracle(inputs: list[bytes]) -> list[tuple[int, int, int]]:
    payload = "\n".join(" ".join(map(str, data)) if data else "-" for data in inputs) + "\n"
    output = run([str(ROOT / ".lake/build/bin/p2p-varint-oracle")],
                 input=payload, text=True).stdout.splitlines()
    expected = [reference(data) for data in inputs]
    actual = [tuple(map(int, line.split())) for line in output]
    assert actual == expected, "Lean differs from independent u64 oracle"
    return expected


def compile_library(compiler: str, assembly: Path, name: str) -> ctypes.CDLL:
    path = BUILD / f"{name}.so"
    run([compiler, "-Wall", "-Wextra", "-Werror", "-shared", "-fPIC", "-o", str(path),
         str(assembly), "tests/x86-64/varint_abi.s"])
    library = ctypes.CDLL(str(path))
    library.nyx_p2p_test_abi.argtypes = [ctypes.POINTER(CONTEXT)]
    library.nyx_p2p_test_abi.restype = ctypes.c_uint64
    return library


def check_native(library: ctypes.CDLL, inputs: list[bytes],
                 expected: list[tuple[int, int, int]]) -> None:
    for data, wanted in zip(inputs, expected, strict=True):
        memory = ctypes.create_string_buffer(b"\xa5" * 8 + data + b"\x5a" * 8)
        context = CONTEXT(*(0x1122334455660000 + i for i in range(32)))
        context[10], context[11] = ctypes.addressof(memory) + 8, len(data)
        before, input_before = list(context), memory.raw
        status = library.nyx_p2p_test_abi(ctypes.byref(context))
        assert status == wanted[0] and tuple(context[10:13]) == wanted, data.hex()
        assert list(context[:10]) == before[:10] and list(context[13:]) == before[13:]
        assert memory.raw == input_before, "input or canaries changed"


def check_guards(compiler: str) -> int:
    binary = BUILD / f"memory-{compiler}"
    run([compiler, "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror", "-Iinclude",
         "tests/x86-64/varint_memory.c", "tests/x86-64/varint_abi.s", str(ASSEMBLY),
         "-o", str(binary)])
    return int(run([str(binary)], text=True).stdout.strip())


def check_mutations(inputs: list[bytes], expected: list[tuple[int, int, int]]) -> int:
    source = ASSEMBLY.read_text()
    changes = [("cmpq $63", "cmpq $56"), ("cmpq $1,", "cmpq $2,"),
               ("movq $0, %rax", "movq $1, %rax")]
    for index, (old, new) in enumerate(changes):
        assert old in source, f"mutation anchor absent: {old}"
        path = BUILD / f"mutant-{index}.s"
        path.write_text(source.replace(old, new, 1))
        library = compile_library("gcc", path, f"mutant-{index}")
        try:
            check_native(library, inputs, expected)
        except AssertionError:
            continue
        raise AssertionError(f"mutated decoder {index} escaped the native oracle")
    return len(changes)


def main() -> None:
    BUILD.mkdir(parents=True, exist_ok=True)
    digest = check_emission()
    inputs = cases()
    expected = check_oracle(inputs)
    reports = []
    for compiler in ("gcc", "clang"):
        library = compile_library(compiler, ASSEMBLY, compiler)
        check_native(library, inputs, expected)
        reports.append({"compiler": compiler, "differential_cases": len(inputs),
                        "guard_page_cases": check_guards(compiler)})
    mutations = check_mutations(inputs, expected)
    report = {"sha256": digest, "native": reports, "rejected_mutants": mutations}
    (BUILD / "report.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report))


if __name__ == "__main__":
    main()
