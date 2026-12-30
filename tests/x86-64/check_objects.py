#!/usr/bin/env python3
"""Compare the emitted parser, executable Lean specification and wire oracle."""

import ctypes as c
import hashlib
import json
import platform
from pathlib import Path
import subprocess
import tempfile

from objects_cases import cases, directed_cases, reference, field

ROOT = Path(__file__).resolve().parents[2]
ASSEMBLY = ROOT / "asm/x86-64/generated/nyx_woof_v1_decode_object_pieces.s"
WORD = c.c_uint64
CONTEXT = WORD * 32
SENTINEL = 0xA5963CC35AA56996


def run(*args: str, **kwargs) -> subprocess.CompletedProcess:
    return subprocess.run(args, cwd=ROOT, check=True, capture_output=True, **kwargs)


def native(library: Path):
    loaded = c.CDLL(str(library))
    call = loaded.nyx_woof_test_abi
    call.argtypes = [c.POINTER(CONTEXT)]
    call.restype = WORD
    return call


def invoke(call, data: bytes, edit=None) -> tuple[int, ...]:
    padding = bytes([0x55]) * (len(data) % 8)
    source = c.create_string_buffer(padding + data)
    output = (WORD * 12)(*[SENTINEL] * 12)
    scratch = (WORD * 110)(*[SENTINEL] * 110)
    context = CONTEXT()
    context[0] = 1
    context[2:4] = c.addressof(scratch) + 16, 848
    context[10:14] = c.addressof(source) + len(padding), len(data), c.addressof(output) + 16, 48
    if edit:
        edit(context)
    before = list(context)
    status = call(c.byref(context))
    assert status == context[10], (status, list(context))
    assert all(context[i] == before[i] for i in range(32) if i not in (10, 11, 12))
    assert source.raw == padding + data + b"\0", "input modified"
    assert list(output[:2]) + list(output[8:]) == [SENTINEL] * 6, "output overrun"
    assert list(scratch[:2]) + list(scratch[108:]) == [SENTINEL] * 4, "scratch overrun"
    if status:
        assert list(output) == [SENTINEL] * 12, "rejected output modified"
        assert context[11:13] == [0, 0], "rejected auxiliary result"
        return status, context[11], context[12]
    assert context[12] == len(data)
    return (status, context[11], context[12], *output[2:8])


def abi_rejections(call) -> int:
    checks = [(0, 0, 2), (0, 2, 2), (11, 2**31, 1),
              (11, 2**64 - 1, 1), (13, 47, 5), (3, 847, 5),
              (10, 2**64 - 1, 4), (12, 1, 4), (2, 1, 4),
              (12, 2**64 - 8, 4), (2, 2**64 - 8, 4)]
    checks += [(i, 1, 2) for i in [1, *range(4, 10), *range(14, 32)]]
    for slot, value, status in checks:
        result = invoke(call, field(2, b"ok"), lambda x: x.__setitem__(slot, value))
        assert result == (status, 0, 0), (slot, value, result)
    for target, source in ((10, 12), (10, 2), (12, 2)):
        result = invoke(call, field(2, b"ok"), lambda x: x.__setitem__(target, x[source]))
        assert result == (4, 0, 0), (target, source, result)
    return len(checks) + 3


def oracle_vectors(examples: list[bytes]) -> list[tuple[int, ...]]:
    lines = [" ".join(map(str, data)) if data else "-" for data in examples]
    output = run(".lake/build/bin/woof-objects-oracle",
                 input=("\n".join(lines) + "\n").encode()).stdout.decode().splitlines()
    expected = [tuple(map(int, line.split())) for line in output]
    assert len(examples) == len(expected)
    for data, value in zip(examples, expected):
        assert reference(data) == value, (data.hex(), reference(data), value)
    return expected


def compile_library(compiler: str, assembly: Path, directory: Path) -> Path:
    probe = directory / "objects-abi.s"
    probe.write_text((ROOT / "tests/x86-64/abi_probe.s").read_text().replace(
        "nyx_woof_v1_compute_proof_chunks", "nyx_woof_v1_decode_object_pieces"))
    library = directory / f"{compiler}-objects.so"
    run(compiler, "-shared", "-fPIC", str(assembly), str(probe), "-o", str(library))
    return library


def guard_pages(compiler: str, directory: Path) -> dict:
    binary = directory / f"{compiler}-memory"
    run(compiler, "-O2", "-std=c11", "-Wall", "-Wextra", "-Werror", "-Iinclude",
        "tests/x86-64/objects_memory.c", str(ASSEMBLY), "-o", str(binary))
    return json.loads(run(str(binary)).stdout)


def negative_controls(directory: Path) -> list[str]:
    mutations = {
        "wrong-required-field": ("cmpq $18, %r10", "cmpq $26, %r10"),
        "wrong-group-limit": ("cmpq $100, %r9", "cmpq $99, %r9"),
        "wrong-tenth-byte-limit": ("cmpq $1, %r11", "cmpq $2, %r11"),
        "clobbered-saved-register": ("nyx_woof_v1_decode_object_pieces:\n",
            "nyx_woof_v1_decode_object_pieces:\nmovq $0, %rbx\n"),
    }
    source = ASSEMBLY.read_text()
    for name, (before, after) in mutations.items():
        assert before in source
        mutant = directory / f"{name}.s"
        mutant.write_text(source.replace(before, after, 1))
        target = directory / name
        target.mkdir()
        call = native(compile_library("gcc", mutant, target))
        detected = False
        for data in directed_cases():
            try:
                assert invoke(call, data) == reference(data)
            except AssertionError:
                detected = True
                break
        assert detected, f"native oracle accepted {name}"
    return list(mutations)


def main() -> None:
    assert platform.system() == "Linux" and platform.machine() == "x86_64"
    emitted = run(".lake/build/bin/emit-woof", "decodeObjectPieces").stdout
    assert emitted == run(".lake/build/bin/emit-woof", "decodeObjectPieces").stdout
    assert emitted == ASSEMBLY.read_bytes(), "tracked assembly differs from Program"
    examples = cases()
    expected = oracle_vectors(examples)
    report = {"sha256": hashlib.sha256(emitted).hexdigest(), "compilers": {}}
    with tempfile.TemporaryDirectory(prefix="woof-objects-") as temporary:
        directory = Path(temporary)
        for compiler in ("gcc", "clang"):
            call = native(compile_library(compiler, ASSEMBLY, directory))
            for data, value in zip(examples, expected):
                actual = invoke(call, data)
                assert actual == value, (data.hex(), value, actual)
            report["compilers"][compiler] = {
                "differential_cases": len(examples), "abi_rejections": abi_rejections(call),
                **guard_pages(compiler, directory)}
        report["rejected_mutations"] = negative_controls(directory)
    destination = ROOT / ".lake/build/native/woof-x64/objects-report.json"
    destination.parent.mkdir(parents=True, exist_ok=True)
    destination.write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
