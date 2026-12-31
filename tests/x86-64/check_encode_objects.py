#!/usr/bin/env python3
"""Compare native ObjectPieces encoding against Lean, Go and independent Python."""

import ctypes as c
import hashlib
import json
import platform
from pathlib import Path
import subprocess
import tempfile

from check_topic import CONTEXT, ROOT, native, run
from encode_objects_cases import Value, encode, examples, presence

ASSEMBLY = ROOT / "asm/x86-64/generated/nyx_woof_v1_encode_object_pieces.s"


def compile_library(compiler: str, assembly: Path, directory: Path) -> Path:
    probe = directory / "objects-encode-abi.s"
    probe.write_text((ROOT / "tests/x86-64/abi_probe.s").read_text().replace(
        "nyx_woof_v1_compute_proof_chunks", "nyx_woof_v1_encode_object_pieces"))
    library = directory / f"{compiler}-objects-encode.so"
    run(compiler, "-shared", "-fPIC", str(assembly), str(probe), "-o", str(library))
    return library


def invoke(call, value: Value, edit=None, aliases=None) -> tuple[int, bytes]:
    expected = encode(value)
    sources = [c.create_string_buffer(b"\xa5" + (data or b"") + b"\x5a") for data in value]
    output = (c.c_ubyte * (len(expected) + 19))(*([0xCC] * (len(expected) + 19)))
    context = CONTEXT()
    context[0] = 1
    for i, data in enumerate(value):
        context[10 + 2 * i:12 + 2 * i] = c.addressof(sources[i]) + 1, len(data or b"")
    arena = c.create_string_buffer(aliases[0]) if aliases else None
    if aliases:
        for i, offset in enumerate(aliases[1]):
            context[10 + 2 * i] = c.addressof(arena) + offset
    context[16:19] = presence(value), c.addressof(output) + 3, len(expected) + 8
    if edit:
        edit(context)
    before = list(context)
    status = call(c.byref(context))
    assert status == context[10], (status, list(context))
    assert all(context[i] == before[i] for i in range(32) if i not in (10, 11, 12))
    for source, data in zip(sources, value, strict=True):
        assert source.raw == b"\xa5" + (data or b"") + b"\x5a\0", "input modified"
    if aliases:
        assert arena.raw == aliases[0] + b"\0", "aliased input modified"
    assert bytes(output[:3]) + bytes(output[3 + len(expected):]) == b"\xcc" * 19, "output overrun"
    if status:
        assert bytes(output) == b"\xcc" * len(output), "rejected output modified"
        assert context[11:13] == [0, 0], "rejected auxiliary result"
        return status, b""
    assert context[11:13] == [len(expected), presence(value)], "wrong length or presence"
    return status, bytes(output[3:3 + len(expected)])


def rejections(call) -> int:
    value = (b"object", b"metadata", b"pieces")
    size = len(encode(value))
    checks = [(0, 0, 2), (0, 2, 2), (16, 4, 2), (16, 2**64-1, 2),
              (18, 0, 5), (18, size-1, 5), (17, 2**64-size, 4)]
    checks += [(slot, 1, 2) for slot in [*range(1, 10), *range(19, 32)]]
    for j in range(3):
        checks += [(11+2*j, n, 1) for n in (2147483641, 2147483642, 2**64-1)]
        checks.append((10+2*j, 2**64-len(value[j]), 4))
    for slot, replacement, status in checks:
        assert invoke(call, value, lambda x: x.__setitem__(slot, replacement)) == (status, b"")
    for j in range(3):
        for delta in (-1, 0, 1, size-1):
            assert invoke(call, value, lambda x: x.__setitem__(10+2*j, x[17]+delta)) == (4, b"")
    for mask in range(4):
        small = (b"", b"" if mask & 1 else None, b"" if mask & 2 else None)
        def ignored(x):
            for j in range(3):
                x[10+2*j] = 0 if small[j] is not None else 2**64-1
                if small[j] is None:
                    x[11+2*j] = 2**64-1
            x[18] = len(encode(small))
        assert invoke(call, small, ignored) == (0, encode(small))
    for length in (268435455, 268435456, 2147483641):
        def large(x):
            x[10:12] = 2**64-1, length
            x[18] = length+6
        assert invoke(call, (b"x", None, None), large) == (4, b"")
    return len(checks) + 19


def alias_cases(call) -> int:
    source = bytes(range(256)) * 4
    offsets = [(0, 0, 0), (0, 1, 2), (99, 21, 0), (1, 127, 2), (255, 255, 128)]
    count = 0
    for starts in offsets:
        for lengths in [(0, 0, 0), (1, 2, 3), (128, 127, 256), (300, 300, 300)]:
            value = tuple(source[start:start+n] for start, n in zip(starts, lengths, strict=True))
            assert invoke(call, value, aliases=(source, starts)) == (0, encode(value))
            count += 1
    return count


def lean_vectors(values: list[Value]) -> list[bytes]:
    def field(data):
        return "absent" if data is None else " ".join(map(str, data)) if data else "-"
    lines = [" | ".join(map(field, value)) for value in values]
    output = run(".lake/build/bin/woof-objects-encode-oracle",
                 input=("\n".join(lines)+"\n").encode()).stdout.decode().splitlines()
    result = []
    for value, line in zip(values, output, strict=True):
        numbers = list(map(int, line.split()))
        assert numbers[0] == 0
        wire = bytes(numbers[1:])
        assert wire == encode(value), "Lean/Python encoding differs"
        result.append(wire)
    return result


def go_vectors(values: list[Value], directory: Path) -> list[bytes]:
    binary = directory / "go-objects-encode"
    subprocess.run(["go", "build", "-mod=readonly", "-o", str(binary), "."],
                   cwd=ROOT / "tests/x86-64/go-topic", check=True, capture_output=True)
    lines = [encode(value).hex() for value in values]
    output = run(str(binary), "objects-encode", input=("\n".join(lines)+"\n").encode()).stdout.decode()
    result = []
    for line in output.splitlines():
        status, wire = line.split(" ", 1)
        assert status == "0"
        result.append(bytes.fromhex(wire))
    return result


def guard_pages(compiler: str, directory: Path) -> dict:
    binary = directory / f"{compiler}-objects-encode-memory"
    run(compiler, "-O2", "-std=c11", "-Wall", "-Wextra", "-Werror", "-Iinclude",
        "tests/x86-64/encode_objects_memory.c", str(ASSEMBLY), "-o", str(binary))
    return json.loads(run(str(binary)).stdout)


def negative_controls(directory: Path) -> list[str]:
    mutations = {
        "wrong-vector-source": ("movdqu 112(%r9), %xmm0", "movdqu 96(%r9), %xmm0"),
        "wrong-required-tag": ("movq $18, %r10", "movq $26, %r10"),
        "wrong-optional-presence": ("testq $2, %rax", "testq $1, %rax"),
        "wrong-continuation-bit": ("orq $128", "orq $64"),
        "clobbered-saved-register": ("nyx_woof_v1_encode_object_pieces:\n",
            "nyx_woof_v1_encode_object_pieces:\nmovq $0, %rbx\n"),
    }
    source = ASSEMBLY.read_text()
    for name, (before, after) in mutations.items():
        assert before in source
        mutant = directory / f"{name}.s"
        mutant.write_text(after.join(source.rsplit(before, 1)))
        target = directory / name
        target.mkdir()
        call = native(compile_library("gcc", mutant, target))
        detected = False
        for value in [(b"", None, b""), (b"x"*128, None, b"ok"), (b"", b"", None), (bytes(range(256)), None, None)]:
            try:
                assert invoke(call, value) == (0, encode(value))
            except AssertionError:
                detected = True
        assert detected, f"native oracle accepted {name}"
    return list(mutations)


def main() -> None:
    assert platform.system() == "Linux" and platform.machine() == "x86_64"
    emitted = run(".lake/build/bin/emit-woof", "encodeObjectPieces").stdout
    assert emitted == run(".lake/build/bin/emit-woof", "encodeObjectPieces").stdout
    assert emitted == ASSEMBLY.read_bytes(), "tracked assembly differs from Program"
    values = examples()
    expected = lean_vectors(values)
    report = {"sha256": hashlib.sha256(emitted).hexdigest(), "compilers": {}}
    with tempfile.TemporaryDirectory(prefix="woof-objects-encode-") as temporary:
        directory = Path(temporary)
        assert go_vectors(values, directory) == expected, "Go/Lean encoding differs"
        report["official_go_cases"] = len(values)
        for compiler in ("gcc", "clang"):
            call = native(compile_library(compiler, ASSEMBLY, directory))
            for value, wire in zip(values, expected, strict=True):
                assert invoke(call, value) == (0, wire)
            for size in (2**21-1, 2**21, 2**21+1):
                value = (b"object", b"metadata", b"\xa5"*size)
                assert invoke(call, value) == (0, encode(value))
            report["compilers"][compiler] = {"differential_cases": len(values)+3,
                "abi_cases": rejections(call), "aliased_inputs": alias_cases(call),
                **guard_pages(compiler, directory)}
        report["rejected_mutations"] = negative_controls(directory)
    destination = ROOT / ".lake/build/native/woof-x64/objects-encode-report.json"
    destination.parent.mkdir(parents=True, exist_ok=True)
    destination.write_text(json.dumps(report, indent=2)+"\n")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
