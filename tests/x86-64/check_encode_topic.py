#!/usr/bin/env python3
"""Compare emitted topic encodings with Lean, protobuf Go, and independent bytes."""

import ctypes as c
import hashlib
import json
import platform
from pathlib import Path
import random
import subprocess
import tempfile

from check_topic import CONTEXT, ROOT, native, run
from topic_cases import topic

ASSEMBLY = ROOT / "asm/x86-64/generated/nyx_woof_v1_encode_topic_subscription.s"


def examples() -> list[bytes]:
    rng = random.Random(8529)
    lengths = [*range(513), 1023, 1024, 4095, 4096, 16383, 16384, 16385, 65535]
    return [rng.randbytes(n) for n in lengths] + [bytes([v]) for v in range(256)] + [
        rng.randbytes(rng.randrange(1024)) for _ in range(4096)]


def compile_library(compiler: str, assembly: Path, directory: Path) -> Path:
    probe = directory / "encode-abi.s"
    probe.write_text((ROOT / "tests/x86-64/abi_probe.s").read_text().replace(
        "nyx_woof_v1_compute_proof_chunks", "nyx_woof_v1_encode_topic_subscription"))
    library = directory / f"{compiler}-encode.so"
    run(compiler, "-shared", "-fPIC", str(assembly), str(probe), "-o", str(library))
    return library


def invoke(call, data: bytes, edit=None) -> tuple[int, bytes]:
    expected = topic(data)
    source = c.create_string_buffer(b"\xa5" + data + b"\x5a")
    output = (c.c_ubyte * (len(expected) + 19))(*([0xCC] * (len(expected) + 19)))
    context = CONTEXT()
    context[0] = 1
    context[10:14] = c.addressof(source) + 1, len(data), c.addressof(output) + 3, len(expected) + 8
    if edit:
        edit(context)
    before = list(context)
    status = call(c.byref(context))
    assert status == context[10], (status, list(context))
    assert all(context[i] == before[i] for i in range(32) if i not in (10, 11, 12))
    assert source.raw == b"\xa5" + data + b"\x5a\0", "input modified"
    assert bytes(output[:3]) + bytes(output[3 + len(expected):]) == b"\xcc" * 19, "output overrun"
    if status:
        assert bytes(output) == b"\xcc" * len(output), "rejected output modified"
        assert context[11:13] == [0, 0], "rejected auxiliary result"
        return status, b""
    assert context[11:13] == [len(expected), len(data)], "wrong lengths"
    return status, bytes(output[3:3 + len(expected)])


def rejections(call) -> int:
    checks = [(0, 0, 2), (0, 2, 2), (11, 2147483642, 1), (11, 2**64 - 1, 1),
              (13, 3, 5), (13, 0, 5), (10, 2**64 - 2, 4), (12, 2**64 - 4, 4)]
    checks += [(slot, 1, 2) for slot in [*range(1, 10), *range(14, 32)]]
    for slot, value, expected in checks:
        assert invoke(call, b"ok", lambda x: x.__setitem__(slot, value)) == (expected, b"")
    for delta in (-1, 0, 1, 3):
        assert invoke(call, b"ok", lambda x: x.__setitem__(10, x[12] + delta)) == (4, b"")
    for length in (268435455, 268435456, 2147483641):
        def invalid_extent(x):
            x[10:14] = 2**64 - 1, length, x[12], length + 6
        assert invoke(call, b"ok", invalid_extent) == (4, b"")
    assert invoke(call, b"", lambda x: x.__setitem__(10, 0)) == (0, b"\x0a\x00")
    assert invoke(call, b"ok", lambda x: x.__setitem__(13, 4)) == (0, topic(b"ok"))
    return len(checks) + 9


def lean_vectors(data: list[bytes]) -> list[bytes]:
    lines = [" ".join(map(str, value)) if value else "-" for value in data]
    output = run(".lake/build/bin/woof-topic-encode-oracle",
                 input=("\n".join(lines) + "\n").encode()).stdout.decode().splitlines()
    result = []
    for value, line in zip(data, output, strict=True):
        numbers = list(map(int, line.split()))
        assert numbers[0] == 0
        wire = bytes(numbers[1:])
        assert wire == topic(value), "Lean/Python encoding differs"
        result.append(wire)
    return result


def go_vectors(data: list[bytes], directory: Path) -> list[bytes]:
    binary = directory / "go-topic-encode"
    subprocess.run(["go", "build", "-mod=readonly", "-o", str(binary), "."],
                   cwd=ROOT / "tests/x86-64/go-topic", check=True, capture_output=True)
    lines = [value.hex() if value else "-" for value in data]
    output = run(str(binary), "encode", input=("\n".join(lines) + "\n").encode()).stdout.decode()
    result = []
    for line in output.splitlines():
        status, wire = line.split(" ", 1)
        assert status == "0"
        result.append(bytes.fromhex(wire))
    return result


def guard_pages(compiler: str, directory: Path) -> dict:
    binary = directory / f"{compiler}-encode-memory"
    run(compiler, "-O2", "-std=c11", "-Wall", "-Wextra", "-Werror", "-Iinclude",
        "tests/x86-64/encode_topic_memory.c", str(ASSEMBLY), "-o", str(binary))
    return json.loads(run(str(binary)).stdout)


def negative_controls(directory: Path) -> list[str]:
    mutations = {
        "wrong-vector-source": ("movdqu 112(%r9), %xmm0", "movdqu 96(%r9), %xmm0"),
        "wrong-topic-tag": ("movb $10", "movb $18"),
        "wrong-continuation-bit": ("orq $128", "orq $64"),
        "clobbered-saved-register": ("nyx_woof_v1_encode_topic_subscription:\n",
            "nyx_woof_v1_encode_topic_subscription:\nmovq $0, %rbx\n"),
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
        for data in (b"", b"ok", b"x" * 128, bytes(range(256))):
            try:
                assert invoke(call, data) == (0, topic(data))
            except AssertionError:
                detected = True
        assert detected, f"native oracle accepted {name}"
    return list(mutations)


def main() -> None:
    assert platform.system() == "Linux" and platform.machine() == "x86_64"
    emitted = run(".lake/build/bin/emit-woof", "encodeTopicSubscription").stdout
    assert emitted == run(".lake/build/bin/emit-woof", "encodeTopicSubscription").stdout
    assert emitted == ASSEMBLY.read_bytes(), "tracked assembly differs from Program"
    data = examples()
    expected = lean_vectors(data)
    report = {"sha256": hashlib.sha256(emitted).hexdigest(), "compilers": {}}
    with tempfile.TemporaryDirectory(prefix="woof-topic-encode-") as temporary:
        directory = Path(temporary)
        assert go_vectors(data, directory) == expected, "Go/Lean encoding differs"
        report["official_go_cases"] = len(data)
        for compiler in ("gcc", "clang"):
            call = native(compile_library(compiler, ASSEMBLY, directory))
            for value, wire in zip(data, expected, strict=True):
                assert invoke(call, value) == (0, wire)
            for size in (2**21 - 1, 2**21, 2**21 + 1):
                value = b"\xa5" * size
                assert invoke(call, value) == (0, topic(value))
            report["compilers"][compiler] = {"differential_cases": len(data) + 3,
                "abi_cases": rejections(call), **guard_pages(compiler, directory)}
        report["rejected_mutations"] = negative_controls(directory)
    destination = ROOT / ".lake/build/native/woof-x64/topic-encode-report.json"
    destination.parent.mkdir(parents=True, exist_ok=True)
    destination.write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
