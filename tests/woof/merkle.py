#!/usr/bin/env python3
"""Go SSZ/SHA-256 roots, Lean specification, RV64 model and two QEMU paths."""
import argparse
from dataclasses import dataclass, replace
import importlib
import json
import os
from pathlib import Path
import re
import shutil
import struct
import sys

from check import command, oracle, report
from cases import ROOT

BUILD = ROOT / ".lake/build/native/woof"
PROBE = BUILD / "merkle-probe"
SPEC_PROBE = BUILD / "merkle-spec-probe"


@dataclass(frozen=True)
class HashCase:
    label: str
    routine: str
    data: bytes
    output: bytes = b""
    root: bytes = bytes(32)
    status: int = 0
    result: tuple = (0, 0)
    registers: tuple = ()
    stack: int = 288
    wiped: bool = True


def constants():
    source = (ROOT / ".lake/packages/crypto-asm/lean/CryptoAsm/Spec/Crypto/SHA256.lean").read_text()
    section = source.split("def roundConstants")[1].split("def bigSigma0")[0]
    words = [int(value, 16) for value in re.findall(r"0x[0-9a-f]+", section)]
    assert len(words) == 64
    return struct.pack("<64Q", *words)


def native_input(native, case, index):
    regs = [0x1020304050607000 + index*32+i for i in range(32)]
    regs[0:4] = [0, 0x80000, native.SP, native.BASES[5]]
    capacity = 1032 if case.routine == "chunks" else 40
    out = native.BASES[4] + 520 if case.routine == "verify" else native.BASES[2] + 8
    regs[10:18] = [native.BASES[1]+8, len(case.data), out, capacity,
                   native.BASES[0]+8, 2816, native.BASES[4]+8, 512]
    for register, value in case.registers:
        regs[register] = value
    regions = [native.guarded(b"\xd7"*2816), native.guarded(case.data),
               native.guarded(b"\xcd"*capacity), native.guarded(b"\xcc"*4096),
               native.guarded(constants()+case.root), native.guarded(bytes(1040))]
    return regs, regions


def expected(native, case, regs, regions):
    preserved = {1, 2, 3, 4, 8, 9, *range(18, 28)}
    values = [v if i in preserved else 0 for i, v in enumerate(regs)]
    values[10:13] = [case.status, *case.result]
    after = list(regions)
    if case.wiped:
        after[0] = native.guarded(bytes(2816))
    if case.output:
        after[2] = native.guarded(case.output + b"\xcd"*(len(after[2])-16-len(case.output)))
    stack = bytearray(after[3])
    begin = regs[2] - native.BASES[3] - case.stack
    stack[begin:begin+case.stack] = bytes(case.stack)
    after[3] = bytes(stack)
    registers = struct.pack("<32Q", *values)
    model = registers + b"".join(after)
    after[5] = registers + after[5][256:]
    return model, b"".join(after)


def run_case(native, args, case, index):
    directory = BUILD / case.routine / f"{index:04}-{case.label}"
    (directory / "case-0").mkdir(parents=True, exist_ok=True)
    regs, regions = native_input(native, case, index)
    (directory / "case-0/before.bin").write_bytes(struct.pack("<32Q", *regs)+b"".join(regions))
    (directory / "case-0/sizes.bin").write_bytes(struct.pack("<6Q", *(len(r) for r in regions)))
    native.run([str(PROBE), case.routine, str(directory)], cwd=ROOT, timeout=900)
    model, execution = expected(native, case, regs, regions)
    native.assert_bytes((directory / "case-0/after.bin").read_bytes(), model, case.label)
    native.qemu_paths(args, directory, regs, regions, execution)
    if case.routine == "root" and not case.status:
        (directory / "proof.bin").write_bytes(case.data)
        native.run([str(SPEC_PROBE), "chunks",
                    str(directory / "proof.bin"), str(directory / "spec.json")], cwd=ROOT, timeout=900)
        spec = json.loads((directory / "spec.json").read_text())
        assert spec["ok"] and spec["root"] == case.output.hex(), case.label
    steps = int((directory / "case-0/steps.txt").read_text())
    print(f"PASS {case.routine}/{case.label}: status={case.status}, result={case.result}, steps={steps}", flush=True)
    return {"routine": case.routine, "label": case.label, "status": case.status, "steps": steps,
            "coverage": json.loads((directory / "case-0/coverage.json").read_text())}


def valid_cases():
    cases = []
    lengths = [0, 1, 63, 64, 65, 2047, 3520, 3584, 4032, 4096, 16384, 16385, 131072, 200000, 1<<20]
    for length in lengths:
        proof = bytes((i*73+length*17+7) % 256 for i in range(length))
        reference = oracle([{"op": "chunks", "wire": proof.hex()}])[0]
        assert reference["ok"]
        chunks = [bytes.fromhex(chunk) for chunk in reference["chunks"]]
        root = bytes.fromhex(reference["root"])
        offset, words = 0, []
        for chunk in chunks:
            words.extend((offset, len(chunk)))
            offset += len(chunk)
        cases.append(HashCase(f"length{length}", "chunks", proof, struct.pack("<128Q", *words),
                              result=(64, (length+63)//64), stack=112, wiped=False))
        cases.append(HashCase(f"length{length}", "root", proof, root, result=(32, 0)))
        for index in (0, 1, 31, 32, 63) if length in (0, 65, 1<<20) else (length % 64,):
            siblings = b"".join(bytes.fromhex(x) for x in reference["branches"][index])
            wire = bytes([index]) + struct.pack("<I", 197) + siblings + chunks[index]
            valid = HashCase(f"length{length}-index{index}", "verify", wire, root=root, result=(1, 0))
            cases.append(valid)
            cases.append(replace(valid, label=valid.label+"-wrong-root",
                                 root=bytes([root[0]^1])+root[1:], result=(0, 0)))
    return cases


def invalid_cases(valid, bases, sp):
    cases = []
    for routine in ("chunks", "root", "verify"):
        sample = next(c for c in valid if c.routine == routine)
        mutations = [
            ("capacity", ((13, 31 if routine != "chunks" else 1023),), 5),
            ("input-wrap", ((10, (1<<64)-1), (11, 197 if routine == "verify" else 2)), 4),
            ("stack-align", ((2, sp+1),), 4),
            ("stack-small", ((2, 0),), 4),
            ("overlap-input", ((12, bases[1]+8), (11, 197 if routine == "verify" else 2)), 4),
        ]
        if routine == "chunks":
            mutations.append(("output-align", ((12, bases[2]+9),), 4))
        else:
            mutations += [
                ("workspace-capacity", ((15, 2815),), 5),
                ("table-capacity", ((17, 511),), 5),
                ("workspace-align", ((14, bases[0]+9),), 4),
                ("table-align", ((16, bases[4]+9),), 4),
                ("workspace-root-overlap", ((14, bases[2]+8),
                                            (12, bases[2]+8)), 4),
            ]
        for label, registers, status in mutations:
            cases.append(replace(sample, label=label, output=b"", status=status, result=(0, 0),
                                 registers=registers, stack=0, wiped=False))
    sample = next(c for c in valid if c.routine == "root")
    cases.append(replace(sample, label="proof-oversize", registers=((11, (1<<20)+1),),
                         output=b"", status=1, result=(0, 0), stack=0, wiped=False))
    sample = next(c for c in valid if c.routine == "verify")
    cases.append(replace(sample, label="bad-index", data=b"\x40"+sample.data[1:],
                         status=2, result=(0, 0), stack=112, wiped=False))
    cases.append(replace(sample, label="bad-offset", data=sample.data[:1]+bytes(4)+sample.data[5:],
                         status=3, result=(0, 0), stack=112, wiped=False))
    for index in (255,):
        cases.append(replace(sample, label=f"bad-index{index}", data=bytes([index])+sample.data[1:],
                             status=2, result=(0, 0), stack=112, wiped=False))
    for length in (0, 196, 16582):
        cases.append(replace(sample, label=f"bad-size{length}", data=bytes(length),
                             status=1, result=(0, 0), stack=0, wiped=False))
    sample = next(c for c in valid if c.routine == "verify" and c.label == "length65-index0")
    for position in (5, 5+32, 5+64, 5+96, 5+128, 5+160, 197):
        wire = bytearray(sample.data)
        wire[position] ^= 1
        cases.append(replace(sample, label=f"tampered{position}", data=bytes(wire), result=(0, 0)))
    cases.append(replace(sample, label="wrong-index", data=b"\x01"+sample.data[1:], result=(0, 0)))
    return cases


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--qemu", default=os.environ.get("QEMU_RISCV64", "qemu-riscv64"))
    parser.add_argument("--prefix", default="riscv64-unknown-elf-")
    parser.add_argument("--filter", default="")
    args = parser.parse_args()
    BUILD.mkdir(parents=True, exist_ok=True)
    command(["lake", "build", "woof-wire-probe", "woof-spec-probe"])
    shutil.copy2(ROOT / ".lake/build/bin/woof-wire-probe", PROBE)
    shutil.copy2(ROOT / ".lake/build/bin/woof-spec-probe", SPEC_PROBE)
    command(["go", "build", "-o", str(BUILD / "oracle"), "."], ROOT / "tests/woof/go")
    sys.path.insert(0, str(ROOT / ".lake/packages/codec-asm/tests/native"))
    native = importlib.import_module("snappy_native")
    native.BASES = tuple((i+1)*0x400000 for i in range(6))
    native.SP = native.BASES[3] + 0xf80
    valid = valid_cases()
    cases = [c for c in valid + invalid_cases(valid, native.BASES, native.SP)
             if args.filter in c.label]
    assert cases, "filter selected no cases"
    result = report([run_case(native, args, case, i) for i, case in enumerate(cases)])
    (BUILD / "merkle-report.json").write_text(json.dumps(result, indent=2)+"\n")
    print(json.dumps({k: v for k, v in result.items() if k != "results"}))
    if not args.filter:
        assert all(v["percent"] >= 80 for v in result["coverage"].values()), "coverage below 80%"


if __name__ == "__main__":
    main()
