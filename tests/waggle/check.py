#!/usr/bin/env python3
"""Go protobuf, Lean RV64 model, GNU encoding and two QEMU execution paths."""
import argparse
import importlib
import json
import os
from pathlib import Path
import shutil
import struct
import subprocess
import sys

from cases import ROOT, valid_cases, invalid_cases, abi_cases, overlap_cases, reversed_overlap_cases

BUILD = ROOT / ".lake/build/native/waggle"
PROBE = ROOT / ".lake/build/bin/waggle-wire-probe"


def command(args, cwd=ROOT):
    subprocess.run(args, cwd=cwd, check=True, timeout=900, stdout=subprocess.DEVNULL)


def oracle(requests):
    requests = list(requests)
    process = subprocess.run([str(BUILD / "oracle")], text=True, capture_output=True,
                             input="".join(json.dumps(r) + "\n" for r in requests), timeout=120, check=True)
    results = [json.loads(line) for line in process.stdout.splitlines()]
    assert len(results) == len(requests), "oracle dropped a case"
    return results


def seed(native, case, index):
    regs = [0x1020304050607000 + index * 32 + i for i in range(32)]
    regs[0:4] = [0, 0x80000, native.SP, native.BASES[5]]
    encode = case.routine.startswith("encode")
    regs[10:16] = [native.BASES[1] + 8, len(case.data),
                   native.BASES[4 if encode else 2] + 8, case.descriptor_capacity,
                   native.BASES[2] + 8, case.capacity]
    for reg, value in case.registers:
        regs[reg] = value
    regions = [native.guarded(bytes(range(240))), native.guarded(case.data),
               native.guarded(b"\xcd" * case.capacity), native.guarded(b"\xcc" * 4096),
               native.guarded(case.descriptor), native.guarded(bytes(1040))]
    return regs, regions


def expected(native, case, regs, regions):
    preserved = {1, 2, 3, 4, 8, 9, *range(18, 28)}
    values = [v if i in preserved else 0 for i, v in enumerate(regs)]
    values[10] = case.status
    encode = case.routine.startswith("encode")
    if not case.status:
        values[11:13] = [len(case.output), 0] if encode else [len(case.data), 56]
    after = list(regions)
    after[2] = native.guarded(case.output + b"\xcd" * (case.capacity - len(case.output)))
    if not case.early:
        stack = bytearray(after[3])
        depth = 112 if encode else 176
        begin = regs[2] - native.BASES[3] - depth
        stack[begin:begin + depth] = bytes(depth)
        after[3] = bytes(stack)
    registers = struct.pack("<32Q", *values)
    model = registers + b"".join(after)
    after[5] = registers + after[5][256:]
    return model, b"".join(after)


def run_case(native, args, case, index):
    directory = BUILD / case.routine / f"{index:04}-{case.label}"
    (directory / "case-0").mkdir(parents=True, exist_ok=True)
    regs, regions = seed(native, case, index)
    (directory / "case-0/before.bin").write_bytes(struct.pack("<32Q", *regs) + b"".join(regions))
    (directory / "case-0/sizes.bin").write_bytes(struct.pack("<6Q", *(len(r) for r in regions)))
    native.run([str(PROBE), case.routine, str(directory)], cwd=ROOT)
    reference, native_reference = expected(native, case, regs, regions)
    model = (directory / "case-0/after.bin").read_bytes()
    native.assert_bytes(model, reference, case.routine + "/" + case.label)
    native.qemu_paths(args, directory, regs, regions, native_reference)
    start = 256 + len(regions[0]) + len(regions[1]) + 8
    if case.routine.startswith("encode") and not case.status:
        output = model[start:start + len(case.output)]
        result = oracle([{"op": "dec", "kind": case.routine[7:], "wire": output.hex()}])[0]
        assert result["ok"] and result["fields"] == [None if f is None else f.hex() for f in case.fields]
    coverage = json.loads((directory / "case-0/coverage.json").read_text())
    print(f"PASS {case.routine}/{case.label}: status={case.status}", flush=True)
    return {"routine": case.routine, "label": case.label, "status": case.status,
            "steps": int((directory / "case-0/steps.txt").read_text()), "coverage": coverage}


def report(results):
    coverage = {}
    for name in {r["routine"] for r in results}:
        group = [r["coverage"] for r in results if r["routine"] == name]
        visited = set().union(*(set(r["visited"]) for r in group))
        count = group[0]["instructions"]
        coverage[name] = {"visited": len(visited), "instructions": count,
                          "percent": round(len(visited) / count * 100, 2)}
    clean = [{k: v for k, v in r.items() if k != "coverage"} for r in results]
    return {"cases": len(results), "qemu_runs": len(results) * 2, "coverage": coverage,
            "oracle": "google.golang.org/protobuf v1.36.11", "results": clean}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--qemu", default=os.environ.get("QEMU_RISCV64", "qemu-riscv64"))
    parser.add_argument("--prefix", default="riscv64-unknown-elf-")
    parser.add_argument("--filter", default="")
    args = parser.parse_args()
    for tool in ("lake", "go", args.qemu, args.prefix + "as", args.prefix + "ld", args.prefix + "objcopy"):
        if not shutil.which(tool):
            parser.error(f"missing executable on PATH: {tool}")
    BUILD.mkdir(parents=True, exist_ok=True)
    command(["lake", "build", "waggle-wire-probe"])
    command(["go", "build", "-o", str(BUILD / "oracle"), "."], ROOT / "tests/waggle/go")
    sys.path.insert(0, str(ROOT / ".lake/packages/codec-asm/tests/native"))
    native = importlib.import_module("snappy_native")
    invalid = invalid_cases()
    for case, response in zip(invalid, oracle({"op": "dec", "kind": c.routine[7:], "wire": c.data.hex()} for c in invalid)):
        assert not response["ok"], "oracle accepted " + case.label
    cases = [c for c in valid_cases(oracle) + invalid + abi_cases() + overlap_cases() + reversed_overlap_cases()
             if args.filter in c.label]
    assert cases, "filter selected no cases"
    results = [run_case(native, args, case, i) for i, case in enumerate(cases)]
    result = report(results)
    (BUILD / "report.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({k: v for k, v in result.items() if k != "results"}))
    if not args.filter:
        assert all(v["percent"] >= 80 for v in result["coverage"].values()), "coverage below 80%"
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
