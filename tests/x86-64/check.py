#!/usr/bin/env python3
"""Check the exact emitted WOOF artifact on Linux x86-64 with real assemblers."""

import hashlib
import json
import platform
from pathlib import Path
import subprocess
import tempfile

from check_manifest import check_manifest

ROOT = Path(__file__).resolve().parents[2]
ASSEMBLY = ROOT / "asm/x86-64/generated/nyx_woof_v1_compute_proof_chunks.s"


def run(*args: str, **kwargs) -> subprocess.CompletedProcess:
    return subprocess.run(args, cwd=ROOT, check=True, capture_output=True, **kwargs)


def compile_test(compiler: str, assembly: Path, binary: Path) -> None:
    run(compiler, "-O2", "-std=c11", "-Wall", "-Wextra", "-Werror", "-Iinclude",
        "tests/x86-64/proof_chunks.c", "tests/x86-64/abi_probe.s",
        str(assembly), "-o", str(binary))


def negative_controls(directory: Path, vectors: Path) -> list[str]:
    source = ASSEMBLY.read_text()
    mutations = {
        "wrong-chunk-count": ("movq $64, %rcx", "movq $63, %rcx"),
        "wrong-length-bound": ("cmpq $1048577, %rsi", "cmpq $1048578, %rsi"),
        "clobbered-saved-register": (
            "nyx_woof_v1_compute_proof_chunks:\n",
            "nyx_woof_v1_compute_proof_chunks:\nmovq $0, %rbx\n"),
    }
    for name, (before, after) in mutations.items():
        assert before in source
        mutant = directory / f"{name}.s"
        mutant.write_text(source.replace(before, after, 1))
        binary = directory / name
        compile_test("gcc", mutant, binary)
        result = subprocess.run([str(binary), str(vectors)], capture_output=True)
        assert result.returncode != 0, f"native oracle accepted {name}"
        assert b"check failed" in result.stderr, f"unexpected failure for {name}"
    return list(mutations)


def main() -> None:
    assert platform.system() == "Linux" and platform.machine() == "x86_64"
    emitted = run(".lake/build/bin/emit-woof", "computeProofChunks").stdout
    assert emitted == run(".lake/build/bin/emit-woof", "computeProofChunks").stdout
    assert emitted == ASSEMBLY.read_bytes(), "tracked assembly differs from Program"
    check_manifest()
    run("sha256sum", "--check", "asm/x86-64/generated/SHA256SUMS")
    report = {"sha256": hashlib.sha256(emitted).hexdigest(), "compilers": {}}
    with tempfile.TemporaryDirectory(prefix="woof-x64-") as temporary:
        directory = Path(temporary)
        vectors = directory / "vectors.txt"
        vectors.write_bytes(run(".lake/build/bin/woof-x64-vectors").stdout)
        for compiler in ("gcc", "clang"):
            binary = directory / compiler
            compile_test(compiler, ASSEMBLY, binary)
            report["compilers"][compiler] = json.loads(run(str(binary), str(vectors)).stdout)
        report["rejected_mutations"] = negative_controls(directory, vectors)
    destination = ROOT / ".lake/build/native/woof-x64/report.json"
    destination.parent.mkdir(parents=True, exist_ok=True)
    destination.write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
