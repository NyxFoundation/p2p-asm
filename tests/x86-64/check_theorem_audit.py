#!/usr/bin/env python3
"""Mutate real final declarations, then check the separately pinned audit types."""

from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[2]
UNITS = {
    "ProofChunks": "computeProofChunks_spec",
    "TopicSubscription": "decodeTopicSubscription_spec",
    "TopicEncoding": "encodeTopicSubscription_spec",
    "ObjectDecoding": "decodeObjectPieces_spec",
    "ObjectEncoding": "encodeObjectPieces_spec",
}


def audit_block(source: str, unit: str, theorem: str) -> str:
    namespace = f"Libp2pAsm.X64.Woof.{unit}"
    header = source.split(f"namespace {namespace}\n", 1)[1].split("-- AUDIT TYPE:", 1)[0]
    body = source.split(f"-- AUDIT TYPE: {theorem}\n", 1)[1]
    body = body.split("-- AUDIT TYPE:", 1)[0].split(f"end {namespace}", 1)[0]
    return f"namespace {namespace}\n{header}{body}\nend {namespace}\n"


def run_fixture(path: Path, source: str, success: bool, theorem: str) -> None:
    path.write_text(source)
    result = subprocess.run(["lake", "env", "lean", str(path)], cwd=ROOT,
                            capture_output=True, text=True, check=False)
    output = result.stdout + result.stderr
    assert (result.returncode == 0) == success, output
    if not success:
        assert theorem in output, output
        assert "Unknown identifier" in output or "Type mismatch" in output, output


def check_theorem(directory: Path, unit: str, file: str, theorem: str) -> None:
    proof = (directory / f"{file}.lean").read_text()
    audit = audit_block((directory / "Axioms.lean").read_text(), unit, theorem)
    start = proof.index(f"theorem {theorem} ")
    # All selected final theorems end immediately before the section/namespace end.
    stop = proof.index("\nend", start)
    with tempfile.TemporaryDirectory(prefix="woof-theorem-audit-") as temporary:
        path = Path(temporary) / "Check.lean"
        run_fixture(path, proof + audit, True, theorem)
        mutations = {
            "deleted": proof[:start] + proof[start:].replace(
                f"theorem {theorem} ", f"theorem {theorem}_removed ", 1),
            "weakened": proof[:start] + f"theorem {theorem} : True := True.intro\n" + proof[stop:],
            "vacuous": proof[:start] + f"theorem {theorem} (h : False) : True := False.elim h\n" + proof[stop:],
        }
        for label, mutated in mutations.items():
            run_fixture(path, mutated + audit, False, theorem)
            print(f"{unit}: rejected {label} {theorem}")


def main() -> None:
    for unit, machine in UNITS.items():
        directory = ROOT / "asm/x86-64/Libp2pAsm/X64/Woof" / unit
        check_theorem(directory, unit, "Correctness", machine)
        check_theorem(directory, unit, "Refinement", "end_to_end")


if __name__ == "__main__":
    main()
