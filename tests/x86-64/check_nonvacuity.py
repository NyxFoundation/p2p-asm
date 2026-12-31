#!/usr/bin/env python3
"""Reject actual decoder dataFrame := False mutations despite unchanged theorem types."""

from pathlib import Path
import subprocess
import tempfile

from check_theorem_audit import audit_block

ROOT = Path(__file__).resolve().parents[2]


def combine(sources: list[str], replaced: set[str]) -> str:
    imports = []
    bodies = []
    for source in sources:
        body = []
        for line in source.splitlines():
            if line.startswith("import "):
                if line[7:] not in replaced and line not in imports:
                    imports.append(line)
            else:
                body.append(line)
        bodies.append("\n".join(body))
    return "\n".join(imports + bodies) + "\n"


def mutate(source: str, command: str) -> str:
    start = source.index("def dataFrame")
    stop = source.index("theorem guard_success_length", start)
    source = source[:start] + (
        "def dataFrame (_ : Input) (_ _ : List UInt8) (_ : Mem 64 → Prop) : Mem 64 → Prop :=\n"
        "  fun _ => False\n\n") + source[stop:]
    start = source.index(" := by", source.index(f"theorem {command}_spec"))
    stop = source.index("\nend", start)
    return source[:start] + """ := by
  rintro s ⟨hcall, _⟩
  exfalso
  obtain ⟨_, _, _, _, _, h1⟩ := hcall.2.2
  obtain ⟨_, _, _, _, _, h2⟩ := h1
  obtain ⟨_, _, _, _, _, h3⟩ := h2
  exact h3
""" + source[stop:]


def mutate_rejection(source: str) -> str:
    """Leave successful callers inhabited; erase only ABI-rejected callers."""
    assert source.count("  else R\n") == 1
    source = source.replace("  else R\n", "  else fun _ => False\n")
    start = source.index("  · rw [ite_eq_right hz] at hpc")
    stop = source.index("\nend\nend", start)
    return source[:start] + """  · exfalso
    simp only [dataFrame, hz, ↓reduceIte] at hcall
    obtain ⟨_, _, _, _, _, h1⟩ := hcall.2.2
    obtain ⟨_, _, _, _, _, h2⟩ := h1
    obtain ⟨_, _, _, _, _, h3⟩ := h2
    exact h3
""" + source[stop:]


def compile_fixture(path: Path, source: str, success: bool) -> None:
    path.write_text(source)
    result = subprocess.run(["lake", "env", "lean", str(path)], cwd=ROOT,
                            capture_output=True, text=True, check=False)
    output = result.stdout + result.stderr
    assert (result.returncode == 0) == success, output
    if not success:
        assert "'change' tactic failed" in output and "dataFrame I0 S0 W0" in output, output
        assert "sorryAx" in output, "the concrete theorem must depend on the failed precondition proof"


def check_decoder(directory: Path, command: str) -> None:
    unit = directory.name
    namespace = f"Libp2pAsm.X64.Woof.{unit}"
    proof = (directory / "Correctness.lean").read_text()
    refinement = (directory / "Refinement.lean").read_text()
    witness = (directory / "Nonvacuity.lean").read_text()
    audit = (directory / "Axioms.lean").read_text()
    pins = audit_block(audit, unit, command + "_spec") + audit_block(audit, unit, "end_to_end")
    replaced = {namespace + ".Correctness", namespace + ".Refinement"}
    with tempfile.TemporaryDirectory(prefix="woof-nonvacuity-") as temporary:
        path = Path(temporary) / "Check.lean"
        compile_fixture(path, combine([proof, refinement, witness, pins], replaced), True)
        vacuous = mutate(proof, command)
        # Type pins alone still accept this logically empty specification.
        compile_fixture(path, combine([vacuous, refinement, pins], replaced), True)
        # The unchanged successful concrete execution exposes its false precondition.
        compile_fixture(path, combine([vacuous, refinement, witness, pins], replaced), False)
    print(f"{unit}: unchanged type pins accept vacuity; concrete execution rejects it")


def check_rejection(directory: Path, command: str) -> None:
    namespace = f"Libp2pAsm.X64.Woof.{directory.name}"
    proof = mutate_rejection((directory / "Correctness.lean").read_text())
    refinement = (directory / "Refinement.lean").read_text()
    witness = (directory / "Nonvacuity.lean").read_text()
    audit = (directory / "Axioms.lean").read_text()
    pins = audit_block(audit, directory.name, command + "_spec") + audit_block(audit, directory.name, "end_to_end")
    replaced = {namespace + ".Correctness", namespace + ".Refinement"}
    with tempfile.TemporaryDirectory(prefix="woof-reject-nonvacuity-") as temporary:
        path = Path(temporary) / "Check.lean"
        compile_fixture(path, combine([proof, refinement, pins], replaced), True)
        source = combine([proof, refinement, witness, pins], replaced)
        path.write_text(source + f"\n#print axioms {namespace}.Nonvacuity.pre1\n")
        result = subprocess.run(["lake", "env", "lean", str(path)], cwd=ROOT,
                                capture_output=True, text=True, check=False)
        output = result.stdout + result.stderr
        assert result.returncode != 0, "vacuous rejection branch passed"
        marker = f"'{namespace}.Nonvacuity.pre1' depends on axioms:"
        assert marker in output, output
        assert "sorryAx" in output.split(marker, 1)[1].split("]", 1)[0], output
    print(f"{directory.name}: ABI-rejection-only vacuity is rejected by its concrete caller")


if __name__ == "__main__":
    for unit, command in [("TopicSubscription", "decodeTopicSubscription"),
                          ("ObjectDecoding", "decodeObjectPieces")]:
        check_decoder(ROOT / "asm/x86-64/Libp2pAsm/X64/Woof" / unit, command)
        check_rejection(ROOT / "asm/x86-64/Libp2pAsm/X64/Woof" / unit, command)
