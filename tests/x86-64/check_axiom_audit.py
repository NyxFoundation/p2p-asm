#!/usr/bin/env python3
"""Exercise the actual audit against otherwise unused declarations with proof holes."""

from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[2]
AUDIT = ROOT / "asm/x86-64/Libp2pAsm/X64/Woof/ProofChunks/Axioms.lean"
MUTATIONS = {
    "private-theorem": "private theorem auditHole : True := by sorry",
    "private-axiom": "private axiom auditHole : True",
    "definition": "def auditHole : Nat := by sorry",
    "instance": "instance auditHole : Inhabited (Fin 97) := by sorry",
}


def main() -> None:
    source = AUDIT.read_text()
    marker = "\n\nopen Lean in\nrun_cmd do\n"
    assert source.count(marker) == 1
    with tempfile.TemporaryDirectory(prefix="woof-axiom-audit-") as temporary:
        for name, declaration in MUTATIONS.items():
            insertion = ("\n\nnamespace Libp2pAsm.X64.AuditNegativeControl\n"
                         f"{declaration}\nend Libp2pAsm.X64.AuditNegativeControl")
            path = Path(temporary) / f"{name.replace('-', '_')}.lean"
            path.write_text(source.replace(marker, insertion + marker, 1))
            result = subprocess.run(["lake", "env", "lean", str(path)], cwd=ROOT,
                                    capture_output=True, text=True, check=False)
            output = result.stdout + result.stderr
            assert result.returncode != 0, f"audit accepted {name}"
            expected = ("New x86-64 axiom declaration" if name == "private-axiom"
                        else "Unexpected axiom in")
            assert expected in output and "auditHole" in output, output
            print(f"audit rejected {name}")


if __name__ == "__main__":
    main()
