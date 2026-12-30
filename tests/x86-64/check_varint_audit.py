#!/usr/bin/env python3
"""Apply the existing private/definition/instance negative controls to this audit."""

from pathlib import Path
import subprocess
import tempfile

from check_axiom_audit import MUTATIONS
from check_varint_contracts import check_contracts
from check_varint_witnesses import check_witnesses
from check_varint_exports import check_exports

ROOT = Path(__file__).resolve().parents[2]


def main() -> None:
    source = (ROOT / "asm/x86-64/Libp2pAsm/X64/Varint/Axioms.lean").read_text()
    marker = "\n\nopen Lean in\nrun_cmd do\n"
    assert source.count(marker) == 1
    for namespace in ("Libp2pAsm.X64.Varint", "Libp2pAsm.X64.Varint.Encode",
                      "CodecAsm.Spec.Codec", "CodecAsm.Refinement.Codec"):
        with tempfile.TemporaryDirectory(prefix="p2p-varint-audit-") as temporary:
            for name, declaration in MUTATIONS.items():
                insertion = f"\n\nnamespace {namespace}\n{declaration}\nend {namespace}"
                path = Path(temporary) / f"{name.replace('-', '_')}.lean"
                path.write_text(source.replace(marker, insertion + marker, 1))
                result = subprocess.run(["lake", "env", "lean", str(path)], cwd=ROOT,
                                        capture_output=True, text=True, check=False)
                output = result.stdout + result.stderr
                assert result.returncode != 0, f"audit accepted {name}"
                expected = ("New x86-64 axiom declaration" if name == "private-axiom"
                            else "Unexpected axiom in")
                assert expected in output and "auditHole" in output, output
                print(f"Varint audit rejected {namespace}: {name}")
    check_contracts()
    check_witnesses()
    check_exports()


if __name__ == "__main__":
    main()
