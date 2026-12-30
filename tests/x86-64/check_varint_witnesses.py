#!/usr/bin/env python3
"""Require concrete call construction to reject vacuous shared predicates."""

from pathlib import Path
import os
import subprocess
import tempfile

from check_varint_contracts import ROOT, lean_environment, overlay_cache


def run_lean(lean, env, source, root, output=None):
    command = [lean, "--root", str(root), str(source)]
    if output is not None:
        output.parent.mkdir(parents=True, exist_ok=True)
        command.extend(["-o", str(output)])
    return subprocess.run(command, cwd=ROOT, env=env, capture_output=True, text=True, check=False)


def reject_empty_call(lean, environment, temporary):
    module = Path("Kraken/X64/SysV.lean")
    library = overlay_cache(ROOT / ".lake/packages/Kraken", temporary, module)
    source = temporary / "src" / module
    source.parent.mkdir(parents=True)
    original = (ROOT / ".lake/packages/Kraken" / module).read_text()
    marker = "  EntryAligned t ∧ t.df = false\n"
    assert original.count(marker) == 1
    source.write_text(original.replace(marker, "  False ∧ EntryAligned t ∧ t.df = false\n"))
    result = run_lean(lean, environment, source, temporary / "src", library / module.with_suffix(".olean"))
    assert result.returncode == 0, result.stdout + result.stderr
    env = dict(environment, LEAN_PATH=str(library) + os.pathsep + environment["LEAN_PATH"])
    witness = ROOT / "asm/x86-64/Libp2pAsm/X64/Varint/Concrete.lean"
    result = run_lean(lean, env, witness, ROOT / "asm/x86-64")
    output = result.stdout + result.stderr
    assert result.returncode != 0 and "False" in output, output
    print("Concrete call audit rejected an empty SysV.Call definition")


def reject_empty_frame(lean, environment, temporary):
    original = (ROOT / "asm/x86-64/Libp2pAsm/X64/Varint/Concrete.lean").read_text()
    marker = "def frame (B : List UInt8) : Mem 64 → Prop := Eq ((padding B).At (272#64 + .ofNat 64 B.length))"
    assert original.count(marker) == 1
    changed = original.replace(marker, "def frame (_B : List UInt8) : Mem 64 → Prop := fun _ => False")
    source = temporary / "FrameWitness.lean"
    source.write_text(changed)
    result = run_lean(lean, environment, source, temporary)
    output = result.stdout + result.stderr
    assert result.returncode != 0 and "Type mismatch" in output and "frame B" in output, output
    print("Concrete call audit rejected an empty caller-frame definition")


def check_witnesses():
    lean, environment = lean_environment(ROOT)
    with tempfile.TemporaryDirectory(prefix="p2p-witness-") as directory:
        temporary = Path(directory)
        reject_empty_call(lean, environment, temporary)
        reject_empty_frame(lean, environment, temporary)


if __name__ == "__main__":
    check_witnesses()
