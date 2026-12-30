#!/usr/bin/env python3
"""Reject an emitter entry without an independently typed machine contract."""

from pathlib import Path
import os
import subprocess
import tempfile

from check_varint_contracts import ROOT, lean_environment, overlay_cache


def check_exports():
    lean, environment = lean_environment(ROOT)
    module = Path("Libp2pAsm/X64/Varint/Exports.lean")
    original = (ROOT / "asm/x86-64" / module).read_text()
    marker = "def entries : List (String × Program) := [decode, encode]"
    assert original.count(marker) == 1
    changed = original.replace(marker, marker + ' ++ [("unproved", [.label "unproved", Libp2pAsm.X64.ins .ret])]')
    with tempfile.TemporaryDirectory(prefix="p2p-exports-") as directory:
        temporary = Path(directory)
        library = overlay_cache(ROOT, temporary, module)
        source = temporary / "src" / module
        source.parent.mkdir(parents=True)
        source.write_text(changed)
        env = dict(environment, LEAN_PATH=str(library) + os.pathsep + environment["LEAN_PATH"])
        subprocess.run([lean, "--root", str(temporary / "src"), str(source),
                        "-o", str(library / module.with_suffix(".olean"))], cwd=ROOT,
                       env=env, capture_output=True, text=True, check=True)
        result = subprocess.run([lean, str(ROOT / "asm/x86-64/Libp2pAsm/X64/Varint/Axioms.lean")], cwd=ROOT,
                                env=env, capture_output=True, text=True, check=False)
        output = result.stdout + result.stderr
        assert result.returncode != 0 and "certifiedEntrypoints" in output, output
        print("Contract registry rejected a registered but unproved Program")


if __name__ == "__main__":
    check_exports()
