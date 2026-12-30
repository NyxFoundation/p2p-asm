#!/usr/bin/env python3
"""Compile mutated theorem modules in isolation and require audit rejection."""

import os
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[2]



def lean_environment(root):
    lean = subprocess.check_output(["lake", "env", "which", "lean"], cwd=root,
                                   text=True).strip()
    path = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"],
                                   cwd=root, text=True).strip()
    return lean, dict(os.environ, LEAN_PATH=path)


def overlay_cache(root, temporary, module):
    """Symlink unchanged artifacts; never overwrite an original build artifact."""
    cache = root / ".lake/build/lib/lean"
    target = temporary / "lib"
    target.mkdir()
    for path in cache.rglob("*"):
        relative = path.relative_to(cache)
        if relative.parent == module.parent and path.name.startswith(module.stem + "."):
            continue
        destination = target / relative
        if path.is_dir():
            destination.mkdir(parents=True, exist_ok=True)
        else:
            destination.symlink_to(path)
    return target


def mutate_theorem(source, theorem, mutation):
    marker = f"theorem {theorem} "
    assert source.count(marker) == 1, theorem
    if mutation == "weakened":
        return source.replace(marker, marker + "(impossible : False) ", 1)
    start = source.index(marker)
    # These public contracts are the last declarations in their modules.
    end = re.search(r"^end(?:\s|$)", source[start:], re.MULTILINE)
    assert end is not None, theorem
    prefix = source[:start]
    if prefix.rstrip().endswith("-/"):
        prefix = prefix[:prefix.rindex("/--")]
    return prefix + source[start + end.start():]


def reject_mutant(root, audit, module, theorem, mutation, lean, environment):
    with tempfile.TemporaryDirectory(prefix="p2p-contract-") as directory:
        temporary = Path(directory)
        library = overlay_cache(root, temporary, module)
        path = temporary / "src" / module
        path.parent.mkdir(parents=True)
        source = (root / "asm/x86-64" / module).read_text()
        path.write_text(mutate_theorem(source, theorem, mutation))
        env = dict(environment, LEAN_PATH=str(library) + os.pathsep + environment["LEAN_PATH"])
        compiled = library / module.with_suffix(".olean")
        subprocess.run([lean, "--root", str(temporary / "src"), str(path),
                        "-o", str(compiled)], cwd=root, env=env, check=True,
                       capture_output=True, text=True)
        result = subprocess.run([lean, str(audit)], cwd=root, env=env,
                                capture_output=True, text=True, check=False)
        output = result.stdout + result.stderr
        assert result.returncode != 0 and theorem in output, output
        if mutation == "weakened":
            assert "mismatch" in output, output
        else:
            assert "Unknown" in output or "unknown" in output, output
        print(f"Contract audit rejected {mutation} {theorem}")


def check_contracts():
    lean, environment = lean_environment(ROOT)
    for suffix, theorem in (("Correctness", "decodeVarint_spec"),
                            ("Encode/Correctness", "encodeVarint_spec")):
        module = Path("Libp2pAsm/X64/Varint") / f"{suffix}.lean"
        audit = ROOT / "asm/x86-64/Libp2pAsm/X64/Varint/Axioms.lean"
        for mutation in ("deleted", "weakened"):
            reject_mutant(ROOT, audit, module, theorem, mutation, lean, environment)


if __name__ == "__main__":
    check_contracts()
