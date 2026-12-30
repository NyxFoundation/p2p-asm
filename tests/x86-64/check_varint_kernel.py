#!/usr/bin/env python3
"""Replay shipped modules and contract witnesses through Lean's kernel."""

import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import time

from check_varint_contracts import ROOT, lean_environment

TARGETS = ["Libp2pAsm.X64", "CodecAsm.Spec.Codec", "CodecAsm.Refinement.Codec",
           "EmitP2pMain", "EmitP2pEncodeMain", "Tests.Varint"]
AUDIT = ROOT / "asm/x86-64/Libp2pAsm/X64/Varint/Axioms.lean"
MARKER = "\nopen Lean in\nrun_cmd do\n"
NAMESPACE = "Libp2pAsm.X64.Varint"


def compile_audit(lean, environment, directory, name, text):
    source = directory / f"{name}.lean"
    source.write_text(text)
    result = subprocess.run([lean, "--root", str(directory), "-o",
                             str(source.with_suffix(".olean")), str(source)],
                            cwd=ROOT, env=environment, capture_output=True, text=True)
    assert result.returncode == 0, result.stdout + result.stderr


def live_cache(directory):
    """Exclude artifacts for deleted experiment sources without deleting shared work."""
    cache = ROOT / ".lake/build/lib/lean"
    target = directory / "live"
    target.mkdir()
    paths = subprocess.check_output(
        ["git", "ls-files", "--cached", "--others", "--exclude-standard", "-z", "--", "*.lean"],
        cwd=ROOT, text=True).split("\0")
    for name in filter(None, paths):
        source = Path(name)
        for prefix in ("asm/x86-64", "lean", "asm"):
            if source.is_relative_to(prefix):
                source = source.relative_to(prefix)
                break
        module = source.with_suffix("")
        for artifact in (cache / module.parent).glob(module.name + ".*"):
            destination = target / artifact.relative_to(cache)
            destination.parent.mkdir(parents=True, exist_ok=True)
            if not destination.exists():
                shutil.copy2(artifact, destination)
    return target


def main():
    lean, environment = lean_environment(ROOT)
    checker = str(Path(lean).with_name("leanchecker"))
    text = AUDIT.read_text()
    assert text.count(MARKER) == 1
    with tempfile.TemporaryDirectory(prefix="kernel-replay-") as directory:
        directory = Path(directory)
        library = live_cache(directory)
        audits = directory / "audits"
        audits.mkdir()
        cache = (ROOT / ".lake/build/lib/lean").resolve()
        dependencies = [p for p in environment["LEAN_PATH"].split(os.pathsep)
                        if (ROOT / p).resolve() != cache]
        env = dict(environment, LEAN_NUM_THREADS="1", LEAN_PATH=os.pathsep.join([str(audits), str(library), *dependencies]))
        compile_audit(lean, env, audits, "KernelAudit", text)
        start = time.monotonic()
        result = subprocess.run([checker, "-v", *TARGETS, "KernelAudit"], cwd=ROOT,
                                env=env, capture_output=True, text=True)
        assert result.returncode == 0, result.stdout + result.stderr
        print(result.stdout, end="")
        print(f"Kernel replay passed in {time.monotonic() - start:.2f} seconds")
        injection = ("\nset_option debug.skipKernelTC true in\nopen Lean in\n"
                     "run_cmd Lean.Elab.Command.liftCoreM <| addDecl (.thmDecl { "
                     f"name := `{NAMESPACE}.kernelHole, levelParams := [], "
                     "type := mkConst ``False, value := mkConst ``True.intro })\n")
        compile_audit(lean, env, audits, "SkippedKernel", text.replace(MARKER, injection + MARKER))
        result = subprocess.run([checker, "SkippedKernel"], cwd=ROOT, env=env,
                                capture_output=True, text=True)
        output = result.stdout + result.stderr
        assert result.returncode != 0 and "kernelHole" in output, output
        print("Kernel replay rejected a false theorem inserted with kernel checking disabled")


if __name__ == "__main__":
    main()
