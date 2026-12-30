#!/usr/bin/env python3
"""Fail when a local WOOF/Waggle/x86-64 Lean source escapes the actual audit root."""

from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[2]
SOURCE_ROOTS = (
    (ROOT / "asm/x86-64", "Libp2pAsm/X64"),
    (ROOT, "Libp2pAsm/Waggle"),
    (ROOT, "Libp2pAsm/Woof"),
)
PROBE = """import Tests.Woof.X64Axioms
open Lean in
run_cmd do
  for name in (← getEnv).header.moduleNames do
    if (`Libp2pAsm).isPrefixOf name then logInfo m!"AUDIT_MODULE:{name}"
"""


def source_modules(roots: tuple) -> set[str]:
    modules = set()
    for root, subtree in roots:
        paths = list((root / subtree).rglob("*.lean"))
        top = root / f"{subtree}.lean"
        if top.exists():
            paths.append(top)
        modules.update(".".join(path.relative_to(root).with_suffix("").parts) for path in paths)
    return modules


def check_coverage(required: set[str], imported: set[str]) -> None:
    missing = required - imported
    if missing:
        raise ValueError(f"Lean sources missing from the axiom audit: {sorted(missing)}")


def main() -> None:
    with tempfile.TemporaryDirectory(prefix="woof-audit-imports-") as temporary:
        path = Path(temporary) / "Check.lean"
        path.write_text(PROBE)
        result = subprocess.run(["lake", "env", "lean", str(path)], cwd=ROOT,
                                capture_output=True, text=True, check=True)
        imported = {line.split("AUDIT_MODULE:", 1)[1] for line in result.stdout.splitlines()
                    if "AUDIT_MODULE:" in line}
        consumer = Path(temporary) / "Consumer.lean"
        consumer.write_text("import Libp2pAsm.X64\ndef main : IO Unit := pure ()\n")
        subprocess.run(["lake", "env", "lean", str(consumer)], cwd=ROOT, check=True)
        required = source_modules(SOURCE_ROOTS)
        check_coverage(required, imported)
        orphan = Path(temporary) / "Libp2pAsm/X64/Unimported.lean"
        orphan.parent.mkdir(parents=True)
        orphan.write_text("namespace Libp2pAsm.X64\nprivate axiom missed : False\nend Libp2pAsm.X64\n")
        with_orphan = required | source_modules(((Path(temporary), "Libp2pAsm/X64"),))
        try:
            check_coverage(with_orphan, imported)
        except ValueError as error:
            assert "Libp2pAsm.X64.Unimported" in str(error), error
        else:
            raise AssertionError("audit coverage accepted an unimported source")
        print(f"All {len(required)} local source modules are imported; orphan-source control rejected")


if __name__ == "__main__":
    main()
