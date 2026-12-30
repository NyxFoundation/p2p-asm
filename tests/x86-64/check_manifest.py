"""Require exactly the emitter's proved entry points, and regenerate every assembly."""

import hashlib
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[2]
DIRECTORY = ROOT / "asm/x86-64/generated"
EMITTER = ROOT / ".lake/build/bin/emit-woof"


def emitted_entries() -> list[tuple[str, str, str]]:
    listing = subprocess.check_output([EMITTER, "--list"], cwd=ROOT, text=True)
    entries = [tuple(line.split("\t")) for line in listing.splitlines()]
    assert entries and all(len(entry) == 3 for entry in entries)
    assert all(re.fullmatch(r"[A-Za-z][A-Za-z0-9]*", part)
               for entry in entries for part in entry[:2])
    assert all(re.fullmatch(r"nyx_woof_v1_[a-z_]+", entry[2]) for entry in entries)
    for index in range(3):
        assert len({entry[index] for entry in entries}) == len(entries), "duplicate emitter entry"
    return entries


def check_entries(lines: list[str], expected: set[str]) -> None:
    paths = []
    for line in lines:
        digest, path = line.split()
        assert len(digest) == 64 and all(c in "0123456789abcdef" for c in digest)
        paths.append(path)
    assert len(paths) == len(set(paths)), "duplicate checksum entry"
    assert set(paths) == expected, ("checksum file list differs", set(paths) ^ expected)


def check_directory(directory: Path, entries: list[tuple[str, str, str]]) -> None:
    expected = {f"asm/x86-64/generated/{symbol}.s" for _, _, symbol in entries}
    actual = {f"asm/x86-64/generated/{path.name}" for path in directory.glob("*.s")}
    assert actual == expected, "assembly directory differs from emitter entry points"
    lines = (directory / "SHA256SUMS").read_text().splitlines()
    check_entries(lines, expected)
    digests = {Path(path).name: digest for digest, path in map(str.split, lines)}
    for command, _, symbol in entries:
        name = f"{symbol}.s"
        emitted = subprocess.check_output([EMITTER, command], cwd=ROOT)
        stored = (directory / name).read_bytes()
        assert emitted == stored, f"regenerated assembly differs: {name}"
        assert hashlib.sha256(stored).hexdigest() == digests[name], name


def check_manifest() -> None:
    entries = emitted_entries()
    expected = {f"asm/x86-64/generated/{symbol}.s" for _, _, symbol in entries}
    check_directory(DIRECTORY, entries)
    lines = (DIRECTORY / "SHA256SUMS").read_text().splitlines()
    mutants = [lines[:-1], lines + lines[:1], lines + ["0" * 64 + "  absent.s"]]
    for mutant in mutants:
        try:
            check_entries(mutant, expected)
        except AssertionError:
            continue
        raise AssertionError("manifest accepted missing, duplicate, or extra entry")
    with tempfile.TemporaryDirectory(prefix="woof-manifest-") as temporary:
        directory = Path(temporary) / "generated"
        shutil.copytree(DIRECTORY, directory)
        extra = directory / "nyx_woof_v1_unproved.s"
        extra.write_text(".text\nret\n")
        with (directory / "SHA256SUMS").open("a") as manifest:
            manifest.write(hashlib.sha256(extra.read_bytes()).hexdigest()
                           + f"  asm/x86-64/generated/{extra.name}\n")
        try:
            check_directory(directory, entries)
        except AssertionError:
            return
        raise AssertionError("manifest accepted an unproved assembly and matching checksum")


if __name__ == "__main__":
    check_manifest()
