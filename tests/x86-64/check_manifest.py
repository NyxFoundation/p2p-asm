"""Require one checksum entry for every generated assembly, without extras."""

from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
DIRECTORY = ROOT / "asm/x86-64/generated"


def check_entries(lines: list[str], expected: set[str]) -> None:
    paths = []
    for line in lines:
        digest, path = line.split()
        assert len(digest) == 64 and all(c in "0123456789abcdef" for c in digest)
        paths.append(path)
    assert len(paths) == len(set(paths)), "duplicate checksum entry"
    assert set(paths) == expected, ("checksum file list differs", set(paths) ^ expected)


def check_manifest() -> None:
    lines = (DIRECTORY / "SHA256SUMS").read_text().splitlines()
    expected = {str(path.relative_to(ROOT)) for path in DIRECTORY.glob("*.s")}
    assert expected, "no generated assembly"
    check_entries(lines, expected)
    mutants = [lines[:-1], lines + lines[:1], lines + ["0" * 64 + "  absent.s"]]
    for mutant in mutants:
        try:
            check_entries(mutant, expected)
        except AssertionError:
            continue
        raise AssertionError("manifest check accepted missing, duplicate, or extra entry")


if __name__ == "__main__":
    check_manifest()
