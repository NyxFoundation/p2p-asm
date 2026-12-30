#!/usr/bin/env python3
"""Compare non-PQ release inventory with the registry used by both emitters."""

from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[2]


def check_inventory(expected, actual):
    assert expected == actual, "non-PQ release inventory differs from source entrypoints"


def main():
    emit = ROOT / ".lake/build/bin/emit-p2p"
    names = subprocess.check_output([str(emit), "--list"], text=True).splitlines()
    assert names and len(names) == len(set(names))
    assert all(re.fullmatch(r"nyx_p2p_[a-z_0-9]+", name) for name in names)
    expected = {f"{name}.s" for name in names}
    generated = ROOT / "asm/x86-64/generated"
    check_inventory(expected, {path.name for path in generated.glob("nyx_p2p_*.s")})
    manifest = {line.split()[1] for line in (generated / "P2P_SHA256SUMS").read_text().splitlines()
                if line.split()[1].endswith(".s")}
    check_inventory(expected, manifest)
    for actual in (expected - {next(iter(expected))}, expected | {"nyx_p2p_unregistered.s"}):
        try:
            check_inventory(expected, actual)
        except AssertionError:
            continue
        raise AssertionError("release inventory mutation survived")
    print("Non-PQ source/release inventory matches; missing and extra artifacts rejected")


if __name__ == "__main__":
    main()
