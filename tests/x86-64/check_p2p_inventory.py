#!/usr/bin/env python3
"""Compare non-PQ release inventory with the registry used by both emitters."""

from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[2]


def check_inventory(expected, actual):
    assert expected == actual, "non-PQ release inventory differs from source entrypoints"


def assembly_paths(paths):
    return {p for p in paths if Path(p).suffix.lower() in {".s", ".asm"}}


def check_sources(expected):
    allowed = {f"asm/x86-64/generated/{name}" for name in expected} | {
        "asm/x86-64/generated/nyx_woof_v1_compute_proof_chunks.s",
        "asm/x86-64/generated/nyx_woof_v1_decode_topic_subscription.s",
        "tests/x86-64/abi_probe.s", "tests/x86-64/varint_abi.s",
        "tests/x86-64/varint_encode_abi.s",
    }
    paths = subprocess.check_output(
        ["git", "ls-files", "--cached", "--others", "--exclude-standard", "-z"],
        cwd=ROOT, text=True).split("\0")
    check_inventory(allowed, assembly_paths(paths))
    for extra in ("asm/x86-64/generated/evil.S", "asm/x86-64/hand/evil.s", "evil.asm"):
        try:
            check_inventory(allowed, assembly_paths(paths + [extra]))
        except AssertionError:
            continue
        raise AssertionError(f"assembly-source mutation survived: {extra}")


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
    check_sources(expected)
    print("Non-PQ source/release inventory matches; missing and extra artifacts rejected")


if __name__ == "__main__":
    main()
