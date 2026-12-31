#!/usr/bin/env python3
"""Compare the ObjectPieces projection with official Go protobuf semantics."""

from collections import Counter
import json
from pathlib import Path
import subprocess
import tempfile

from check_go_topic import oversized_group_tag
from check_objects import ASSEMBLY, ROOT, compile_library, invoke, native, oracle_vectors, run
from objects_cases import ABSENT, cases, field, varint


def compare(data: bytes, expected: tuple, actual: tuple, official: list[str]) -> str:
    assert actual == expected, (data.hex(), expected, actual)
    status, go_status = expected[0], int(official[0])
    assert go_status in (0, 6, 7), official
    if status == go_status:
        if status == 0:
            payloads = []
            for i in range(3):
                offset, length = expected[3 + 2 * i:5 + 2 * i]
                payloads.append("absent" if offset == ABSENT else data[offset:offset + length].hex() or "-")
            assert official[1:] == payloads, (data.hex(), payloads, official)
        return "both_accept" if status == 0 else "both_reject"
    if status == 8:
        return "known_group_depth_over_100"
    if status == 6 and go_status in (0, 7) and oversized_group_tag(data):
        return "known_oversized_tag_inside_unknown_group"
    raise AssertionError(("unexpected Go/native difference", data.hex(), expected, official))


def main() -> None:
    examples = cases()
    for tag in (2**32, 2**32 + 8, 2**35):
        examples.append(b"\x13" + varint(tag) + b"\0\x14" + field(2, b"outer"))
    expected = oracle_vectors(examples)
    counts = Counter()
    with tempfile.TemporaryDirectory(prefix="woof-objects-go-") as temporary:
        directory = Path(temporary)
        binary = directory / "go-objects"
        subprocess.run(["go", "build", "-mod=readonly", "-o", str(binary), "."],
                       cwd=ROOT / "tests/x86-64/go-topic", check=True, capture_output=True)
        lines = [data.hex() if data else "-" for data in examples]
        output = run(str(binary), "objects-decode", input=("\n".join(lines) + "\n").encode()).stdout
        official = [line.split() for line in output.decode().splitlines()]
        assert len(official) == len(examples)
        call = native(compile_library("gcc", ASSEMBLY, directory))
        for data, lean, go in zip(examples, expected, official):
            counts[compare(data, lean, invoke(call, data), go)] += 1
    for name in ("both_accept", "both_reject", "known_group_depth_over_100",
                 "known_oversized_tag_inside_unknown_group"):
        assert counts[name] > 0, ("missing coverage", name)
    report = {"protobuf": "google.golang.org/protobuf v1.36.12", "cases": len(examples), "results": dict(counts)}
    path = ROOT / ".lake/build/native/woof-x64/objects-go-report.json"
    path.write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
