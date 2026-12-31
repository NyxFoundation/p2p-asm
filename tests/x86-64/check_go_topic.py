#!/usr/bin/env python3
"""Compare native/Lean decoding with ordinary official Go protobuf unmarshalling."""

from collections import Counter
import json
from pathlib import Path
import random
import subprocess
import tempfile

from check_topic import ASSEMBLY, ROOT, compile_library, invoke, native, oracle_vectors, run
from topic_cases import Malformed, cases, read_varint, skip_value, topic, varint


def structured_cases() -> list[bytes]:
    rng = random.Random(9328)
    examples = []
    for _ in range(10000):
        body = topic(rng.randbytes(rng.randrange(64)), rng.choice((0, 10)))
        number = rng.choice((2, 19000, 19999, 2**29 - 1))
        payload = rng.randbytes(rng.randrange(64))
        records = [varint(number * 8) + varint(rng.getrandbits(64)),
                   varint(number * 8 + 1) + rng.randbytes(8),
                   varint(number * 8 + 2) + varint(len(payload), 10) + payload,
                   varint(number * 8 + 5) + rng.randbytes(4)]
        rng.shuffle(records)
        fields = b"".join(records)
        for _ in range(rng.randrange(6)):
            fields = varint(number * 8 + 3) + fields + varint(number * 8 + 4)
        body += fields + topic(rng.randbytes(rng.randrange(64)))
        examples += [body, body[:rng.randrange(len(body) + 1)]]
    return examples


def oversized_group_tag(data: bytes) -> bool:
    """Recognize the first strict-parser failure, not an arbitrary later byte pattern."""
    offset, groups = 0, []
    try:
        while offset < len(data):
            tag, offset = read_varint(data, offset)
            if tag >= 2**32:
                return bool(groups)
            number, wire = tag >> 3, tag & 7
            if number == 0 or wire >= 6:
                return False
            if wire in (0, 1, 5):
                offset = skip_value(data, offset, wire)
            elif wire == 2:
                length, offset = read_varint(data, offset)
                if length >= 2**31 or offset + length > len(data):
                    return False
                offset += length
            elif wire == 3:
                if len(groups) == 100:
                    return False
                groups.append(number)
            elif not groups or groups.pop() != number:
                return False
    except Malformed:
        return False
    return False


def compare(data: bytes, expected: tuple, actual: tuple, official: tuple) -> str:
    assert actual == expected, (data.hex(), expected, actual)
    status, offset, length = expected
    go_status, go_topic = official
    assert go_status in (0, 6, 7), official
    if status == go_status:
        if status == 0:
            assert go_topic == data[offset:offset + length], "Go/native topic differs"
        return "both_accept" if status == 0 else "both_reject"
    # The Lean projection must independently identify the resource failure.
    # Go continues beyond depth 100, possibly reaching a later malformed suffix.
    if status == 8:
        return "known_group_depth_over_100"
    if status == 6 and go_status in (0, 7) and oversized_group_tag(data):
        return "known_oversized_tag_inside_unknown_group"
    raise AssertionError(("unexpected Go/native difference", data.hex(), expected, official))


def go_vectors(examples: list[bytes], directory: Path) -> list[tuple[int, bytes]]:
    binary = directory / "go-topic"
    module = ROOT / "tests/x86-64/go-topic"
    subprocess.run(["go", "build", "-mod=readonly", "-o", str(binary), "."], cwd=module,
                   check=True, capture_output=True)
    lines = [data.hex() if data else "-" for data in examples]
    output = run(str(binary), input=("\n".join(lines) + "\n").encode()).stdout.decode()
    result = []
    for line in output.splitlines():
        status, separator, payload = line.partition(" ")
        assert separator, line
        result.append((int(status), bytes.fromhex(payload)))
    assert len(result) == len(examples)
    return result


def negative_controls() -> None:
    good = topic(b"ok")
    controls = [(good, (0, 2, 2), (0, 2, 2), (0, b"wrong")),
                (b"\0", (6, 0, 0), (6, 0, 0), (0, b"")),
                (varint(2**32) + b"\0" + good, (6, 0, 0), (6, 0, 0), (0, b"ok")),
                (good, (0, 2, 2), (8, 0, 0), (0, b"ok"))]
    for control in controls:
        try:
            compare(*control)
        except AssertionError:
            continue
        raise AssertionError("comparison accepted a corrupted result")


def main() -> None:
    examples = cases() + structured_cases()
    for tag in (2**32, 2**32 + 8, 2**35):
        examples.append(b"\x13" + varint(tag) + b"\0\x14" + topic(b"outer"))
    expected = oracle_vectors(examples)
    counts = Counter()
    with tempfile.TemporaryDirectory(prefix="woof-topic-go-") as temporary:
        directory = Path(temporary)
        official = go_vectors(examples, directory)
        call = native(compile_library("gcc", ASSEMBLY, directory))
        for data, lean, go in zip(examples, expected, official):
            counts[compare(data, lean, invoke(call, data), go)] += 1
    for category in ("both_accept", "both_reject", "known_group_depth_over_100",
                     "known_oversized_tag_inside_unknown_group"):
        assert counts[category] > 0, f"missing coverage: {category}"
    negative_controls()
    report = {"protobuf": "google.golang.org/protobuf v1.36.12", "cases": len(examples),
              "results": dict(counts), "rejected_comparison_mutations": 4}
    path = ROOT / ".lake/build/native/woof-x64/topic-go-report.json"
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
