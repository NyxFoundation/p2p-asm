"""ObjectPieces vectors and a structural protobuf oracle independent of Lean."""

import random

from topic_cases import Malformed, read_varint, skip_value, varint

ABSENT = 2**64 - 1


def field(number: int, value: bytes, width: int = 0) -> bytes:
    return varint(number * 8 + 2, width) + varint(len(value), width) + value


def reference(data: bytes) -> tuple[int, ...]:
    if len(data) >= 2**31:
        return 1, 0, 0
    offset, groups, selected = 0, [], {}
    try:
        while offset < len(data):
            tag, offset = read_varint(data, offset)
            number, wire = tag >> 3, tag & 7
            if tag >= 2**32 or number == 0 or wire >= 6:
                raise Malformed
            if wire in (0, 1, 5):
                offset = skip_value(data, offset, wire)
            elif wire == 2:
                length, offset = read_varint(data, offset)
                if length >= 2**31 or offset + length > len(data):
                    raise Malformed
                if 2 <= number <= 4 and not groups:
                    selected[number] = (offset, length)
                offset += length
            elif wire == 3:
                if len(groups) == 100:
                    return 8, 0, 0
                groups.append(number)
            elif not groups or groups.pop() != number:
                raise Malformed
        if groups:
            raise Malformed
        if 2 not in selected:
            return 7, 0, 0
        mask = int(3 in selected) + 2 * int(4 in selected)
        spans = tuple(word for number in (2, 3, 4) for word in selected.get(number, (ABSENT, 0)))
        return (0, mask, len(data), *spans)
    except Malformed:
        return 6, 0, 0


def directed_cases() -> list[bytes]:
    examples = [b"", field(2, b""), field(3, b""), field(4, b"")]
    for width in range(1, 11):
        for mask in range(4):
            fields = [field(2, b"id", width)]
            if mask & 1:
                fields.append(field(3, b"", width))
            if mask & 2:
                fields.append(field(4, b"\xff\x00\x80", width))
            examples += [b"".join(fields), b"".join(reversed(fields))]
    for number in (1, 2, 3, 4, 5, 19000, 19999, 2**29 - 1):
        for width in (0, 10):
            records = [varint(number * 8, width) + varint(2**64 - 1),
                       varint(number * 8 + 1, width) + bytes(8),
                       field(number, b"value", width),
                       varint(number * 8 + 3, width) + field(2, b"nested")
                       + field(3, b"nested") + varint(number * 8 + 4, width),
                       varint(number * 8 + 5, width) + bytes(4)]
            for record in records:
                examples += [record, field(2, b"before") + record,
                             record + field(2, b"after")]
                examples += [field(2, b"ok") + record[:i] for i in range(len(record))]
    for depth in (0, 1, 2, 99, 100, 101, 102):
        start = b"".join(varint(8 * (i + 2) + 3) for i in range(depth))
        end = b"".join(varint(8 * (i + 2) + 4) for i in reversed(range(depth)))
        examples += [start + field(2, b"inner") + end, field(2, b"outer") + start + end,
                     start + field(4, b"inner") + end + field(2, b"outer"),
                     field(2, b"outer") + start + end[:-1], start + b"\x0c" + end]
    for number in (2, 3, 4):
        examples += [field(2, b"id") + field(number, b"first") + field(number, b"last"),
                     field(2, b"id") + field(number, b"first") + field(number, b"")]
        for length in (127, 128, 16383, 16384, 28211, 65536):
            examples += [field(2, b"id") + field(number, b"x" * length, width) for width in (0, 10)]
        for length in (2**31 - 1, 2**31, 2**32 - 1, 2**64 - 1):
            examples.append(field(2, b"id") + varint(number * 8 + 2) + varint(length))
    for tag in (0, 1, 7, 14, 15, 2**32, 2**64 - 1):
        examples += [field(2, b"ok") + varint(tag), varint(tag, 10) + b"\0"]
    examples += [field(2, b"ok") + b"\x80" * n for n in range(1, 12)]
    examples += [b"\x12" + b"\x80" * 9 + bytes([last]) for last in range(256)]
    return examples


def cases() -> list[bytes]:
    rng = random.Random(85293)
    examples = directed_cases()
    examples += [bytes([a, b]) for a in range(256) for b in range(256)]
    for _ in range(20000):
        data = rng.randbytes(rng.randrange(0, 80))
        examples += [data, field(2, b"prefix") + data]
    for _ in range(3000):
        records = [field(n, rng.randbytes(rng.randrange(64)), rng.choice((0, 10)))
                   for n in (2, 3, 4, 2, 3, 4)]
        rng.shuffle(records)
        data = b"".join(records)
        examples += [data, data[:rng.randrange(len(data) + 1)]]
    return examples
