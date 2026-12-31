"""Wire-format cases and a direct protobuf projection for native differential tests."""

import random


def varint(value: int, width: int = 0) -> bytes:
    encoded = []
    while value >= 128:
        encoded.append((value & 127) | 128)
        value >>= 7
    encoded.append(value)
    while len(encoded) < width:
        encoded[-1] |= 128
        encoded.append(0)
    return bytes(encoded)


def topic(value: bytes, width: int = 0) -> bytes:
    return varint(10, width) + varint(len(value), width) + value


class Malformed(Exception):
    pass


def read_varint(data: bytes, offset: int) -> tuple[int, int]:
    value = 0
    for index in range(10):
        if offset == len(data):
            raise Malformed
        byte = data[offset]
        offset += 1
        if index == 9 and byte > 1:
            raise Malformed
        value |= (byte & 127) << (7 * index)
        if byte < 128:
            return value, offset
    raise Malformed


def skip_value(data: bytes, offset: int, wire: int) -> int:
    if wire == 0:
        return read_varint(data, offset)[1]
    length = 8 if wire == 1 else 4
    if offset + length > len(data):
        raise Malformed
    return offset + length


def reference(data: bytes) -> tuple[int, int, int]:
    if len(data) >= 2**31:
        return 1, 0, 0
    offset, groups, result = 0, [], None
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
                if number == 1 and not groups:
                    result = (0, offset, length)
                offset += length
            elif wire == 3:
                if len(groups) == 100:
                    return 8, 0, 0
                groups.append(number)
            elif not groups or groups.pop() != number:
                raise Malformed
        if groups:
            raise Malformed
        return result if result is not None else (7, 0, 0)
    except Malformed:
        return 6, 0, 0


def directed_cases() -> list[bytes]:
    cases = [b"", topic(b""), topic(b"alpha"), topic(b"\xff\x00\x80")]
    for width in range(1, 11):
        cases += [topic(b"last", width), topic(b"first") + topic(b"", width)]
    for number in (1, 2, 19000, 19999, 2**29 - 1):
        for width in (0, 10):
            records = [varint(number * 8, width) + varint(2**64 - 1),
                       varint(number * 8 + 1, width) + bytes(8),
                       varint(number * 8 + 2, width) + b"\0",
                       varint(number * 8 + 3, width) + topic(b"nested")
                       + varint(number * 8 + 4, width),
                       varint(number * 8 + 5, width) + bytes(4)]
            for record in records:
                cases += [record, topic(b"before") + record, record + topic(b"after")]
                cases += [topic(b"ok") + record[:i] for i in range(len(record))]
    for depth in (0, 1, 2, 99, 100, 101, 102):
        start = b"".join(varint(8 * (i + 2) + 3) for i in range(depth))
        end = b"".join(varint(8 * (i + 2) + 4) for i in reversed(range(depth)))
        cases += [start + topic(b"inner") + end, topic(b"outer") + start + end,
                  start + topic(b"inner") + end + topic(b"outer"),
                  topic(b"outer") + start + end[:-1], start + b"\x0c" + end]
    for tag in (0, 1, 7, 14, 15, 2**32, 2**64 - 1):
        cases += [topic(b"ok") + varint(tag), varint(tag, 10) + b"\0"]
    for length in (127, 128, 16383, 16384, 28211, 65536):
        cases += [topic(b"x" * length), topic(b"x" * length, 10)]
    for length in (2**31 - 1, 2**31, 2**32 - 1, 2**64 - 1):
        cases += [b"\x0a" + varint(length), b"\x12" + varint(length)]
    cases += [topic(b"ok") + b"\x80" * n for n in range(1, 12)]
    cases += [b"\x0a" + b"\x80" * 9 + bytes([last]) for last in range(256)]
    return cases


def cases() -> list[bytes]:
    rng = random.Random(8529)
    examples = directed_cases()
    examples += [bytes([a, b]) for a in range(256) for b in range(256)]
    for _ in range(20000):
        data = rng.randbytes(rng.randrange(0, 80))
        examples += [data, topic(b"prefix") + data]
    for _ in range(3000):
        original = rng.choice(examples[:1200])
        if original:
            index = rng.randrange(len(original))
            examples.append(original[:index] + rng.randbytes(1) + original[index + 1:])
    return examples
