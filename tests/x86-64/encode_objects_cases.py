"""Independent canonical ObjectPieces encoding and deterministic payload cases."""

import random

from topic_cases import varint

Value = tuple[bytes, bytes | None, bytes | None]


def encode(value: Value) -> bytes:
    return b"".join(bytes([18 + 8 * i]) + varint(len(data)) + data
                    for i, data in enumerate(value) if data is not None)


def presence(value: Value) -> int:
    return int(value[1] is not None) + 2 * int(value[2] is not None)


def examples() -> list[Value]:
    rng = random.Random(852932)
    values = [(b"", meta, pieces) for meta in (None, b"", b"metadata")
              for pieces in (None, b"", b"pieces")]
    lengths = [*range(257), 511, 512, 1023, 1024, 4095, 4096, 16383, 16384, 16385, 28211, 65535]
    for slot in range(3):
        for n in lengths:
            data = [b"object", b"metadata", b"pieces"]
            data[slot] = rng.randbytes(n)
            values.append(tuple(data))
    for mask in range(4):
        for _ in range(1536):
            data = [rng.randbytes(rng.randrange(1024)) for _ in range(3)]
            values.append((data[0], data[1] if mask & 1 else None, data[2] if mask & 2 else None))
    return values
