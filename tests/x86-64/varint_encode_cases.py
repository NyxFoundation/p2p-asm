"""Independent width-based u64 encoder and deterministic native corpus."""

import random

MAXIMUM = (1 << 64) - 1


def reference(value: int) -> bytes:
    assert 0 <= value <= MAXIMUM
    width = max(1, (value.bit_length() + 6) // 7)
    return bytes(((value >> (7 * index)) & 127) | (128 if index + 1 < width else 0)
                 for index in range(width))


def cases() -> list[int]:
    values = set(range(1 << 16))
    values.add(MAXIMUM)
    for bit in range(64):
        values.update(((1 << bit) - 1, 1 << bit, (1 << bit) + 1))
    for shift in range(0, 64, 7):
        for digit in range(256):
            values.add((digit << shift) & MAXIMUM)
            values.add(((digit << shift) | ((1 << shift) - 1)) & MAXIMUM)
    rng = random.Random(0xE0C0DE17)
    for _ in range(20000):
        values.add(rng.getrandbits(64))
        values.add(rng.getrandbits(rng.randrange(1, 65)))
    return sorted(values)
