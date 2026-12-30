"""Independent u64 LEB128 oracle and deterministic boundary/mutation corpus."""

import random


def reference(data: bytes) -> tuple[int, int, int]:
    value = 0
    for index, byte in enumerate(data[:10]):
        if index == 9 and byte > 1:
            return (1, 0, 0)
        value += (byte & 127) << (7 * index)
        if byte < 128:
            return (0, value, index + 1)
    return (1, 0, 0)


def encode(value: int) -> bytes:
    result = bytearray()
    while value >= 128:
        result.append((value & 127) | 128)
        value >>= 7
    return bytes(result + bytes([value]))


def cases() -> list[bytes]:
    result = [b""] + [bytes([a]) for a in range(256)]
    result.extend(bytes([a, b]) for a in range(256) for b in range(256))
    for width in range(1, 11):
        for byte in range(256):
            for prefix in (0x80, 0xFF):
                result.append(bytes([prefix]) * (width - 1) + bytes([byte]))
        result.append(bytes([0x80]) * width)
    boundaries = [0, 1, (1 << 64) - 1]
    for shift in range(1, 64):
        boundaries.extend([(1 << shift) - 1, 1 << shift, (1 << shift) + 1])
    for value in boundaries:
        encoded = encode(value)
        result.extend(encoded[:end] for end in range(len(encoded) + 1))
        result.extend([encoded + b"\xff" * 12, encoded + b"\x00" * 12])
        for width in range(len(encoded) + 1, 11):
            result.append(encoded[:-1] + bytes([encoded[-1] | 128])
                          + b"\x80" * (width - len(encoded) - 1) + b"\x00")
    rng = random.Random(0x0B17)
    for _ in range(20000):
        result.append(rng.randbytes(rng.randrange(32)))
        encoded = bytearray(encode(rng.getrandbits(64)))
        result.append(bytes(encoded))
        encoded[rng.randrange(len(encoded))] ^= 1 << rng.randrange(8)
        result.append(bytes(encoded))
    return result
