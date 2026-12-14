"""Waggle protobuf acceptance and ABI boundary cases."""
from dataclasses import dataclass, replace
import itertools
import json
from pathlib import Path
import random
import struct

ROOT = Path(__file__).resolve().parents[2]


@dataclass(frozen=True)
class Case:
    label: str
    routine: str
    data: bytes
    output: bytes = b""
    descriptor: bytes = bytes(56)
    status: int = 0
    capacity: int = 56
    descriptor_capacity: int = 56
    registers: tuple = ()
    early: bool = False
    fields: tuple = ()


def varint(value):
    result = bytearray()
    while value >= 128:
        result.append((value & 127) | 128)
        value >>= 7
    return bytes(result) + bytes([value])


def record(fields):
    words, data = [0] * 7, b""
    for i, field in enumerate(fields):
        if field is not None:
            words[0] |= 1 << i
            words[1 + 2*i:3 + 2*i] = [len(data), len(field)]
            data += field
    return struct.pack("<7Q", *words), data


def valid_cases(oracle):
    rng = random.Random(8529)
    topics = [(b"",), (b"A",)] + [(rng.randbytes(n),) for n in (2, 127, 128, 255, 16384)]
    objects = [(b"", None, None), (b"obj", b"", None), (b"id", None, b""),
               (b"id", b"meta", b"pieces"), (b"", b"", b""),
               (rng.randbytes(48), rng.randbytes(16), rng.randbytes(300))]
    fixture = json.loads((ROOT / "tests/waggle-s1-fixtures.json").read_text())
    assert bytes.fromhex(fixture["protocol_id"]) == b"/waggle/1.0", "pinned draft protocol ID"
    topics.append((bytes.fromhex(fixture["subscription_topic"]),))
    objects.append(tuple(bytes.fromhex(fixture[key]) for key in
                         ("pieces_object", "pieces_metadata", "pieces_content")))
    cases = []
    for kind, groups in (("topic", topics), ("pieces", objects)):
        for i, fields in enumerate(groups):
            request = {"op": "enc", "kind": kind,
                       "fields": [None if f is None else f.hex() for f in fields]}
            encoded = oracle([request])[0]
            assert encoded["ok"]
            wire = bytes.fromhex(encoded["wire"])
            descriptor, data = record(fields)
            cases.append(Case(f"valid-{i}", "encode-" + kind, data, wire, descriptor,
                              capacity=len(wire), fields=fields))
            cases.append(decode_case(oracle, kind, f"valid-{i}", wire))
    permutations = list(itertools.permutations([b"\x12\x01A", b"\x1a\x00", b"\x22\x01B"]))
    for i, parts in enumerate(permutations):
        cases.append(decode_case(oracle, "pieces", f"order-{i}", b"".join(parts)))
    for kind, tag in (("topic", 10), ("pieces", 18)):
        for width in (2, 5, 10):
            wire = bytes([tag | 128]) + b"\x80" * (width - 2) + b"\x00\x80\x00"
            cases.append(decode_case(oracle, kind, f"nonminimal-{width}", wire))
    return cases


def decode_case(oracle, kind, label, wire):
    result = oracle([{"op": "dec", "kind": kind, "wire": wire.hex()}])[0]
    assert result["ok"], label
    return Case(label, "decode-" + kind, wire, struct.pack("<7Q", *result["descriptor"]),
                fields=tuple(None if f is None else bytes.fromhex(f) for f in result["fields"]))


def invalid_cases():
    cases = []
    for kind, tag in (("topic", 10), ("pieces", 18)):
        wires = [
            ("empty", b"", 7), ("tag-truncated", b"\x80", 1),
            ("tag-overflow", b"\xff" * 10, 2),
            ("tag-uint32", varint(2**32 + tag), 6),
            ("field-zero", b"\x02\x00", 6), ("wire-type", bytes([tag - 2, 0]), 6),
            ("unknown-low", b"\x0a\x00" if kind == "pieces" else b"\x02\x00", 6),
            ("unknown-high", b"\x2a\x00", 6),
            ("length-missing", bytes([tag]), 1),
            ("length-truncated", bytes([tag, 128]), 1),
            ("length-overflow", bytes([tag]) + varint(2**32), 2),
            ("payload-truncated", bytes([tag, 2, 65]), 1),
            ("duplicate", bytes([tag, 0, tag, 0]), 8),
        ]
        for label, wire, status in wires:
            cases.append(Case(label, "decode-" + kind, wire, status=status))
    cases.append(Case("required-missing", "decode-pieces", b"\x1a\x00", status=7))
    cases.append(Case("duplicate-optional", "decode-pieces", b"\x12\x00\x1a\x00\x1a\x00", status=8))
    return cases


def abi_cases():
    cases = []
    for kind in ("topic", "pieces"):
        tag = 10 if kind == "topic" else 18
        descriptor, data = record((b"A",) if kind == "topic" else (b"A", None, None))
        enc = Case("capacity-short", "encode-" + kind, data, descriptor=descriptor,
                   capacity=2, status=5)
        dec = Case("capacity-short", "decode-" + kind, bytes([tag, 1, 65]),
                   capacity=55, descriptor_capacity=55, status=5, early=True)
        cases.extend([enc, dec])
        for base in (enc, dec):
            for register in (10, 12):
                cases.append(replace(base, label=f"wrap-x{register}", capacity=56,
                                     descriptor_capacity=56, status=4, early=True,
                                     registers=((register, 2**64 - 8), (11, 16))))
            cases.append(replace(base, label="unaligned-descriptor", status=4, early=True,
                                 capacity=56, descriptor_capacity=56,
                                 registers=((12, (0x500009 if base.routine.startswith("encode") else 0x300009)),)))
            cases.append(replace(base, label="unaligned-stack", status=4, early=True,
                                 capacity=56, descriptor_capacity=56, registers=((2, 0x400f81),)))
        cases.append(replace(enc, label="missing-required", capacity=56, status=7, descriptor=bytes(56)))
        cases.append(replace(enc, label="unknown-mask", capacity=56, status=6,
                             descriptor=struct.pack("<7Q", 129, 0, 1, 0, 0, 0, 0)))
        cases.append(replace(enc, label="offset-beyond-input", capacity=56, status=1,
                             descriptor=struct.pack("<7Q", 1, 2, 0, 0, 0, 0, 0)))
        cases.append(replace(enc, label="length-beyond-input", capacity=56, status=1,
                             descriptor=struct.pack("<7Q", 1, 0, 2, 0, 0, 0, 0)))
        cases.append(replace(enc, label="length-uint32", capacity=56, status=2,
                             descriptor=struct.pack("<7Q", 1, 0, 2**32, 0, 0, 0, 0)))
    return cases


def overlap_cases():
    cases = []
    for kind, tag in (("topic", 10), ("pieces", 18)):
        descriptor, _ = record((b"A",))
        for encode in (True, False):
            base = Case("geometry", ("encode-" if encode else "decode-") + kind,
                        b"A" if encode else bytes([tag, 1, 65]), descriptor=descriptor,
                        status=4, early=True)
            output_reg = 14 if encode else 12
            patches = [
                ("input-output-overlap", ((output_reg, 0x200008),)),
                ("stack-input-overlap", ((10, 0x400f70),)),
                ("stack-output-overlap", ((output_reg, 0x400f50),)),
                ("stack-underflow", ((2, 0),)),
            ]
            if encode:
                patches += [
                    ("output-wrap", ((14, 2**64 - 8),)),
                    ("descriptor-output-overlap", ((14, 0x500008),)),
                    ("stack-descriptor-overlap", ((12, 0x400f50),)),
                ]
                cases.append(replace(base, label="descriptor-short", status=5,
                                     descriptor_capacity=55))
            cases.extend(replace(base, label=label, registers=regs) for label, regs in patches)
    for index in (1, 2):
        for label, offset, length, status in (("offset", 4, 0, 1), ("length", 0, 4, 1),
                                               ("uint32", 0, 2**32, 2)):
            words = [7, 0, 1, 1, 1, 2, 1]
            words[1+index*2:3+index*2] = [offset, length]
            cases.append(Case(f"optional-{index}-{label}", "encode-pieces", b"ABC",
                              descriptor=struct.pack("<7Q", *words), status=status))
    return cases


def reversed_overlap_cases():
    cases = []
    for kind in ("topic", "pieces"):
        descriptor, _ = record((b"A",))
        base = Case("geometry", "encode-" + kind, b"A", descriptor=descriptor,
                    status=4, early=True)
        stack_start = 0x400f80 - 112
        patches = [
            ("input-start-overlap", ((14, 0x200009), (11, 2))),
            ("descriptor-start-overlap", ((14, 0x500010),)),
            ("stack-input-start-overlap", ((10, stack_start - 8), (11, 16))),
            ("stack-descriptor-start-overlap", ((12, stack_start - 8),)),
            ("stack-output-start-overlap", ((14, stack_start - 8),)),
        ]
        cases.extend(replace(base, label=label, registers=registers) for label, registers in patches)
    return cases
