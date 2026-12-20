"""Wire values checked by the independent generic Go SSZ implementation."""
from dataclasses import dataclass, replace
from pathlib import Path
import random
import struct

ROOT = Path(__file__).resolve().parents[2]
KINDS = ("id", "metadata", "data", "attestation", "header", "signed", "chunk", "piece")
# Independent fixture layout for consensus-specs pq at 4aa9b2e5 (leanVM 0.24).
XMSS_SIGNATURE_SIZE = 2264
SIGNED_MESSAGE_OFFSET = 4 + XMSS_SIGNATURE_SIZE
PIECE_BITS_OFFSET = 8 + 4 + SIGNED_MESSAGE_OFFSET + 44 + 134


@dataclass(frozen=True)
class Case:
    label: str
    routine: str
    data: bytes
    output: bytes = b""
    descriptor: bytes = bytes(152)
    status: int = 0
    capacity: int = 159
    descriptor_capacity: int = 152
    registers: tuple = ()
    early: bool = False


def u32(value):
    return struct.pack("<I", value)


def record(fields, data=None, offsets=None, present=0):
    words = [present] + [0] * 18
    payload = b""
    for slot, value in sorted(fields.items(), reverse=True):
        offset = offsets[slot] if offsets is not None else len(payload) + 3
        words[1+slot*2:3+slot*2] = [offset, len(value)]
        payload += b"gap" + value
    return struct.pack("<19Q", *words), payload if data is None else data


def values(kind, bit_count=17, chunk_size=3, present=False, seed=1):
    rng = random.Random(seed)
    bits = rng.getrandbits(bit_count).to_bytes((bit_count+7)//8, "little")
    packed = bytearray(bits + (b"\0" if bit_count % 8 == 0 else b""))
    packed[bit_count//8] |= 1 << (bit_count % 8)
    att = [rng.randbytes(128), rng.randbytes(2), bytes(packed)]
    head = [rng.randbytes(8), rng.randbytes(32)] + att
    signed = [rng.randbytes(XMSS_SIGNATURE_SIZE)] + head
    chunk = [bytes([seed % 64]), rng.randbytes(192), rng.randbytes(chunk_size)]
    groups = {"id": [rng.randbytes(48)], "metadata": [rng.randbytes(16)],
              "data": [att[0]], "attestation": att, "header": head,
              "signed": signed, "chunk": chunk}
    if kind != "piece":
        return dict(enumerate(groups[kind]))
    return dict(enumerate(signed)) | dict(enumerate(chunk, 6)) if present else dict(enumerate(chunk, 6))


def wire_value(kind, fields, present=False):
    out, offsets = bytearray(), {}
    def field(slot):
        offsets[slot] = len(out)
        out.extend(fields[slot])
    def offset(value):
        out.extend(u32(value))
    def att(first):
        offset(134)
        for slot in range(first, first+3):
            field(slot)
    def header(first):
        field(first)
        offset(44)
        field(first+1)
        att(first+2)
    def signed(first):
        offset(SIGNED_MESSAGE_OFFSET)
        field(first)
        header(first+1)
    def chunk(first):
        field(first)
        offset(197)
        field(first+1)
        field(first+2)
    if kind in ("id", "metadata", "data"):
        field(0)
    elif kind == "attestation":
        att(0)
    elif kind == "header":
        header(0)
    elif kind == "signed":
        signed(0)
    elif kind == "chunk":
        chunk(0)
    elif kind == "piece":
        offset(8)
        offset(PIECE_BITS_OFFSET + len(fields[5]) if present else 8)
        if present:
            offset(4)
            signed(0)
        chunk(6)
    descriptor, _ = record(fields, bytes(out), offsets, int(present))
    return bytes(out), descriptor


def valid_cases(oracle):
    cases = []
    sizes = [(0, 0), (1, 1), (7, 63), (8, 64), (255, 65),
             (256, 16384), (2048, 3), (32768, 16384)]
    for kind in KINDS:
        for index, (bits, chunk_size) in enumerate(sizes):
            for present in ((False, True) if kind == "piece" else (False,)):
                fields = values(kind, bits, chunk_size, present, index+1)
                wire, output = wire_value(kind, fields, present)
                response = oracle([{"op": "ssz", "kind": kind, "wire": wire.hex()}])[0]
                assert response["ok"] and response["wire"] == wire.hex(), (kind, bits, present, response)
                label = f"{kind}-bits{bits}-chunk{chunk_size}-header{int(present)}"
                cases.append(Case(label, "decode-"+kind, wire, output))
                descriptor, data = record(fields, present=int(present))
                cases.append(Case(label, "encode-"+kind, data, wire, descriptor,
                                  capacity=len(wire)+7))
    return cases


def invalid_cases():
    cases = []
    for kind in KINDS:
        fields = values(kind, present=(kind == "piece"))
        wire, _ = wire_value(kind, fields, present=(kind == "piece"))
        cases.append(Case(kind+"-empty", "decode-"+kind, b"", status=1))
        cases.append(Case(kind+"-truncated", "decode-"+kind, wire[:3], status=1))
        if kind in ("id", "metadata", "data"):
            cases.append(Case(kind+"-trailing", "decode-"+kind, wire+b"x", status=1))
        offsets = {"attestation": 0, "header": 8, "signed": 0, "chunk": 1, "piece": 0}
        if kind in offsets:
            at = offsets[kind]
            for value in (0, 1, 0xffffffff):
                bad = wire[:at] + u32(value) + wire[at+4:]
                cases.append(Case(f"{kind}-offset{value}", "decode-"+kind, bad, status=3))
    for n in (0, 4098):
        fields = values("attestation")
        fields[2] = b"\1" * n
        wire, _ = wire_value("attestation", fields)
        cases.append(Case(f"bits-length{n}", "decode-attestation", wire, status=1))
    for bits in (b"\0", bytes(4096)+b"\2"):
        fields = values("attestation")
        fields[2] = bits
        wire, _ = wire_value("attestation", fields)
        cases.append(Case(f"bits-terminator{len(bits)}", "decode-attestation", wire, status=2))
    for index in (64, 255):
        fields = values("chunk")
        fields[0] = bytes([index])
        wire, _ = wire_value("chunk", fields)
        cases.append(Case(f"chunk-index{index}", "decode-chunk", wire, status=2))
    return cases


def abi_cases(valid):
    cases = []
    for original in valid:
        if "bits0-" not in original.label:
            continue
        name = original.routine
        cases.append(replace(original, label=name+"-descriptor-capacity", output=b"",
                             descriptor_capacity=151, status=5, early=True))
        cases.append(replace(original, label=name+"-input-wrap", output=b"",
                             registers=((10, (1<<64)-1), (11, 2)), status=4, early=True))
        cases.append(replace(original, label=name+"-misaligned-descriptor", output=b"",
                             registers=((12, 3),), status=4, early=True))
        if name.startswith("encode"):
            cases.append(replace(original, label=name+"-output-capacity", output=b"",
                                 capacity=len(original.output)-1, status=5))
            bad = bytearray(original.descriptor)
            slot = 6 if name == "encode-piece" and struct.unpack_from("<Q", bad)[0] == 0 else 0
            struct.pack_into("<Q", bad, 8 + 16*slot, len(original.data)+1)
            cases.append(replace(original, label=name+"-span", descriptor=bytes(bad), output=b"", status=1))
    return cases

def encode_failures(valid):
    cases = []
    for original in valid:
        if not original.routine.startswith("encode") or "bits1-" not in original.label:
            continue
        words = list(struct.unpack("<19Q", original.descriptor))
        used = [i for i in range(9) if words[2+i*2] or words[1+i*2]]
        for slot in range(9):
            changed = list(words)
            changed[1+slot*2] = len(original.data)+1
            status = 1 if slot in used else 2
            cases.append(replace(original, label=original.label+f"-offset-slot{slot}",
                                 descriptor=struct.pack("<19Q", *changed), output=b"", status=status))
            if slot not in used:
                continue
            changed = list(words)
            changed[2+slot*2] = len(original.data)+1
            cases.append(replace(original, label=original.label+f"-length-slot{slot}",
                                 descriptor=struct.pack("<19Q", *changed), output=b"", status=1))
        changed = list(words)
        changed[0] = 2
        cases.append(replace(original, label=original.label+"-mask",
                             descriptor=struct.pack("<19Q", *changed), output=b"", status=2))
        kind = original.routine[7:]
        present = bool(words[0])
        fields = values(kind, 1, 1, present)
        variable = {"attestation": {2}, "header": {4}, "signed": {5},
                    "chunk": {2}, "piece": ({5, 8} if present else {8})}.get(kind, set())
        for slot, value in fields.items():
            if slot in variable:
                continue
            for delta in (-1, 1):
                changed_fields = fields | {slot: value[:-1] if delta < 0 else value+b"x"}
                descriptor, data = record(changed_fields, present=int(present))
                cases.append(replace(original, label=original.label+f"-width{delta}-slot{slot}",
                                     data=data, descriptor=descriptor, output=b"", status=1))
    return cases


def offset_positions(kind, wire):
    return {
        "id": [], "metadata": [], "data": [], "attestation": [0],
        "header": [8, 44],
        "signed": [0, SIGNED_MESSAGE_OFFSET+8, SIGNED_MESSAGE_OFFSET+44], "chunk": [1],
        "piece": ([0, 4, 8, 12, SIGNED_MESSAGE_OFFSET+20, SIGNED_MESSAGE_OFFSET+56,
                   struct.unpack_from("<I", wire, 4)[0]+1]
                  if struct.unpack_from("<I", wire, 4)[0] != 8 else [0, 4, 9]),
    }[kind]


def nested_decode_failures(valid, oracle):
    cases = []
    for original in valid:
        if not original.routine.startswith("decode") or "bits1-" not in original.label:
            continue
        kind, wire = original.routine[7:], original.data
        words = struct.unpack("<19Q", original.output)
        lengths = {pos+delta for pos in offset_positions(kind, wire) for delta in (0, 1, 3)}
        lengths |= {words[1+2*i]+delta for i in range(9) for delta in (-1, 0)}
        for length in sorted(n for n in lengths if 0 <= n < len(wire)):
            candidate = wire[:length]
            if oracle([{"op": "ssz", "kind": kind, "wire": candidate.hex()}])[0]["ok"]:
                continue
            status = 3 if kind == "piece" and length >= 8 and struct.unpack_from("<I", wire, 4)[0] > length else 1
            cases.append(replace(original, label=original.label+f"-truncate{length}",
                                 data=candidate, output=b"", status=status))
        for pos in offset_positions(kind, wire):
            candidate = wire[:pos]+u32(0xffffffff)+wire[pos+4:]
            cases.append(replace(original, label=original.label+f"-bad-offset{pos}",
                                 data=candidate, output=b"", status=3))
    return cases


def geometry_failures(valid, bases, sp):
    cases = []
    seen = set()
    for original in valid:
        if original.routine in seen:
            continue
        seen.add(original.routine)
        encode = original.routine.startswith("encode")
        desc = bases[4 if encode else 2]+8
        mutations = [("stack-align", ((2, sp+1),)), ("stack-small", ((2, 0),)),
                     ("descriptor-wrap", ((12, (1<<64)-8),)),
                     ("input-stack", ((10, sp-8), (11, 16))),
                     ("descriptor-stack", ((12, sp-8),))]
        if encode:
            mutations += [("output-wrap", ((14, (1<<64)-1), (15, 2))),
                          ("input-output", ((14, bases[1]+8), (11, 1))),
                          ("output-before-input", ((14, bases[1]), (11, 1))),
                          ("descriptor-output", ((14, desc),)),
                          ("output-before-descriptor", ((14, desc-8),)),
                          ("output-stack", ((14, sp-8),))]
        else:
            mutations += [("input-descriptor", ((10, desc), (11, 1))),
                          ("descriptor-before-input", ((10, desc+8), (11, 1)))]
        for label, registers in mutations:
            cases.append(replace(original, label=original.routine+"-"+label,
                                 output=b"", registers=registers, status=4, early=True))
    return cases

def container_value_failures():
    cases = []
    for kind in ("attestation", "header", "signed", "piece"):
        slot = {"attestation": 2, "header": 4, "signed": 5, "piece": 5}[kind]
        for bits, status in ((b"", 1), (b"\0", 2), (bytes(4096)+b"\2", 2), (b"\1"*4098, 1)):
            fields = values(kind, present=(kind == "piece")) | {slot: bits}
            wire, _ = wire_value(kind, fields, kind == "piece")
            cases.append(Case(f"{kind}-bad-bits-{len(bits)}-{status}", "decode-"+kind, wire, status=status))
    for present in (False, True):
        for index in (64, 255):
            fields = values("piece", present=present) | {6: bytes([index])}
            wire, _ = wire_value("piece", fields, present)
            cases.append(Case(f"piece-header{int(present)}-bad-index{index}", "decode-piece", wire, status=2))
        fields = values("piece", chunk_size=16385, present=present)
        wire, _ = wire_value("piece", fields, present)
        cases.append(Case(f"piece-header{int(present)}-chunk-large", "decode-piece", wire, status=1))
    fields = values("piece", present=True)
    wire, descriptor = wire_value("piece", fields, True)
    words = struct.unpack("<19Q", descriptor)
    cuts = {p+d for p in offset_positions("piece", wire) for d in (0, 1, 3)}
    cuts |= {words[1+2*i]+d for i in range(9) for d in (-1, 0)}
    for length in sorted(n for n in cuts if 8 <= n < struct.unpack_from("<I", wire, 4)[0]+197):
        end = min(length, struct.unpack_from("<I", wire, 4)[0])
        candidate = wire[:4] + u32(end) + wire[8:length]
        cases.append(Case(f"piece-header-boundary{length}", "decode-piece", candidate, status=1))
    return cases


def legacy_signature_failures():
    header, _ = wire_value("header", values("header"))
    chunk, _ = wire_value("chunk", values("chunk"))
    signed = u32(2408) + bytes(2404) + header
    piece = u32(8) + u32(12 + len(signed)) + u32(4) + signed + chunk
    return [Case("legacy-2404-signature", "decode-"+kind, wire, status=3)
            for kind, wire in (("signed", signed), ("piece", piece))]
