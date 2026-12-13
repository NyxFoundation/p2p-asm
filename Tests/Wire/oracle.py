"""Independent reference for the waggle/WOOF wire formats (test-only).

Implements the same wire rules as Libp2pAsm.Waggle.Codec and
Libp2pAsm.Woof.Codec without importing them:
- protobuf: waggle v1 draft (libp2p/specs #732), fields are length-delimited
  bytes (wire type 2); length varints are protobuf uint64 on decode and
  minimal LEB128 on encode.
- SSZ: EIP-8529 draft layouts, offsets uint32 LE interleaved in field order,
  bit packing LSB-first, progressive bit lists serialized like bit lists with
  a terminator bit.

Error names match the Lean codecs so the differential runner can assert them.
"""

U64 = 2 ** 64
U32 = 2 ** 32


class WireError(Exception):
    def __init__(self, name):
        super().__init__(name)
        self.name = name


# ---------------------------------------------------------------- protobuf

def leb128(value):
    assert 0 <= value < 2 ** 63
    out = bytearray()
    while True:
        byte = value % 128
        value //= 128
        if value:
            out.append(0x80 | byte)
        else:
            out.append(byte)
            break
    return bytes(out)


def pb_field(field, payload):
    return bytes([field * 8 + 2]) + leb128(len(payload)) + payload


def pb_varint_encode_minimal(value):
    return leb128(value)


def pb_varint_decode(data):
    """Protobuf uint64: up to ten bytes, tenth byte zero or one, non-minimal
    forms accepted."""
    value = 0
    for i, byte in enumerate(data):
        if i == 9:
            if byte > 1:
                raise WireError("varint")
            value += (byte * (2 ** 63))
            return value, 10
        value += (byte % 128) << (7 * i)
        if byte < 0x80:
            return value, i + 1
    raise WireError("truncated")


def enc_topic_subscription(topic_id):
    return pb_field(1, topic_id)


def enc_object_pieces(object_id, pieces_metadata=None, pieces=None):
    out = pb_field(2, object_id)
    if pieces_metadata is not None:
        out += pb_field(3, pieces_metadata)
    if pieces is not None:
        out += pb_field(4, pieces)
    return out


def pb_split(data):
    fields = []
    pos = 0
    while pos < len(data):
        tag = data[pos]
        pos += 1
        if tag % 8 != 2:
            raise WireError("wireType")
        field = tag // 8
        length, consumed = pb_varint_decode(data[pos:])
        pos += consumed
        if length > len(data) - pos:
            raise WireError("truncated")
        fields.append((field, data[pos:pos + length]))
        pos += length
    return fields


def dec_topic_subscription(data):
    fields = pb_split(data)
    if any(number != 1 for number, _ in fields):
        raise WireError("fieldUnknown")
    one, zero = [], []
    for number, payload in fields:
        if number == 1:
            one.append(payload)
        else:
            zero.append(payload)
    if len(one) > 1:
        raise WireError("fieldDuplicate")
    if not one:
        raise WireError("fieldMissing")
    return one[0]


def dec_object_pieces(data):
    fields = pb_split(data)
    if any(number < 2 or number > 4 for number, _ in fields):
        raise WireError("fieldUnknown")
    found = {2: [], 3: [], 4: []}
    for number, payload in fields:
        found[number].append(payload)
    if len(found[2]) > 1 or len(found[3]) > 1 or len(found[4]) > 1:
        raise WireError("fieldDuplicate")
    if not found[2]:
        raise WireError("fieldMissing")
    pieces_metadata = found[3][0] if found[3] else None
    pieces = found[4][0] if found[4] else None
    return found[2][0], pieces_metadata, pieces


# ---------------------------------------------------------------- SSZ bits

def pack_bits(bits):
    out = bytearray((len(bits) + 7) // 8)
    for i, bit in enumerate(bits):
        if bit:
            out[i // 8] |= 1 << (i % 8)
    return bytes(out)


def unpack_bits(data):
    return [(byte >> j) & 1 == 1 for byte in data for j in range(8)]


def pack_bitvector(bits, width):
    if len(bits) != width:
        raise WireError("length")
    return pack_bits(bits)


def unpack_bitvector(width, data):
    if len(data) != (width + 7) // 8:
        raise WireError("length")
    return unpack_bits(data)[:width]


def pack_bitlist(bits):
    return pack_bits(list(bits) + [True])


def unpack_bitlist(data):
    if not data:
        raise WireError("bits")
    if data[-1] == 0:
        raise WireError("bits")
    terminator = (len(data) - 1) * 8 + data[-1].bit_length() - 1
    return unpack_bits(data)[:terminator]


def u64le(value):
    if value >= U64:
        raise WireError("range")
    return value.to_bytes(8, "little")


def u32le(value):
    if value >= U32:
        raise WireError("range")
    return value.to_bytes(4, "little")


def le_number(data, offset, size):
    if offset + size > len(data):
        raise WireError("truncated")
    return int.from_bytes(data[offset:offset + size], "little")


def root32(root):
    if len(root) != 32:
        raise WireError("length")
    return root


# ------------------------------------------------------------- WOOF values

TOTAL_PROOF_CHUNKS = 64
PROOF_CHUNK_INCLUSION_PROOF_DEPTH = 6
MAX_PROOF_CHUNK_SIZE = 16384
XMSS_SIGNATURE_SIZE = 2404
MAX_SIGNED_AGGREGATE_HEADER_SIZE = 6683
MAX_COMMITTEES_PER_SLOT_PQ = 16
COMMITTEE_BITS_BYTES = (MAX_COMMITTEES_PER_SLOT_PQ + 7) // 8


def enc_attestation_data(d):
    return (u64le(d["slot"]) + u64le(d["index"]) + root32(d["bb"])
            + u64le(d["se"]) + root32(d["sr"])
            + u64le(d["te"]) + root32(d["tr"]))


def dec_attestation_data(data):
    if len(data) != 128:
        raise WireError("length")
    return {
        "slot": le_number(data, 0, 8),
        "index": le_number(data, 8, 8),
        "bb": data[16:48],
        "se": le_number(data, 48, 8),
        "sr": data[56:88],
        "te": le_number(data, 88, 8),
        "tr": data[96:128],
    }


def enc_attestation(a):
    data = enc_attestation_data(a["data"])
    committee_bits = pack_bitvector(a["committee_bits"], MAX_COMMITTEES_PER_SLOT_PQ)
    aggregation_bits = pack_bitlist(a["aggregation_bits"])
    offset = 4 + len(data) + len(committee_bits)
    return u32le(offset) + data + committee_bits + aggregation_bits


def dec_attestation(data):
    fixed_region = 4 + 128 + COMMITTEE_BITS_BYTES
    if len(data) < fixed_region + 1:
        raise WireError("truncated")
    if le_number(data, 0, 4) != fixed_region:
        raise WireError("offset")
    attestation_data = dec_attestation_data(data[4:132])
    committee_bits = unpack_bitvector(MAX_COMMITTEES_PER_SLOT_PQ, data[132:fixed_region])
    aggregation_bits = unpack_bitlist(data[fixed_region:])
    return {"aggregation_bits": aggregation_bits, "data": attestation_data,
            "committee_bits": committee_bits}


def enc_aggregate_id(aggregate_id):
    return (u64le(aggregate_id["slot"]) + u64le(aggregate_id["aggregator_index"])
            + root32(aggregate_id["root"]))


def dec_aggregate_id(data):
    if len(data) != 48:
        raise WireError("length")
    return {"slot": le_number(data, 0, 8),
            "aggregator_index": le_number(data, 8, 8),
            "root": data[16:48]}


def enc_aggregate_header(h):
    if h["aggregator_index"] >= U64:
        raise WireError("range")
    root = root32(h["root"])
    attestation = enc_attestation(h["aggregate"])
    return u64le(h["aggregator_index"]) + u32le(44) + root + attestation


def dec_aggregate_header(data):
    if len(data) < 44:
        raise WireError("truncated")
    if le_number(data, 8, 4) != 44:
        raise WireError("offset")
    aggregate = dec_attestation(data[44:])
    return {"aggregator_index": le_number(data, 0, 8),
            "aggregate": aggregate,
            "root": data[12:44]}


def enc_signed_aggregate_header(s):
    if len(s["signature"]) != XMSS_SIGNATURE_SIZE:
        raise WireError("length")
    message = enc_aggregate_header(s["message"])
    if 4 + XMSS_SIGNATURE_SIZE + len(message) > MAX_SIGNED_AGGREGATE_HEADER_SIZE:
        raise WireError("length")
    return u32le(4 + XMSS_SIGNATURE_SIZE) + s["signature"] + message


def dec_signed_aggregate_header(data):
    if len(data) > MAX_SIGNED_AGGREGATE_HEADER_SIZE:
        raise WireError("length")
    if len(data) < 4 + XMSS_SIGNATURE_SIZE:
        raise WireError("truncated")
    if le_number(data, 0, 4) != 4 + XMSS_SIGNATURE_SIZE:
        raise WireError("offset")
    message = dec_aggregate_header(data[4 + XMSS_SIGNATURE_SIZE:])
    return {"message": message,
            "signature": data[4:4 + XMSS_SIGNATURE_SIZE]}


def enc_proof_chunk_metadata(m):
    return (pack_bitvector(m["have"], TOTAL_PROOF_CHUNKS)
            + pack_bitvector(m["request"], TOTAL_PROOF_CHUNKS))


def dec_proof_chunk_metadata(data):
    if len(data) != 2 * ((TOTAL_PROOF_CHUNKS + 7) // 8):
        raise WireError("length")
    return {"have": unpack_bitvector(TOTAL_PROOF_CHUNKS, data[0:8]),
            "request": unpack_bitvector(TOTAL_PROOF_CHUNKS, data[8:16])}


def enc_proof_chunk(c):
    if c["index"] >= 2 ** 8:
        raise WireError("range")
    if len(c["chunk"]) > MAX_PROOF_CHUNK_SIZE:
        raise WireError("length")
    if len(c["proof"]) != PROOF_CHUNK_INCLUSION_PROOF_DEPTH:
        raise WireError("length")
    branch = b"".join(root32(root) for root in c["proof"])
    return bytes([c["index"]]) + u32le(1 + 4 + len(branch)) + branch + c["chunk"]


def dec_proof_chunk(data):
    fixed_region = 1 + 4 + PROOF_CHUNK_INCLUSION_PROOF_DEPTH * 32
    if len(data) < fixed_region:
        raise WireError("truncated")
    if le_number(data, 1, 4) != fixed_region:
        raise WireError("offset")
    chunk = data[fixed_region:]
    if len(chunk) > MAX_PROOF_CHUNK_SIZE:
        raise WireError("length")
    return {"index": data[0],
            "chunk": chunk,
            "proof": [chunk_of(data, 5, i) for i in range(PROOF_CHUNK_INCLUSION_PROOF_DEPTH)]}


def chunk_of(data, base, i):
    return data[base + i * 32:base + (i + 1) * 32]


def enc_aggregate_piece(p):
    signed_header = enc_signed_aggregate_header(p["header"]) if p.get("header") else b""
    chunk = enc_proof_chunk(p["chunk"])
    return u32le(8) + u32le(8 + len(signed_header)) + signed_header + chunk


def dec_aggregate_piece(data):
    if len(data) < 8:
        raise WireError("truncated")
    first, second = le_number(data, 0, 4), le_number(data, 4, 4)
    if first != 8:
        raise WireError("offset")
    if second < first or second > len(data):
        raise WireError("offset")
    header_region = data[8:second]
    header = dec_signed_aggregate_header(header_region) if header_region else None
    piece = dec_proof_chunk(data[second:])
    return {"header": header, "chunk": piece}
