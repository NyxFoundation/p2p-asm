#!/usr/bin/env python3
"""Differential harness: the Lean waggle/WOOF wire codecs against an
independent oracle (Tests/Wire/oracle.py).

Every case is decided by the oracle: a valid input expects the oracle bytes
on encode and the oracle re-encoding on decode; a mutated input expects
whatever the oracle's decoder produces (re-encoded), including mutations
that stay valid or stay malformed. The Lean driver (libp2p-asm-wire) must
agree with the oracle on every case:

    python3 Tests/Wire/check.py
"""

import argparse
import os
import random
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(Path(__file__).resolve().parent))
import oracle  # noqa: E402
import snappy as real_snappy  # noqa: E402

BINARY = ROOT / ".lake" / "build" / "bin" / "libp2p-asm-wire"


def wire(requests):
    text = "".join(line + "\n" for line in requests)
    result = subprocess.run([str(BINARY)], input=text, capture_output=True,
                            text=True, timeout=300).stdout
    return result.splitlines()


def enc_response(encode, value):
    try:
        return "ok " + encode(value).hex()
    except oracle.WireError as error:
        return "err " + error.name


def dec_response(decode, encode, data):
    try:
        return "ok " + encode(decode(data)).hex()
    except oracle.WireError as error:
        return "err " + error.name


def snap_response(data):
    # Lean decoder rules mirrored: failures carry the driver-prefixed names.
    try:
        return "ok " + oracle.snappy_decode(data).hex()
    except oracle.WireError as error:
        return "err snappy_" + error.name


def fpiece_response(data, strict):
    try:
        piece = oracle.dec_aggregate_piece_framed(data, strict)
    except oracle.WireError as error:
        return "err " + error.name
    return "ok " + oracle.enc_aggregate_piece(piece).hex()


def bit_indices(rng, width, count=None):
    return sorted(rng.sample(range(width), count or rng.randint(0, width)))


def root():
    return os.urandom(32)


def signature():
    return os.urandom(2404)


def attestation_data(rng):
    return {"slot": rng.randrange(2 ** 32), "index": rng.choice([0, 1]),
            "bb": root(), "se": rng.randrange(1000), "sr": root(),
            "te": rng.randrange(1000), "tr": root()}


def aggregate(rng, abits):
    return {"aggregation_bits": list(abits),
            "data": attestation_data(rng),
            "committee_bits": [
                i in bit_indices(rng, 16, rng.randint(1, 3)) for i in range(16)]}


def signed_header(rng, abits):
    return {"message": {"aggregator_index": rng.choice([0, 5, 2 ** 63, 2 ** 64 - 1]),
                        "aggregate": aggregate(rng, abits),
                        "root": root()},
            "signature": signature()}


def shdr_args(value):
    message = value["message"]
    a = message["aggregate"]
    d = a["data"]
    return ("aggindex=%d dslot=%d dindex=%d bb=%s dse=%d sr=%s dte=%d tr=%s "
            "abits=%s abitsw=%d cbits=%s proot=%s sig=%s" % (
                message["aggregator_index"], d["slot"], d["index"],
                d["bb"].hex(), d["se"], d["sr"].hex(), d["te"], d["tr"].hex(),
                ",".join(str(i) for i, bit in enumerate(a["aggregation_bits"]) if bit),
                len(a["aggregation_bits"]),
                ",".join(str(i) for i, bit in enumerate(a["committee_bits"]) if bit),
                message["root"].hex(), value["signature"].hex()))


def chunk_value(rng):
    value = {"index": rng.randrange(0, 256),
             "chunk": os.urandom(rng.choice([0, 1, 100, 16384])),
             "proof": [root() for _ in range(6)]}
    args = "idx=%d chunk=%s proof=%s" % (value["index"], value["chunk"].hex(),
                                         b"".join(value["proof"]).hex())
    return args, value


def mutations(data, rng):
    out = []
    cut = rng.randint(1, max(1, len(data) - 1))
    out.append(data[:cut])
    zeroed = bytearray(data)
    zeroed[-1] = 0
    out.append(bytes(zeroed))
    for _ in range(2):
        flipped = bytearray(data)
        flipped[rng.randrange(len(flipped))] ^= 1 << rng.randrange(8)
        out.append(bytes(flipped))
    out.append(data + os.urandom(1))
    return out


def build_cases(seed):
    rng = random.Random(seed)
    cases = []  # (request, expected)

    def add(request, expected):
        cases.append((request, expected))

    # ------------------------------------------------------------ waggle
    topic = b"/eth2/abcdefab/beacon_aggregate_and_proof/ssz_snappy"
    for size in list(range(0, 90, 7)) + [128, 256, 383]:
        value = os.urandom(size)
        encoded = oracle.enc_topic_subscription(value)
        add("sub.enc topic=" + value.hex(),
            enc_response(oracle.enc_topic_subscription, value))
        add("sub.dec hex=" + encoded.hex(), "ok " + encoded.hex())

    encoded = oracle.enc_topic_subscription(topic)
    for data in {
        "empty": b"",
        "truncated": encoded[:-1],
        "unknown-wiretype": bytes([0x08]) + encoded,
        "wrong-wiretype": bytes([0x0d]) + encoded,
        "unknown-field": encoded + bytes([0x2a, 0x01, 0xff]),
        "field-zero": bytes([0x02, 0x02, 0xaa, 0xbb]) + encoded,
        "duplicate": encoded + encoded,
        "length-overflow": bytes([0x0a, 0x10]) + topic[:4],
        "varint-overflow": bytes([0x0a]) + bytes([0xff] * 9 + [0x0e]),
    }.values():
        add("sub.dec hex=" + data.hex(), dec_response(
            oracle.dec_topic_subscription, oracle.enc_topic_subscription, data))

    # non-minimal length varints are accepted by protobuf uint64 on decode
    nonminimal = bytes([0x12, 0x30, *([1] * 48), 0x1a, 0x80, 0x00, 0x22, 0x03,
                        0xaa, 0xbb, 0xcc])
    add("pieces.dec hex=" + nonminimal.hex(),
        "ok " + oracle.enc_object_pieces(
            bytes([1] * 48), b"", bytes([0xaa, 0xbb, 0xcc])).hex())
    # field order on the stream is free; re-encoding is canonical
    reordered = bytes([0x22, 0x01, 0x55, 0x12, 0x30, *([2] * 48),
                       0x1a, 0x02, 0x77, 0x88])
    add("pieces.dec hex=" + reordered.hex(),
        "ok " + oracle.enc_object_pieces(
            bytes([2] * 48), bytes([0x77, 0x88]), bytes([0x55])).hex())

    for _ in range(24):
        object_id = os.urandom(rng.choice([0, 1, 48, 256]))
        pieces_metadata = None if rng.random() < 0.4 else os.urandom(rng.choice([0, 16]))
        pieces = None if rng.random() < 0.4 else os.urandom(rng.choice([0, 200, 22000]))
        request = "pieces.enc object=%s" % object_id.hex()
        if pieces_metadata is not None:
            request += " meta=" + pieces_metadata.hex()
        if pieces is not None:
            request += " pieces=" + pieces.hex()
        value = (object_id, pieces_metadata, pieces)
        encoded = oracle.enc_object_pieces(object_id, pieces_metadata, pieces)
        add(request, enc_response(
            lambda pieces_value: oracle.enc_object_pieces(*pieces_value), value))
        add("pieces.dec hex=" + encoded.hex(), "ok " + encoded.hex())

    base = oracle.enc_object_pieces(b"\x07" * 48, b"\x01" * 16, b"\x05" * 4)
    for data in {
        "missing-object": bytes([0x1a, 0x00, 0x22, 0x01, 0x01]),
        "duplicate-object": base + base,
        "empty": b"",
        "truncated-tag-only": bytes([0x12]),
        "length-past-end": bytes([0x12, 0x40, *([1] * 16)]),
        "piece-without-object": bytes([0x22, 0x01, 0x09]),
    }.values():
        add("pieces.dec hex=" + data.hex(), dec_response(
            oracle.dec_object_pieces, oracle.enc_object_pieces, data))

    # -------------------------------------------------------------- woof
    for _ in range(24):
        value = {"slot": rng.choice([0, 7, 2 ** 63, 2 ** 64 - 1]),
                 "aggregator_index": rng.choice([0, 1, 2 ** 64 - 1]),
                 "root": root()}
        encoded = oracle.enc_aggregate_id(value)
        add("aggid.enc slot=%d index=%d root=%s" % (
            value["slot"], value["aggregator_index"], value["root"].hex()),
            enc_response(oracle.enc_aggregate_id, value))
        add("aggid.dec hex=" + encoded.hex(), "ok " + encoded.hex())
    for data in (os.urandom(47), os.urandom(49), b"", root(), signature()):
        add("aggid.dec hex=" + data.hex(), dec_response(
            oracle.dec_aggregate_id, oracle.enc_aggregate_id, data))
    add("aggid.enc slot=%d index=0 root=%s" % (2 ** 64, root().hex()),
        enc_response(oracle.enc_aggregate_id,
                     {"slot": 2 ** 64, "aggregator_index": 0, "root": root()}))

    for _ in range(20):
        value = {"have": [i in bit_indices(rng, 64) for i in range(64)],
                 "request": [i in bit_indices(rng, 64, rng.randint(0, 2))
                             for i in range(64)]}
        encoded = oracle.enc_proof_chunk_metadata(value)
        add("meta.enc have=%s request=%s" % (
            ",".join(str(i) for i, bit in enumerate(value["have"]) if bit),
            ",".join(str(i) for i, bit in enumerate(value["request"]) if bit)),
            enc_response(oracle.enc_proof_chunk_metadata, value))
        add("meta.dec hex=" + encoded.hex(), "ok " + encoded.hex())
    for data in (os.urandom(15), os.urandom(17), b""):
        add("meta.dec hex=" + data.hex(), dec_response(
            oracle.dec_proof_chunk_metadata, oracle.enc_proof_chunk_metadata, data))

    # signed aggregate headers (includes the EIP-8529 prose sizes)
    for width in (0, 11, 256, 2048, 32768):
        value = signed_header(rng, [i % 2 == 0 for i in range(width)] if width else [])
        encoded = oracle.enc_signed_aggregate_header(value)
        add("shdr.enc " + shdr_args(value),
            enc_response(oracle.enc_signed_aggregate_header, value))
        add("shdr.dec hex=" + encoded.hex(), "ok " + encoded.hex())
        add("ahdr.enc " + shdr_args(value),
            enc_response(oracle.enc_aggregate_header, value["message"]))
        header = oracle.enc_aggregate_header(value["message"])
        add("ahdr.dec hex=" + header.hex(), "ok " + header.hex())
        for data in mutations(encoded, rng):
            add("shdr.dec hex=" + data.hex(), dec_response(
                oracle.dec_signed_aggregate_header,
                oracle.enc_signed_aggregate_header, data))
        for data in mutations(header, rng):
            add("ahdr.dec hex=" + data.hex(), dec_response(
                oracle.dec_aggregate_header, oracle.enc_aggregate_header, data))
    # the type bound: 32769 aggregation bits still fit (6683), 32777 does not
    bound_probe = {"message": {"aggregator_index": 5,
                               "aggregate": {"aggregation_bits": [True] * 32777,
                                             "data": {"slot": 0, "index": 0,
                                                      "bb": bytes(32), "se": 0,
                                                      "sr": bytes(32), "te": 0,
                                                      "tr": bytes(32)},
                                             "committee_bits": [False] * 16},
                               "root": bytes(32)},
                   "signature": signature()}
    add("shdr.enc " + shdr_args(bound_probe), "err length")
    exactly_bound = dict(bound_probe)
    exactly_bound["message"] = dict(bound_probe["message"])
    exactly_bound["message"]["aggregate"] = dict(
        bound_probe["message"]["aggregate"],
        aggregation_bits=[True] * 32768)
    add("shdr.enc " + shdr_args(exactly_bound), "ok " + (
        oracle.enc_signed_aggregate_header(exactly_bound).hex()))
    # signature size violations
    sig = signature()
    small = signed_header(rng, [True] * 2048)
    for bad in (sig[:-1], sig + b"\x00"):
        probe = dict(small)
        probe["signature"] = bad
        add("shdr.enc " + shdr_args(probe), "err length")

    # proof chunks
    for _ in range(20):
        args, value = chunk_value(rng)
        encoded = oracle.enc_proof_chunk(value)
        add("chunk.enc " + args, enc_response(oracle.enc_proof_chunk, value))
        add("chunk.dec hex=" + encoded.hex(), "ok " + encoded.hex())
        for data in mutations(encoded, rng):
            add("chunk.dec hex=" + data.hex(), dec_response(
                oracle.dec_proof_chunk, oracle.enc_proof_chunk, data))
    oversized = (b"\x02" + (197).to_bytes(4, "little")
                 + b"".join(root() for _ in range(6)) + os.urandom(16385))
    add("chunk.dec hex=" + oversized.hex(), dec_response(
        oracle.dec_proof_chunk, oracle.enc_proof_chunk, oversized))
    bad_offset = (b"\x02" + (196).to_bytes(4, "little")
                  + b"".join(root() for _ in range(6)))
    add("chunk.dec hex=" + bad_offset.hex(), dec_response(
        oracle.dec_proof_chunk, oracle.enc_proof_chunk, bad_offset))
    add("chunk.dec hex=" + (bytes(197)).hex(), dec_response(
        oracle.dec_proof_chunk, oracle.enc_proof_chunk, bytes(197)))
    add("chunk.enc idx=256 chunk=00 proof=%s" % (
        b"".join(root() for _ in range(6)).hex()), "err range")
    add("chunk.enc idx=0 chunk=%s proof=%s" % (
        os.urandom(16385).hex(), b"".join(root() for _ in range(6)).hex()),
        "err length")
    add("chunk.enc idx=0 chunk=00 proof=%s" % (
        b"".join(root() for _ in range(5)).hex()), "err length")

    # pieces
    piece_values = []
    for _ in range(16):
        args, chunkv = chunk_value(rng)
        if rng.random() < 0.45:
            value = {"chunk": chunkv}
            request = "piece.enc noheader=1 " + args
        else:
            value = {"header": signed_header(rng, [i % 2 for i in range(64)]),
                     "chunk": chunkv}
            request = "piece.enc " + shdr_args(value["header"]) + " " + args
        encoded = oracle.enc_aggregate_piece(value)
        add(request, enc_response(oracle.enc_aggregate_piece, value))
        add("piece.dec hex=" + encoded.hex(), "ok " + encoded.hex())
        for data in mutations(encoded, rng):
            add("piece.dec hex=" + data.hex(), dec_response(
                oracle.dec_aggregate_piece, oracle.enc_aggregate_piece, data))
        piece_values.append(value)

    # snappy block codec: lean encode vs the real google codec, both decode
    # directions, plus framed AggregatePiece round-trips and bounds
    for name, payload in {
        "empty": b"",
        "short": b"\x01\x02\x03",
        "literal-61": bytes(range(61)),
        "literal-max60": bytes(60),
        "rle": bytes(x for _ in range(5) for x in ([0, 1, 2, 3] + [3] * 16)),
        "zeros": bytes(3000),
        "piece-size": b"\x77" * 23276,
        "piece-over": b"\x77" * 23277,
        "pseudo": bytes(x for i in range(800)
                        for x in [((i * 7 + 3) % 256) & 0xff, (i // 2) & 0xff,
                                  (i * 13 % 16) & 0xff]),
    }.items():
        compressed = real_snappy.compress(payload)
        add("snap.dec hex=" + compressed.hex(), "ok " + payload.hex())
        add("snap.dec hex=" + payload.hex(), snap_response(payload))
        for data in mutations(compressed, rng)[:2]:
            add("snap.dec hex=" + data.hex(), snap_response(data))

    for value in piece_values + [piece_values[0], piece_values[-1]]:
        framed = oracle.enc_aggregate_piece_framed(value)
        add("fpiece.dec hex=" + framed.hex(), dec_response(
            oracle.dec_aggregate_piece_framed, oracle.enc_aggregate_piece, framed))
        for strict in (True, False):
            add("fpiece.dec hex=" + framed.hex() + (" strict=1" if strict else ""),
                fpiece_response(framed, strict))
        for data in mutations(framed, rng)[:3]:
            add("fpiece.dec hex=" + data.hex(), fpiece_response(data, False))
    # oversize frame: a piece whose declared length exceeds maxPieceLength
    header_value = signed_header(rng, [True] * 2048)
    piece = {"header": header_value, "chunk": {"index": 3, "chunk": os.urandom(16384),
                                               "proof": [root() for _ in range(6)]}}
    oversized_piece = dict(piece)
    plain = oracle.enc_aggregate_piece(oversized_piece)
    add("piece.dec hex=" + plain.hex(), "ok " + plain.hex())
    # the framed over-bound header: encoding must reject it as over 6683
    over_header = signed_header(rng, [True] * 32777)
    over_piece = {"header": over_header, "chunk": piece["chunk"]}
    add("fpiece.enc " + shdr_args(over_header) + " idx=" + str(over_piece["chunk"]["index"]) + " chunk=" + over_piece["chunk"]["chunk"].hex() + " proof=" + b"".join(over_piece["chunk"]["proof"]).hex(),
        enc_response(oracle.enc_aggregate_piece_framed, over_piece))
    add("fpiece.dec hex=" + oracle.enc_aggregate_piece_framed(piece).hex(),
        fpiece_response(oracle.enc_aggregate_piece_framed(piece), False))
    synthetic = bytes([0xC0, 0xB6, 0x01])  # varint 23360 > 23276
    synthetic += real_snappy.compress(b"\x41" * 23360)
    add("fpiece.dec hex=" + synthetic.hex(), "err oversize")
    return cases


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--seed", type=int, default=20261213)
    args = parser.parse_args()

    if not BINARY.exists():
        subprocess.run(["lake", "build", "libp2p-asm-wire"], cwd=ROOT, check=True,
                       stdout=subprocess.DEVNULL)

    cases = build_cases(args.seed)
    responses = wire([request for request, _ in cases])
    if len(responses) != len(cases):
        print(f"FAIL: expected {len(cases)} responses, got {len(responses)}")
        sys.exit(1)
    failures = []
    for (request, expected), response in zip(cases, responses):
        if response != expected:
            failures.append((request, expected, response))
    ok = len(cases) - len(failures)
    print(f"PASS waggle/woof wire differential: {ok}/{len(cases)} oracle cases agree")
    import random
    extra = cross_snappy(random.Random(args.seed + 1))
    print(f"PASS snappy cross-checks: {extra} encoder round-trips agree")
    for request, expected, response in failures[:12]:
        shown = request[:240]
        print(f"FAIL {shown}\n  oracle: {expected[:120]}\n  lean:   {response[:120]}")
    if failures:
        print(f"FAIL: {len(failures)} mismatches")
        sys.exit(1)



def cross_snappy(rng):
    # Encoder cross-checks (post-hoc): both encoders' outputs must decode
    # under the other implementation to the original payload.
    checks = 0
    payloads = [
        b"", b"\x01\x02\x03", bytes(range(70)), bytes(3000),
        bytes(x for _ in range(5) for x in ([0, 1, 2, 3] + [3] * 16)),
        bytes(x for i in range(800) for x in [((i * 7 + 3) % 256) & 0xff,
                                              (i // 2) & 0xff, (i * 13 % 16) & 0xff]),
        os.urandom(4000),
    ]
    requests = ["snap.enc hex=" + payload.hex() for payload in payloads]
    responses = wire(requests)
    decoded_requests = []
    for payload, response in zip(payloads, responses):
        assert response.startswith("ok "), response[:60]
        lean_encoded = bytes.fromhex(response[3:])
        py_decoded = real_snappy.uncompress(lean_encoded)
        assert py_decoded == payload, "python cannot decode the lean encoding"
        decoded_requests.append("snap.dec hex=" + lean_encoded.hex())
        checks += 1
    second = wire(decoded_requests)
    for payload, response in zip(payloads, second):
        assert response == "ok " + payload.hex(), "lean cannot decode own encoding"
        checks += 1
    return checks
if __name__ == "__main__":
    main()
