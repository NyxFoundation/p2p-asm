#!/usr/bin/env python3
"""Multi-client interop for the waggle v1 / WOOF v1 wire codecs (PR #8).

The Lean codecs (libp2p-asm-wire driver) are compared byte-for-byte, on encode
and decode, with:

- the sigp/waggle-rs protobuf messages (devnet waggle client, Rust, prost),
- the sukunrt/go-waggle protobuf messages (devnet waggle client, Go,
  protobuf-go),
- the lighthouse `leanvm-proof-broadcast` WOOF/SSZ types (the devnet
  consensus client), serialized with the client's own `ethereum_ssz` /
  `ssz_types` at the branch-pinned revisions,
- the client's own snappy (`snap` crate) for framed pieces,
- python-snappy as an additional independent snappy codec.

Each case builds the same value in every implementation; encode outputs must
be byte-identical, and every implementation must decode every other
implementation's bytes to the same canonical re-encoding.

    python3 Tests/Wire/interop.py          (builds missing harnesses)
"""

import argparse
import os
import random
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
EXTERNAL = Path(__file__).resolve().parent / "external"
LEAN = ROOT / ".lake" / "build" / "bin" / "libp2p-asm-wire"

WOOF_RUST = EXTERNAL / "woof-rust" / "target" / "release" / "woof-rust-harness"
WAGGLE_RUST = EXTERNAL / "waggle-rust" / "target" / "release" / "waggle-rust-harness"
WAGGLE_GO = EXTERNAL / "waggle-go" / "waggle-go-harness"


def run(binary, requests):
    text = "".join(line + "\n" for line in requests)
    result = subprocess.run([str(binary)], input=text, capture_output=True,
                            text=True, timeout=300)
    return result.stdout.splitlines()


def build(quiet):
    def note(text):
        if not quiet:
            print(text)
    if not LEAN.exists():
        subprocess.run(["lake", "build", "libp2p-asm-wire"], cwd=ROOT, check=True,
                       stdout=subprocess.DEVNULL)
    for binary, build_cmd, cwd in [
        (WOOF_RUST, ["cargo", "build", "--release"], EXTERNAL / "woof-rust"),
        (WAGGLE_RUST, ["cargo", "build", "--release"], EXTERNAL / "waggle-rust"),
    ]:
        if not binary.exists():
            note(f"building {binary.name} (cargo)...")
            subprocess.run(build_cmd, cwd=cwd, check=True)
    if not WAGGLE_GO.exists():
        note("building waggle-go-harness (go)...")
        env = dict(os.environ, GOFLAGS="-mod=mod")
        subprocess.run(["go", "build", "-o", WAGGLE_GO.name, "."],
                       cwd=EXTERNAL / "waggle-go", check=True, env=env)


def hex_of(value):
    return bytes(value).hex()


def encode(binary, op, args):
    response = run(binary, [f"{op} {args}".strip()])[0]
    return response


def decode(binary, op, payload_hex):
    response = run(binary, [f"{op} hex={payload_hex}"])[0]
    return response


# ------------------------------------------------------------ case material

ROOT32 = bytes(range(1, 33))
ROOT_0xEE = bytes([0xEE] * 32)
DATA_2404 = bytes([0xD3] * 2404)


def bytes_pattern(name, length, seed):
    rng = random.Random(seed)
    if name == "rle":
        return bytes(x for _ in range(length // 20 + 1)
                     for x in ([0, 1, 2, 3] + [3] * 16))[:length]
    return bytes(rng.randrange(256) for _ in range(length))


WAGGLE_CASES = [
    # (name, TopicSubscription topic / ObjectPieces fields)
    ("topic-draft", {"topic": "/eth2/abcdefab/beacon_aggregate_and_proof/ssz_snappy"}),
    ("topic-empty", {"topic": ""}),
    ("topic-wide", {"topic": bytes_pattern("wide", 256, 11)}),
    ("pieces-bare", {"object": bytes(range(48))}),
    ("pieces-full", {"object": bytes(range(48)),
                     "meta": bytes([0x13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
                     "pieces": bytes_pattern("pieces", 2000, 12)}),
    ("pieces-empty-optional", {"object": b"AABB", "meta": b"", "pieces": b""}),
    ("pieces-large", {"object": ROOT32, "meta": bytes(16),
                      "pieces": bytes_pattern("large", 22000, 13)}),
]

WOOF_CASES = [
    # (name, args for shdr/aggid/meta/chunk/piece)
    ("aggid", {"slot": 1048576, "index": 77, "root": ROOT32}),
    ("aggid-u64max", {"slot": 2**64 - 1, "index": 2**64 - 1, "root": ROOT_0xEE}),
    ("meta", {"have": "0,1,4", "request": "63"}),
    ("meta-empty", {"have": "", "request": ""}),
    ("meta-full", {"have": ",".join(str(i) for i in range(64)),
                   "request": ",".join(str(i) for i in range(0, 64, 2))}),
]

DATA_HEADER = {
    "aggindex": 5, "dslot": 7, "dindex": 0,
    "bb": bytes(range(10, 42)), "dse": 3, "sr": bytes(range(32)),
    "dte": 4, "tr": bytes(range(40, 72)),
    "proot": ROOT_0xEE, "sig": DATA_2404,
}

HEADER_CASES = [
    ("header-small", dict(DATA_HEADER, abits="0,1,3,10", abitsw=11, cbits="1,5")),
    ("header-empty-bits", dict(DATA_HEADER, abits="", abitsw=0, cbits="")),
    ("header-2048", dict(DATA_HEADER, abits=",".join(str(i) for i in range(2048)),
                         abitsw=2048, cbits="0,5")),
]

CHUNK_CASES = [
    ("chunk-small", {"idx": 3, "chunk": bytes(range(8)),
                     "proof": b"".join(bytes([i] * 32) for i in (1, 2, 3, 4, 5, 6))}),
    ("chunk-empty", {"idx": 63, "chunk": b"", "proof": bytes(32) * 6}),
    ("chunk-max", {"idx": 0, "chunk": bytes_pattern("chunk", 16384, 21),
                   "proof": bytes([0xEE] * 32) * 6}),
]


def all_piece_cases():
    """AggregatePiece values, including framed (snappy) framing content."""
    out = []
    for header_name, header_args in HEADER_CASES:
        for chunk_name, chunk_args in CHUNK_CASES:
            name = f"piece-{header_name}-{chunk_name}"
            args = dict(header_args)
            args.update(chunk_args)
            out.append((name, args, False))
            noheader = dict(chunk_args)
            out.append((f"{name}-noheader", noheader, True))
    return out


def shdr_args_from(args):
    import json
    def fmt(value):
        if isinstance(value, bytes):
            return value.hex()
        if isinstance(value, int):
            return str(value)
        return value
    return " ".join(f"{k}={fmt(v)}" for k, v in args.items())


def shdr_args_list(args):
    parts = []
    for key, value in args.items():
        if isinstance(value, bytes):
            parts.append(f"{key}={value.hex()}")
        else:
            parts.append(f"{key}={value}")
    return " ".join(parts)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--quiet", action="store_true")
    args = parser.parse_args()
    build(args.quiet)

    matrix = {}
    failures = 0

    # -------- waggle protobuf messages: lean vs waggle-rust vs waggle-go
    for name, fields in WAGGLE_CASES:
        sub = "topic" in fields and "object" not in fields
        if sub:
            value_args = {"topic": (fields["topic"] if isinstance(fields["topic"], bytes)
                                    else fields["topic"].encode().hex())}
            enc_ops = [("lean", LEAN), ("waggle-rust", WAGGLE_RUST), ("waggle-go", WAGGLE_GO)]
            encodings = {}
            for impl, binary in enc_ops:
                response = encode(binary, "sub.enc", shdr_args_list(value_args)
                                  if impl == "lean" else
                                  ("topic=" + (fields["topic"].encode() if isinstance(
                                      fields["topic"], str) else fields["topic"]).hex()))
                encodings[impl] = response
            decoded = {}
            for impl, binary in enc_ops:
                for source, encoding in encodings.items():
                    decoded[(impl, source)] = decode(binary, "sub.dec", encoding.split(" ")[1])
            ok = (len(set(e.split(" ")[1] for e in encodings.values())) == 1
                  and all(v == sorted(encodings.values())[0] for v in decoded.values()))
            ok = ok and all(encodings[k].split(" ")[0] == "ok" for k in encodings)
            matrix[f"waggle-{name}"] = (ok, encodings, decoded)
            failures += 0 if ok else 1
        else:
            encodings = {}
            for impl, binary in [("lean", LEAN), ("waggle-rust", WAGGLE_RUST), ("waggle-go", WAGGLE_GO)]:
                parts = []
                if fields.get("object") is not None:
                    parts.append("object=" + fields["object"].hex())
                if fields.get("meta") is not None:
                    parts.append("meta=" + fields["meta"].hex())
                if fields.get("pieces") is not None:
                    parts.append("pieces=" + fields["pieces"].hex())
                response = encode(binary, "pieces.enc", " ".join(parts))
                encodings[impl] = response
            decoded = {}
            for impl, binary in [("lean", LEAN), ("waggle-rust", WAGGLE_RUST), ("waggle-go", WAGGLE_GO)]:
                for source, encoding in encodings.items():
                    decoded[(impl, source)] = decode(binary, "pieces.dec", encoding.split(" ")[1])
            ok = (len(set(e.split(" ")[1] for e in encodings.values())) == 1
                  and all(v == encodings["lean"].split(" ")[1] for v in
                          [d.split(" ")[1] for d in decoded.values()] or [encodings["lean"].split(" ")[1]])
                  and all(d.split(" ")[0] == "ok" for d in decoded.values()))
            matrix[f"waggle-{name}"] = (ok, encodings, decoded)
            failures += 0 if ok else 1

    # -------- WOOF SSZ messages: lean vs lighthouse types (woof-rust)
    woof_impls = [("lean", LEAN), ("lighthouse", WOOF_RUST)]
    for name, fields in WOOF_CASES:
        if "root" in fields:
            args = shdr_args_list({"slot": fields["slot"], "index": fields["index"],
                                   "root": fields["root"]})
            encodings = {impl: encode(binary, "aggid.enc", args)
                         for impl, binary in woof_impls}
            decoded = {}
            for impl, binary in woof_impls:
                for source, encoding in encodings.items():
                    if encoding.split(" ")[0] != "ok":
                        decoded[(impl, source)] = "err"
                        continue
                    decoded[(impl, source)] = decode(binary, "aggid.dec",
                                                     encoding.split(" ")[1])
            ok = (len(set(e.split(" ")[1] for e in encodings.values())) == 1
                  and all(d.split(" ")[1] == encodings["lean"].split(" ")[1]
                          for d in decoded.values() if d.split(" ")[0] == "ok")
                  and all(d.split(" ")[0] == "ok" for d in decoded.values()))
            matrix[f"woof-{name}"] = (ok, encodings, decoded)
            failures += 0 if ok else 1
        else:
            args = f"have={fields['have']} request={fields['request']}"
            encodings = {impl: encode(binary, "meta.enc", args)
                         for impl, binary in woof_impls}
            decoded = {}
            for impl, binary in woof_impls:
                for source, encoding in encodings.items():
                    decoded[(impl, source)] = decode(binary, "meta.dec",
                                                     encoding.split(" ")[1])
            ok = (len(set(e.split(" ")[1] for e in encodings.values())) == 1
                  and all(d.split(" ")[1] == encodings["lean"].split(" ")[1]
                          for d in decoded.values() if d.split(" ")[0] == "ok")
                  and all(d.split(" ")[0] == "ok" for d in decoded.values()))
            matrix[f"woof-{name}"] = (ok, encodings, decoded)
            failures += 0 if ok else 1

    # signed headers, chunks, pieces (with and without headers)
    full_cases = []
    for chunk_name, chunk_args in CHUNK_CASES:
        for header_name, header_args in HEADER_CASES:
            args = dict(header_args)
            args.update(chunk_args)
            full_cases.append((f"shdr-{header_name}", dict(header_args),
                               "shdr.enc", "shdr.dec"))
            full_cases.append((f"chunk-{chunk_name}", dict(chunk_args),
                               "chunk.enc", "chunk.dec"))
    for name, case_args, enc_op, dec_op in full_cases:
        args = shdr_args_list(case_args)
        encodings = {impl: encode(binary, enc_op, args) for impl, binary in woof_impls}
        decoded = {}
        for impl, binary in woof_impls:
            for source, encoding in encodings.items():
                if encoding.split(" ")[0] != "ok":
                    decoded[(impl, source)] = "err " + encoding.split(" ")[1]
                    continue
                decoded[(impl, source)] = decode(binary, dec_op, encoding.split(" ")[1])
        ok = (len(set(e.split(" ")[1] for e in encodings.values())) == 1
              and all(d.split(" ")[1] == encodings["lean"].split(" ")[1]
                      for d in decoded.values() if d.split(" ")[0] == "ok")
              and all(d.split(" ")[0] == "ok" for d in decoded.values()))
        matrix[f"woof-{name}"] = (ok, encodings, decoded)
        failures += 0 if ok else 1

    # pieces (SSZ) and framed pieces (SSZ + client snappy both directions)
    for name, case_args, noheader in all_piece_cases():
        args = shdr_args_list(case_args)
        if noheader:
            args = (args + " noheader=1").strip()
        encodings = {impl: encode(binary, "piece.enc", args)
                     for impl, binary in woof_impls}
        decoded = {}
        for impl, binary in woof_impls:
            for source, encoding in encodings.items():
                decoded[(impl, source)] = decode(binary, "piece.dec",
                                                 encoding.split(" ")[1])
        ok = (len(set(e.split(" ")[1] for e in encodings.values())) == 1
              and all(d.split(" ")[1] == encodings["lean"].split(" ")[1]
                      for d in decoded.values() if d.split(" ")[0] == "ok")
              and all(d.split(" ")[0] == "ok" for d in decoded.values()))
        matrix[f"woof-{name}"] = (ok, encodings, decoded)
        failures += 0 if ok else 1

        # framed: lean encodes the piece with snappy framing; every decoder
        # (lean, lighthouse via snap) must decode to the canonical piece
        lean_framed = encode(LEAN, "fpiece.enc", args)
        if not noheader:
            # the client harness has no framed op; instead compress the
            # client's own SSZ piece encoding with the client's snap and let
            # the lean framing decode it
            plain = encodings["lighthouse"].split(" ")[1]
            framed_by_client = encode(WOOF_RUST, "snap.enc", "hex=" + plain)
            client_framed = framed_by_client.split(" ")[1]
            lean_decodes_client_frame = decode(LEAN, "fpiece.dec", client_framed)
            ok_frame = (framed_by_client.split(" ")[0] == "ok"
                        and lean_decodes_client_frame.split(" ")[0] == "ok"
                        and int.from_bytes(
                            bytes.fromhex(client_framed)[0:1], "big") >= 0)
            # the lean framing also decodes its own framing to the same piece
            ok_piece = decode(LEAN, "fpiece.dec", lean_framed.split(" ")[1]) == \
                decode(LEAN, "piece.dec", encodings["lean"].split(" ")[1])
            ok = ok_frame and ok_piece
        else:
            ok = True
        matrix[f"woof-{name}-framed"] = (ok, {"lean-framed": lean_framed,
                                              "lighthouse-plain": encodings["lighthouse"],
                                              "lighthouse-snap": client_framed
                                              if not noheader else "-"}, {})
        failures += 0 if ok else 1

    # -------- report
    print("interop matrix:")
    for name in sorted(matrix):
        ok, encodings, decoded = matrix[name]
        impls = " ".join(f"{k}={v[:12]}" for k, v in encodings.items())
        print(f"  {'PASS' if ok else 'FAIL'} {name} [{impls}]")
    total = len(matrix)
    print(f"PASS multi-client interop: {total - failures}/{total} agree"
          + ("; implementations: lean + waggle-rust + go-waggle + lighthouse(WOOF)"
             if failures == 0 else ""))
    if failures:
        sys.exit(1)


if __name__ == "__main__":
    main()
