#!/usr/bin/env python3
"""QUIC loopback trace replay through chained RV64 wire leaves and Go oracles."""
import argparse
import importlib
import json
import shutil
import struct
import sys

import check as protobuf
import cases as protobuf_cases
import framing

ROOT, CODEC = framing.ROOT, framing.CODEC
BUILD = ROOT / ".lake/build/native/waggle-loopback"


def woof_modules():
    cases = framing.module("loopback_ssz_cases", ROOT / "tests/woof/cases.py")
    sys.modules["cases"] = cases
    check = framing.module("loopback_ssz", ROOT / "tests/woof/check.py")
    sys.modules["check"] = check
    merkle = framing.module("loopback_merkle", ROOT / "tests/woof/merkle.py")
    sys.modules["cases"], sys.modules["check"] = protobuf_cases, protobuf
    return cases, check, merkle


def prepare(args):
    BUILD.mkdir(parents=True, exist_ok=True)
    framing.prepare()
    framing.run(["lake", "build", "waggle-loopback-tests", "woof-wire-probe", "woof-spec-probe"])
    framing.run(["lake", "build", "codec-asm-snappy-probe"], CODEC)
    for source, name in ((ROOT / ".lake/build/bin/woof-wire-probe", "woof-probe"),
                         (ROOT / ".lake/build/bin/woof-spec-probe", "woof-spec-probe"),
                         (CODEC / ".lake/build/bin/codec-asm-snappy-probe", "snappy-probe")):
        shutil.copy2(source, BUILD / name)
    trace = BUILD / "trace.json"
    if args.trace:
        shutil.copy2(args.trace, trace)
    else:
        framing.run([str(ROOT / ".lake/build/bin/waggle-loopback-tests"), str(trace)])
    return json.loads(trace.read_text())


def output(directory, regions, size):
    state = (directory / "case-0/after.bin").read_bytes()
    start = 256 + len(regions[0]) + len(regions[1]) + 8
    return state[start:start+size]


def decode_protobuf(native, args, kind, body, index):
    label = f"loopback-{index}"
    case = protobuf_cases.decode_case(protobuf.oracle, kind, label, body)
    result = protobuf.run_case(native, args, case, index)
    _, regions = protobuf.seed(native, case, index)
    directory = protobuf.BUILD / case.routine / f"{index:04}-{label}"
    words = struct.unpack("<7Q", output(directory, regions, 56))
    fields = tuple(body[words[1+2*i]:words[1+2*i]+words[2+2*i]]
                   if words[0] & (1 << i) else None for i in range(1 if kind == "topic" else 3))
    descriptor, payload = protobuf_cases.record(fields)
    encoded = protobuf_cases.Case(label, "encode-"+kind, payload, body, descriptor,
                                  capacity=len(body), fields=fields)
    return fields, [result, protobuf.run_case(native, args, encoded, index)]


def snappy_piece(native, cases, args, compressed, index):
    plain = framing.snappy("dec", compressed)
    assert plain is not None
    decoded = cases.Case(f"loopback-{index}", "decode", compressed, plain, capacity=len(plain))
    result, actual = native.run_case(args, decoded, index)
    encoded = cases.Case(f"loopback-{index}", "encode", actual, cases.encode(actual),
                         capacity=len(cases.encode(actual)))
    result2, block = native.run_case(args, encoded, index)
    assert framing.snappy("dec", block) == actual
    results = [r | {"routine": "snappy-"+r["kind"]} for r in (result, result2)]
    return actual, results


def piece_fields(plain):
    offset = lambda pos: struct.unpack_from("<I", plain, pos)[0]
    chunk = offset(4)
    fields = {6: plain[chunk:chunk+1], 7: plain[chunk+5:chunk+197], 8: plain[chunk+197:]}
    if chunk == 8:
        return fields, False
    signed = 8+offset(8)
    header = signed+offset(signed)
    attestation = header+offset(header+8)
    fields |= {0: plain[signed+4:header], 1: plain[header:header+8],
               2: plain[header+12:header+44], 3: plain[attestation+4:attestation+132],
               4: plain[attestation+132:attestation+134],
               5: plain[attestation+offset(attestation):chunk]}
    return fields, True


def ssz_piece(native, modules, args, plain, index, root):
    cases, check, merkle = modules
    fields, present = piece_fields(plain)
    wire, descriptor = cases.wire_value("piece", fields, present)
    assert wire == plain
    label = f"loopback-{index}"
    case = cases.Case(label, "decode-piece", plain, descriptor)
    results = [check.run_case(native, args, case, index)]
    _, regions = check.seed(native, case, index)
    directory = check.BUILD / case.routine / f"{index:04}-{label}"
    words = struct.unpack("<19Q", output(directory, regions, 152))
    actual = {i: plain[words[1+2*i]:words[1+2*i]+words[2+2*i]] for i in fields}
    assert actual == fields
    descriptor, payload = cases.record(actual, present=present)
    case = cases.Case(label, "encode-piece", payload, plain, descriptor, capacity=len(plain))
    results.append(check.run_case(native, args, case, index))
    chunk = actual[6] + struct.pack("<I", 197) + actual[7] + actual[8]
    case = merkle.HashCase(label, "verify", chunk, root=root, result=(1, 0))
    results.append(merkle.run_case(native, args, case, index))
    return (actual[6][0], actual[8]), results


def configure(modules):
    sys.path.insert(0, str(CODEC / "tests/native"))
    native = importlib.import_module("snappy_native")
    large = framing.module("loopback_large_native", CODEC / "tests/native/snappy_native.py")
    large.BASES = tuple((i+1)*0x400000 for i in range(6))
    large.SP = large.BASES[3]+0xf80
    native.BUILD, native.PROBE = BUILD / "snappy", BUILD / "snappy-probe"
    protobuf.BUILD, protobuf.PROBE = BUILD / "protobuf", framing.BUILD / "wire-probe"
    protobuf.BUILD.mkdir(exist_ok=True)
    shutil.copy2(framing.BUILD / "protobuf", protobuf.BUILD / "oracle")
    _, check, merkle = modules
    check.BUILD = merkle.BUILD = BUILD / "woof"
    check.BUILD.mkdir(exist_ok=True)
    check.PROBE = merkle.PROBE = BUILD / "woof-probe"
    check.SPEC_PROBE = merkle.SPEC_PROBE = BUILD / "woof-spec-probe"
    shutil.copy2(framing.BUILD / "ssz", check.BUILD / "oracle")
    return native, large


def replay(trace, args, modules, native, large):
    snappy_cases = importlib.import_module("snappy_cases")
    root = bytes.fromhex(trace["root"])
    frames = dict.fromkeys(row["frame"] for scenario in trace["scenarios"] for row in scenario["frames"])
    seen, chunks, results = set(), {}, []
    subscription = framing.strip_length(bytes.fromhex(trace["subscription"]))
    _, rows = decode_protobuf(native, args, "topic", subscription, 0)
    results.extend(rows)
    for index, frame in enumerate(frames, 1):
        body = framing.strip_length(bytes.fromhex(frame))
        fields, rows = decode_protobuf(native, args, "pieces", body, index)
        results.extend(rows)
        compressed = fields[2]
        if compressed is None or compressed in seen:
            continue
        seen.add(compressed)
        plain, rows = snappy_piece(native, snappy_cases, args, compressed, index)
        results.extend(rows)
        (chunk_index, chunk), rows = ssz_piece(large, modules, args, plain, index, root)
        results.extend(rows)
        chunks[chunk_index] = chunk
    assert sorted(chunks) == list(range(64))
    proof = b"".join(chunks[i] for i in range(64))
    assert proof.hex() == trace["proof"]
    expected = framing.oracle("ssz", {"op": "chunks", "wire": proof.hex()})
    assert expected["ok"] and expected["root"] == root.hex()
    merkle = modules[2]
    case = merkle.HashCase("loopback-reconstructed", "root", proof, root, result=(32, 0))
    results.append(merkle.run_case(large, args, case, len(frames)+1))
    return results, len(frames), len(seen)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--qemu", default="qemu-riscv64")
    parser.add_argument("--prefix", default="riscv64-unknown-elf-")
    parser.add_argument("--trace", help="Replay an existing trace instead of rerunning the Lean loopback")
    args = parser.parse_args()
    trace = prepare(args)
    modules = woof_modules()
    native, large = configure(modules)
    results, frames, pieces = replay(trace, args, modules, native, large)
    report = protobuf.report(results) | {"unique_frames": frames, "unique_pieces": pieces,
        "scenarios": [{k: v for k, v in s.items() if k != "frames"} for s in trace["scenarios"]]}
    report["oracle"] = "Go protobuf v1.36.11, Snappy v0.0.4, dynamic-ssz v1.4.0, crypto/sha256"
    (BUILD / "report.json").write_text(json.dumps(report, indent=2)+"\n")
    print(json.dumps({k: v for k, v in report.items() if k != "results"}))


if __name__ == "__main__":
    main()
