#!/usr/bin/env python3
"""Bounded Lean framing against Go Snappy/SSZ/protobuf and native protobuf leaves."""
import argparse
import importlib
import importlib.util
import json
from pathlib import Path
import shutil
import subprocess
import sys

import check as protobuf
from cases import Case, decode_case, record, varint

ROOT = Path(__file__).resolve().parents[2]
BUILD = ROOT / ".lake/build/native/waggle-framing"
CODEC = ROOT / ".lake/packages/codec-asm"


def run(args, cwd=ROOT, **kwargs):
    return subprocess.run(args, cwd=cwd, check=True, timeout=900, **kwargs)


def module(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    result = importlib.util.module_from_spec(spec)
    sys.modules[name] = result
    spec.loader.exec_module(result)
    return result


def oracle(name, request):
    result = run([str(BUILD / name)], input=json.dumps(request)+"\n",
                 text=True, capture_output=True)
    return json.loads(result.stdout)


def snappy(op, data):
    result = run([str(BUILD / "snappy")], input=f"{op} {data.hex()}\n",
                 text=True, capture_output=True)
    value = result.stdout.rstrip("\n").partition(" ")[2]
    return None if value.startswith("err ") else bytes.fromhex(value)


def probe(mode, data, capacity=1048576):
    (BUILD / "input.bin").write_bytes(data)
    run([str(BUILD / "probe"), mode, str(capacity), str(BUILD / "input.bin"),
         str(BUILD / "output.json")])
    return json.loads((BUILD / "output.json").read_text())


def prepare():
    BUILD.mkdir(parents=True, exist_ok=True)
    run(["lake", "build", "waggle-frame-probe", "waggle-wire-probe"])
    for source, target in (("waggle-frame-probe", "probe"), ("waggle-wire-probe", "wire-probe")):
        shutil.copy2(ROOT / ".lake/build/bin" / source, BUILD / target)
    for name, directory in (("snappy", CODEC / "tests/native/go-snappy"),
                            ("ssz", ROOT / "tests/woof/go"),
                            ("protobuf", ROOT / "tests/waggle/go")):
        run(["go", "build", "-o", str(BUILD / name), "."], directory)


def check_snappy():
    cases = module("frame_snappy_cases", CODEC / "tests/native/snappy_cases.py")
    count = 0
    for plain in cases.messages():
        compressed = snappy("enc", plain)
        decoded = probe("snappy-decode", compressed)
        encoded = probe("snappy-encode", plain)
        assert decoded == {"ok": True, "wire": plain.hex()}
        assert encoded["ok"] and snappy("dec", bytes.fromhex(encoded["wire"])) == plain
        count += 2
    for case in cases.explicit_blocks() + cases.malformed_blocks():
        actual = probe("snappy-decode", case.data, case.capacity)
        expected = snappy("dec", case.data)
        if case.status:
            assert not actual["ok"], case.label
            assert expected is None, case.label
        else:
            assert actual == {"ok": True, "wire": expected.hex()}, case.label
        count += 1
    return count


def frame_cases():
    ssz = module("frame_ssz_cases", ROOT / "tests/woof/cases.py")
    object_id = bytes(range(48))
    metadata = bytes(range(16))
    result = [(object_id, None, None), (object_id, metadata, None)]
    for bits, size in ((0, 0), (1, 1), (7, 63), (8, 64), (255, 65),
                       (256, 16384), (2048, 3), (32768, 16384)):
        for header in (False, True):
            fields = ssz.values("piece", bits, size, header)
            plain, _ = ssz.wire_value("piece", fields, header)
            assert oracle("ssz", {"op": "ssz", "kind": "piece", "wire": plain.hex()})["ok"]
            result.append((object_id, metadata if header else None, plain))
    return result


def encode_body(fields):
    encoded = oracle("protobuf", {"op": "enc", "kind": "pieces",
                                  "fields": [None if f is None else f.hex() for f in fields]})
    assert encoded["ok"]
    return bytes.fromhex(encoded["wire"])


def strip_length(frame):
    value, shift, offset = 0, 0, 0
    for byte in frame:
        value |= (byte & 127) << shift
        offset += 1
        if byte < 128:
            break
        shift += 7
    assert value == len(frame) - offset
    return frame[offset:]


def check_frame(index, fields, args, native):
    object_id, metadata, plain = fields
    compressed = None if plain is None else snappy("enc", plain)
    wire_fields = (object_id, metadata, compressed)
    body = encode_body(wire_fields)
    frame = varint(len(body)) + body
    result = probe("frame", frame)
    assert result["ok"] and result["id"] == object_id.hex()
    assert result["metadata"] == (None if metadata is None else metadata.hex())
    assert result["piece"] == (None if plain is None else plain.hex())
    emitted = strip_length(bytes.fromhex(result["wire"]))
    decoded = oracle("protobuf", {"op": "dec", "kind": "pieces", "wire": emitted.hex()})
    assert decoded["ok"] and decoded["fields"][:2] == result_fields(fields)[:2]
    if plain is not None:
        decoded_piece = snappy("dec", bytes.fromhex(decoded["fields"][2]))
        assert decoded_piece == plain
        assert oracle("ssz", {"op": "ssz", "kind": "piece", "wire": decoded_piece.hex()})["ok"]
    descriptor, payload = record(wire_fields)
    cases = [decode_case(protobuf.oracle, "pieces", f"frame-{index}", body),
             Case(f"frame-{index}", "encode-pieces", payload, body, descriptor,
                  capacity=len(body), fields=wire_fields)]
    return [protobuf.run_case(native, args, case, index*2+i) for i, case in enumerate(cases)]


def result_fields(fields):
    return [None if field is None else field.hex() for field in fields]


def check_invalid():
    bodies = [encode_body((bytes(47), None, None)), encode_body((bytes(48), bytes(15), None)),
              encode_body((bytes(48), None, varint(23277))),
              encode_body((bytes(48), None, b"\0" * 33))]
    frames = [varint(len(body)) + body for body in bodies]
    frames += [b"", b"\x80", b"\x80\0", bytes(28212), b"\1", b"\0x"]
    for frame in frames:
        assert not probe("frame", frame)["ok"]
    return len(frames)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--qemu", default="qemu-riscv64")
    parser.add_argument("--prefix", default="riscv64-unknown-elf-")
    args = parser.parse_args()
    prepare()
    protobuf.BUILD, protobuf.PROBE = BUILD, BUILD / "wire-probe"
    shutil.copy2(BUILD / "protobuf", BUILD / "oracle")
    sys.path.insert(0, str(CODEC / "tests/native"))
    native = importlib.import_module("snappy_native")
    snappy_count = check_snappy()
    frames = frame_cases()
    results = [r for i, fields in enumerate(frames) for r in check_frame(i, fields, args, native)]
    report = protobuf.report(results) | {"snappy_spec_cases": snappy_count,
                                        "valid_frames": len(frames), "invalid_frames": check_invalid()}
    (BUILD / "report.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({k: v for k, v in report.items() if k != "results"}))


if __name__ == "__main__":
    main()
