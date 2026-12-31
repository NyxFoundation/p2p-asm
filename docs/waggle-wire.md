---
title: Waggle protobuf leaves
last_updated: 2026-12-31
tags:
  - waggle
  - protobuf
  - rv64
---

# Waggle protobuf leaves

The optional `WaggleAsm` library implements `TopicSubscription` and
`ObjectPieces` encoding and decoding in RV64IM. It follows the schema in
[libp2p/specs #732 at 9328b68](https://github.com/jxs/specs/tree/9328b68f8375c54dbe197e1814014a9c916ca5a4).
The module is `Libp2pAsm.Asm.Waggle.Wire`; no new theorem proofs are claimed.

The decoder preserves the S-1 acceptance policy: one required field, at
most one of each optional field, no unknown fields, and length-delimited
wire types only. Fields may arrive in any order. Non-minimal protobuf
varints are accepted, but field tags and lengths must fit uint32.
The Go oracle applies this policy using Google's protobuf wire library;
it does not claim that ordinary protobuf unmarshalling rejects duplicates
or unknown fields.

This is the **legacy RV64 policy**, not the current public Lean subscription or
ObjectPieces specifications. `Libp2pAsm.Waggle.decodeTopicSubscription` and the x86-64
decoder accept valid unknown fields and use the last topic; the RV64 decoder
still rejects them. For example, `0a 00 0a 00` succeeds in Lean/x86-64 but has
RV64 status 8, and `2a 00 0a 00` succeeds in Lean/x86-64 but has RV64 status 6.
These RV64 statuses follow from its source and existing test expectations;
this documentation change does not add a new RV64 execution result. No current
Lean/RV64 equivalence is claimed for subscription or ObjectPieces decoding.
`decodeObjectPieces` now also accepts valid unknown fields and uses the last
top-level occurrence of each known LEN field, unlike RV64. Its contract is
described in [ObjectPieces x86-64 codec contract](object-pieces-x64-contract.md).
The RV64 code is
unchanged; Verity uses only the [x86-64 contract](topic-subscription-x64-contract.md).

## Memory and register contract

A descriptor is 56 bytes, aligned to 8 bytes: seven little-endian uint64
words `[present, offset0, length0, offset1, length1, offset2, length2]`.
Offsets refer to the input buffer. TopicSubscription uses slot 0 for field
1; ObjectPieces uses slots 0–2 for fields 2–4. Bit 0 must be set; a present
empty field differs from an absent field. A decoded descriptor borrows
its input and is valid only while that input remains alive and unchanged.

| Routine | Input registers | Success registers |
| --- | --- | --- |
| decodeTopicSubscription / decodeObjectPieces | a0=input, a1=length, a2=descriptor output, a3=capacity | a0=0, a1=consumed, a2=56 |
| encodeTopicSubscription / encodeObjectPieces | a0=input, a1=length, a2=descriptor, a3=descriptor capacity, a4=output, a5=capacity | a0=0, a1=written, a2=0 |

On failure, a0 is the status and a1/a2 are zero; output is unchanged.
Statuses: 1 truncated/span bounds, 2 uint32 overflow, 4 geometry, 5 capacity,
6 field/type/mask, 7 required field missing, 8 duplicate field.
Decode owns 176 stack bytes and encode 112, with sp aligned to 16 bytes.
The leaves check range arithmetic, descriptor alignment, stack alignment
and separation of output/stack from readable spans. The caller provides
mapped memory with appropriate permissions, separated from code.
Callee-saved registers and ra/sp/gp/tp are preserved; other temporaries
are cleared. Decode writes 56 bytes; encode writes exactly its result size.

## Reproduce the differential checks

Install Lean/Lake (`lean-toolchain`), Go 1.26 or newer,
`riscv64-unknown-elf-{as,ld,objcopy}` and `qemu-riscv64` on PATH, then run:

```sh
python3 tests/waggle/check.py
lake build Waggle WaggleAsm waggle-tests
lake exe waggle-tests
```

The harness builds the probe and pinned `google.golang.org/protobuf`
v1.36.11 oracle. It compares complete guarded memory/register snapshots
with the Lean RV64 model and both GNU/Lean encodings executed by QEMU,
checks instruction-byte equality, and decodes actual ASM output with Go.
It also consumes the tracked S-1 protobuf fixtures. Results and instruction
coverage are written to `.lake/build/native/waggle/report.json`.
The native driver is reused from the pinned codec-asm test package.
`--filter valid-0` selects the empty required-field smoke tests.

Both the assembler and Lean reference reuse codec-asm protobuf varints.
The codec-asm pin includes the separate Snappy unit's source;
that dependency PR must land before this branch is merged.
