---
title: WOOF x86-64 topic encoding contract
last_updated: 2026-12-30
tags:
  - woof
  - protobuf
  - x86-64
  - formal-verification
---

# WOOF x86-64 topic encoding contract

The encoder consumes opaque topic bytes and emits the complete protobuf body of
`TopicSubscription`, excluding the outer stream-length prefix. Its schema is
`required bytes topicID = 1` in [fixed Waggle 9328b68f](https://github.com/libp2p/specs/blob/9328b68f8375c54dbe197e1814014a9c916ca5a4/pubsub/waggle.md).
The [protobuf encoding](https://protobuf.dev/programming-guides/encoding/) supplies
the LEN wire type, tag arithmetic and base-128 length encoding. Required presence
includes an empty value: an empty topic encodes as `0a 00`, not an empty body.
Topic names and UTF-8 are outside this generic codec; Verity validates its own
beacon topics separately.

Output is deterministic: byte `0a`, the shortest unsigned varint of the input
length, and the unchanged input bytes. Choosing shortest encodings is an encoder
policy, not a requirement that decoders reject nonminimal representations.
The complete body must be smaller than 2 GiB, following
[Proto Limits](https://protobuf.dev/programming-guides/proto-limits/).
Thus the largest accepted topic has 2,147,483,641 bytes and a six-byte prefix.
No separate topic-size limit is introduced. Verity's existing 28,211-byte
framing-inclusive subscription policy remains a separate transport limit.

## ABI and failure behavior

The Linux GNU x86-64 SysV symbol is `nyx_woof_v1_encode_topic_subscription`.
It takes one pointer in RDI to the family's aligned 32-word context.

| Context word | Entry meaning |
| --- | --- |
| 0 | Version 1 |
| 10, 11 | Topic address and byte length |
| 12, 13 | Output address and byte capacity |
| All others | Zero; no scratch is used |

Return RAX and context word 10 hold the status. On success word 11 is the written
body length and word 12 is the original topic length. On failure both result
words are zero. Every other context word is preserved. Input bytes and output
capacity beyond the written body are preserved, and rejection preserves the
entire output. No data pointer is retained and no dynamic allocation occurs.

Checks precede every input or output access, in this order:

1. Status 2: version or reserved words are invalid.
2. Status 1: the complete encoding would reach 2 GiB.
3. Status 5: output capacity is smaller than the complete encoding.
4. Status 4: accessed input or output end reaches 2^64, or nonempty input and
   accessed output overlap. Byte buffers need no additional alignment.
5. Status 0: write the complete encoding and return its size.

The context is always writable, eight-byte aligned, and disjoint from data,
code and the live return cell. After guards succeed, input is readable and
output is writable for their accessed lengths. These ownership requirements
are caller obligations; integer pointer checks do not establish memory mapping.
The procedure preserves the SysV callee-saved registers, stack and direction
flag. Scratch, group parsing, Snappy, SSZ and outer framing are outside this
entry point. The existing decoder accepts the emitted bytes under its already
agreed unknown-field, duplicate, integer-width and group policies.

## Evidence and trusted boundary

`TopicEncoding.encodeTopicSubscription_spec` proves termination, exact bytes and
return values, context updates, input preservation, rejection preservation and
the SysV frame for every modeled call satisfying the ownership contract.
Rejected calls require no readable input or writable output allocation.
`TopicEncoding.end_to_end` connects those bytes to the executable `encode`, the
public Waggle encoding specification, and its subscription-decoder roundtrip.
The audit includes private declarations, definitions and instances and permits
only `propext`, `Quot.sound` and `Classical.choice`; it rejects added axioms and
proof holes, including deliberately unused negative controls.

Run `lake build WoofX64 emit-woof woof-topic-encode-oracle`, then
`python3 tests/x86-64/check_encode_topic.py` and
`python3 tests/x86-64/check_axiom_audit.py`. The encoding test checks deterministic
regeneration, GCC and Clang assembly, callee-saved registers, guarded read-only
input and exact output extents, rejection before inaccessible data pointers,
and comparisons with Lean, an independent byte oracle and official Go protobuf.
It includes actual copies across the 2^21 varint boundary. The maximum accepted
2-GiB body boundary is proved and exercised through pre-write guards, without
allocating and copying a 2-GiB native test buffer. Silver boundary behavior has
not been measured.

The trusted boundary remains Lean's kernel, the pinned Kraken instruction and
memory model, `WellFormedLayout`, the ATT printer, assembler/linker, OS and CPU,
and the caller's live memory and ABI obligations. Native tests validate the
emitted artifact but do not prove the assembler, linker or hardware semantics.
Framing, topic-name validation, allocation and the Rust FFI adapter are outside
the machine theorem.

## Relationship to the other protobuf entries

ObjectPieces has required LEN field 2 and optional LEN fields 3 and 4 under the
same pinned schema. Its separate PR must distinguish absent from present-empty
optional fields, emit present fields in ascending order, and use the subscription
decoder's structural skipping and last-value rules. Those bytes remain opaque:
only the selected final `pieces` value reaches Rust's Snappy validation and
decompression. Malformed protobuf anywhere still rejects the complete body.
EIP-8529 framing and Snappy limits remain consumer obligations, not properties
of a generic protobuf encoding or projection theorem.
