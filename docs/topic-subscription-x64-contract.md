---
title: WOOF x86-64 topic subscription contract
last_updated: 2026-12-30
tags:
  - woof
  - protobuf
  - x86-64
  - formal-verification
---

# WOOF x86-64 topic subscription contract

This unit extracts the last top-level `topicID` from a complete protobuf body.
It does not parse the outer stream-length prefix, validate beacon topic names,
or forward/reserialize the message. The input remains unchanged, including
unknown fields. Only goldilocks-asm supplies the reference proof structure.

## Specification and corrections

The authoritative schema is [Waggle at 9328b68f](https://github.com/libp2p/specs/blob/9328b68f8375c54dbe197e1814014a9c916ca5a4/pubsub/waggle.md):
`message TopicSubscription { required bytes topicID = 1; }`.
Waggle leaves topic identifiers opaque and permits local resource controls.
The [proto2 guide](https://protobuf.dev/programming-guides/proto2/#well-formed)
requires last-value semantics for repeated occurrences of a singular field;
its Unknown Fields section supports unrecognized fields during decoding.

| Case | Previous Rust | Previous Lean | Contract |
| --- | --- | --- | --- |
| Unknown field | Skips only LEN; rejects other types | Rejects all | Validate and skip all well-formed unknown fields |
| Duplicate topic | First wins | Rejects | Last top-level field 1 with LEN wire type wins |
| Integer widths | u64 everywhere | uint32 everywhere | Distinguish tag, length, and varint payload domains |

The [wire encoding](https://protobuf.dev/programming-guides/encoding/) defines
VARINT, I64, LEN, SGROUP, EGROUP, and I32. Tags have a nonzero field number
at most `2^29 - 1`, hence a uint32 value. LEN lengths are nonnegative int32
values. Unknown VARINT payloads span uint64. Field-definition reserved
numbers 19000–19999 are not an extra wire rejection rule.
Reject overflow instead of truncating a tag or length. Consume at most ten
bytes per varint, and allow only payload 0 or 1 in its tenth byte.
The [official size guide](https://protobuf.dev/reference/go/size/#background-non-minimal-wire-format)
describes non-optimal varints as alternate encodings of the same message;
accept them within these value and encoded-length bounds.

Reject missing topic, tag field number zero, wire types 6/7, incomplete
varints/payloads, and mismatched or unclosed groups. A valid topic does not
excuse a malformed suffix. Empty bytes are a present topic. Unknown LEN
payloads remain opaque; unknown group contents are parsed structurally,
and their nested field 1 does not supply the top-level topic.

## Explicit local policies

These decisions were confirmed for this unit on 2026-12-30; they are not
additional requirements of the pinned Waggle draft.

- No independent topic-length limit. The entire protobuf body must be smaller
  than 2 GiB, as documented in [Proto Limits](https://protobuf.dev/programming-guides/proto-limits/),
  and each payload must fit the input. No UTF-8 or application-name check here.
- A known field with another valid wire type is handled as unknown. Only a
  top-level LEN field 1 satisfies the required topic.
- At most 100 simultaneously open groups. The 101st start is a resource
  rejection, not malformed protobuf. Matching field numbers occupy fixed
  caller-provided scratch; no dynamic allocation or recursive machine calls.
- Verity bounds subscription frames to 28,211 bytes **including the actual
  encoded length prefix**, checking before body allocation. This handshake
  limit is its local policy. For ObjectPieces, the same framing-inclusive
  limit follows from [EIP-8529 Messages](https://github.com/ethereum/EIPs/blob/2d8a59636040eec42fc417f58a6c55fddbb81d02/EIPS/eip-8529.md#messages).
  An extra topic-specific cap would unnecessarily reject opaque Waggle IDs.

The normal EIP topic is 52 bytes. These decisions retain that subscription
shape. Silver behavior on oversized, nested, duplicated, or otherwise unusual
inputs has not been measured; no such interoperability result is claimed.
Verity must still reject empty and unjoined/invalid names after decoding.

## C ABI

Linux GNU x86-64, SysV, one `nyx_woof_context_v1 *` argument in RDI, 32 u64
words. Entry symbol: `nyx_woof_v1_decode_topic_subscription`.

| Context words | Entry meaning |
| --- | --- |
| 0 | Version 1 |
| 2, 3 | Scratch address, scratch capacity in bytes |
| 10, 11 | Input address, protobuf body length |
| 12, 13 | Output address, output capacity in bytes |
| 1, 4–9, 14–31 | Required zero |

Scratch requires 816 bytes, aligned to 8: 100 group-number words plus two
private words holding the tentative topic offset and length. Its contents
are unspecified after a call that passes the initial ABI checks, including
a later wire rejection. Extra scratch capacity is untouched. Output requires
16 bytes aligned to 8, storing one LE64 `(offset, length)` pair into the input.
No output byte is written until the entire message has been validated.

Return RAX equals context word 10. Success returns the offset and length in
words 11 and 12 as well as the descriptor. Every rejection zeros words 11/12
and preserves all output bytes. All other context words and input bytes are
preserved. No pointer is retained. Caller-saved flags have no promised value.

Validation precedence:

1. Status 2: invalid version or nonzero reserved word.
2. Status 1: body length is at least `2^31`.
3. Status 5: output capacity below 16 or scratch capacity below 816.
4. Status 4: unaligned output/scratch, unrepresentable input/output/scratch
   end, or overlap between their accessed regions (empty input has no region).
5. Status 6: malformed wire data encountered during the forward scan;
   status 8: attempting a group start at depth 100.
6. Status 6 for groups still open at end, otherwise status 7 for absent topic.
7. Status 0 and publish the final descriptor.

Ends must be strictly less than `2^64`; only accessed output/scratch prefixes
participate in geometry. Context must always be writable, aligned, and
separate from data, code, and the live SysV return cell. After ABI validation,
input must be readable and scratch writable. Successful calls require writable
output. These ownership obligations cannot be established by integer pointer
checks. Rejection preservation does not apply to scratch.

The proof target covers the Kraken Program, its executable value model,
refinement to the topic bytes, total termination on the accepted ABI domain,
rejection results, SysV register/stack preservation, and memory frame. It
assumes code layout and caller ownership. Printer, assembler, linker, CPU,
OS mapping, and Rust FFI remain separate native-test trust boundaries.
This contract alone is not a claim that those proofs or tests have passed.
