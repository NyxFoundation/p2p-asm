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

The RV64 subscription decoder still implements the old strict S-1 policy and
does **not** match the current public Lean decoder. It rejects duplicate and
unknown fields that Lean/x86-64 now accept; its code is unchanged in this unit.
See [the RV64 policy and counterexamples](waggle-wire.md). Existing RV64 CI
checks its legacy policy, not equivalence to this new subscription contract.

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

## Proof and reproducible checks

`TopicSubscription.Correctness.decodeTopicSubscription_spec` establishes total
execution of the actual Kraken Program for every accepted or rejected call,
including status, context results, SysV return, and memory frame. Guard failures
require ownership only of the context and return cell. After those guards,
the input and 816-byte scratch are owned; output ownership is required only
when the complete parse succeeds. A caller can place rejected output bytes in
the arbitrary frame, establishing that they remain unchanged.

`Subscription.decode_refines` relates the executable, fuel-bounded projection
to a well-founded parser without fuel rejection. Every successful field
consumes at least its tag. `TopicSubscription.Refinement.end_to_end` connects
that parser, the public Lean wire decoder, exact output descriptor bytes, and
the machine procedure in one statement. The group stack invariant tracks
matching field numbers and tentative topic metadata without recursion in the
machine program. `resultContext_preserved` covers all context words other than
10, 11, and 12.

`Waggle.decode_encode_topicSubscription` proves that every topic whose complete
encoding is smaller than 2 GiB survives encode then decode. Its supporting
varint lemmas and the theorem are included in the axiom audit.

The audit covers all x86-64 and `Libp2pAsm.Waggle` declarations, including private
declarations, definitions, and instances. It rejects direct new axioms and
permits only `propext`, `Classical.choice`, and `Quot.sound` transitively.
Negative controls inject private theorem/axiom and def/instance holes into
both audited namespaces.

```sh
lake build WoofX64 emit-woof woof-x64-vectors woof-topic-oracle
python3 tests/x86-64/check_axiom_audit.py
python3 tests/x86-64/check.py
python3 tests/x86-64/check_topic.py
python3 tests/x86-64/check_go_topic.py
```

The WOOF x86-64 GitHub workflow runs these commands and uploads both native
reports and assembly files. Subscription tests compare the Lean projection,
an independent Python parser, and GCC/Clang binaries over all two-byte inputs,
directed boundary cases, seeded random inputs, and truncations/mutations.
They also check preserved registers/context/input/output, protected pages,
and deliberately corrupted binaries. Regeneration must match twice and match
the committed `.s`; `SHA256SUMS` covers both units. These finite native checks
complement the universal procedure theorem.

The Go comparison uses ordinary `google.golang.org/protobuf` v1.36.12
unmarshalling of the pinned proto2 schema, not the legacy S-1 oracle's extra
restrictions. It compares native and Lean results with Go, checks topic bytes
on every jointly accepted case, and rejects unclassified disagreements. Two
known differences are counted separately in `topic-go-report.json`:

| Input | Lean/x86-64 | Official Go protobuf |
| --- | --- | --- |
| Tag at least `2^32` inside an unknown group | Malformed | Can accept while skipping the group |
| Opening group 101 | Resource limit | Continues parsing; may accept or reject a later malformed suffix |

The comparison verifies the strict Lean result before classifying these
differences. An oversized tag outside a group and unrelated malformed inputs
are not exceptions. Neither observed difference changes the agreed contract.

The Lean kernel, pinned Kraken instruction semantics, `WellFormedLayout`, and
caller ownership are trusted at the formal boundary. Printer, assembler,
linker, CPU, OS mapping, and Rust FFI remain separate native-test boundaries.
MXCSR/x87 preservation is checked natively because Kraken does not model them.
Silver boundary interoperability is still unmeasured.
