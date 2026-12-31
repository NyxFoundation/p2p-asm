---
title: WOOF x86-64 ObjectPieces codec contract
last_updated: 2026-12-31
tags:
  - woof
  - protobuf
  - x86-64
  - formal-verification
---

# WOOF x86-64 ObjectPieces codec contract

The schema is fixed by [Waggle 9328b68f](https://github.com/libp2p/specs/blob/9328b68f8375c54dbe197e1814014a9c916ca5a4/pubsub/waggle.md):
required bytes `objectID = 2`, optional bytes `piecesMetadata = 3`, optional bytes
`pieces = 4`. All payloads are opaque at the protobuf layer. The rules below
follow [protobuf encoding](https://protobuf.dev/programming-guides/encoding/),
[required-field presence](https://protobuf.dev/programming-guides/proto2/#well-formed),
and [message size limits](https://protobuf.dev/programming-guides/proto-limits/).
They do not derive validity from either existing client implementation.

## Wire behavior

- The complete body is smaller than 2 GiB, excluding the outer stream prefix.
  Tags have nonzero field numbers and values below 2^32; LEN values are at most
  2^31-1. Unknown VARINT values are unsigned 64-bit values. At most ten bytes
  are accepted per varint, with tenth-byte value at most one. Bounded nonminimal
  encodings are accepted. Encoders emit shortest varints in field order 2, 3, 4;
  this deterministic sender policy does not constrain accepted field order.
- A top-level LEN field 2 must be present, but its bytes may be empty. Empty input
  and bodies without that field are missing-required-field errors. A present
  empty optional field differs from an absent field; the encoder preserves that
  distinction, and absence is not turned into an empty field.
- Repeated singular fields select the last top-level LEN occurrence. Known field
  numbers with another wire type are checked and skipped as unknown fields.
  Nested occurrences inside an unknown group do not select application fields.
- Structurally valid unknown fields of wire types 0, 1, 2, 3, 4 and 5 are skipped.
  Field zero, wire types 6/7, truncated or overflowing fields, unmatched end groups,
  and incomplete groups reject the complete body, including malformed suffixes
  after the selected fields. Parsing always reaches the end before publication.
- Group depth is limited to 100 with caller-supplied fixed scratch. Exceeding it
  is resource status 8, not malformed status 6. This carried-over local policy is
  not a Waggle/protobuf requirement. There is no dynamic allocation or recursive
  machine call for group parsing.

The prior Lean decoder rejects unknown fields and duplicates. The prior Rust
decoder accepts only LEN records, skips unknown LEN fields, and decompresses each
encountered `pieces` value before replacing it. Both are changed where they differ
from these rules. In particular only the final selected `pieces` reaches Snappy:
an earlier invalid compressed value that is overwritten is irrelevant, whereas
an earlier structurally malformed protobuf record still rejects the message.
The RV64 decoder retains its old rules and does not match this updated Lean
specification; this work changes only the Linux GNU x86-64 implementation.

## ABI

Both Linux GNU x86-64 SysV entries take the family's single pointer in RDI to a
writable, eight-byte-aligned 32-word context. Word 0 is version 1. Return RAX and
word 10 are status; only words 10, 11 and 12 may change. Rejection zeros words 11
and 12 and preserves the entire output. Context, code and live return cell must
be separate from all data ranges; mapped ownership is a caller obligation.

`nyx_woof_v1_encode_object_pieces` uses words 10/11 for object address/length,
12/13 for metadata address/length, 14/15 for pieces address/length, 16 for an
optional-presence mask (bit 0 metadata, bit 1 pieces), and 17/18 for output
address/capacity. Words 1..9 and 19..31 are zero; no scratch is used. Absent
optional arguments are ignored. Read-only input ranges may overlap each other;
every accessed input range must be disjoint from the complete output extent.
Byte buffers need no extra alignment. Success returns body length in word 11
and the presence mask in word 12.

Encoder checks precede data access: invalid header/mask (2), complete body too
large (1), insufficient output capacity (5), pointer-end overflow or input/output
overlap (4), then success (0). An accessed end equal to 2^64 is rejected. Input
and output capacity beyond the complete written body are preserved.

`nyx_woof_v1_decode_object_pieces` uses words 2/3 for scratch address/capacity and
10..13 for input address/length and output address/capacity. All other words
except version are zero. Scratch is 848 bytes aligned to eight: 100 group words
and six tentative span words. Output is three offset/length pairs in field order
(48 bytes, aligned to eight). An absent optional span is `(UINT64_MAX, 0)`;
required presence and present-empty values therefore remain distinct. Success
returns the optional-presence mask in word 11 and consumed body length in word
12. Scratch contents are unspecified once parsing begins.

Decoder checks precede input/scratch access: invalid header (2), oversized body
(1), output/scratch capacity (5), alignment, pointer-end overflow or input/output/
scratch overlap (4), then parsing (6 malformed, 7 missing object, 8 depth budget).
Parsing uses scratch and publishes all three spans only after complete success.
Input, caller frame, SysV saved registers, stack and direction flag are preserved.

## Consumer and proof boundary

[EIP-8529 2d8a5963](https://github.com/ethereum/EIPs/blob/2d8a59636040eec42fc417f58a6c55fddbb81d02/EIPS/eip-8529.md)
assigns SSZ AggregateID, SSZ ProofChunkMetadata and Snappy-block-compressed SSZ
AggregatePiece to the three fields. It limits the whole framed message to
28,211 bytes and uncompressed pieces to 23,276 bytes, and bounds compressed bytes
by `max_compressed_len` of the Snappy header length. The consumer contract keeps
those checks outside the generic codec and requires the sending limits as well
as receiving limits. Object/metadata SSZ validation belongs to the application
layer.

The machine proof covers protobuf projection/encoding, all guarded failures,
termination, exact results, memory preservation and the ABI. It does not prove
Snappy compression/decompression, SSZ, outer framing, Rust allocation/FFI, stream
direction, delivery scheduling, receive timeouts or resource budgets. Snappy is
applied after the final field selection on receive and before protobuf encoding
on send. Silver boundary behavior remains unmeasured. The known official Go
differences for oversized tags inside unknown groups and depth 101 remain explicit
comparison categories; unrelated differences are test failures.

## Proof and validation

`ObjectDecoding.decodeObjectPieces_spec` proves the parser's total execution,
selected spans, rejection preservation, context and SysV frame. Its
`end_to_end` theorem connects the machine to the executable scanner, the
unfuelled structural parser and the public `decodeObjectPieces` specification.
`ObjectEncoding.encodeObjectPieces_spec` covers every guarded encoder outcome;
its `end_to_end` theorem also connects exact output to the public encoder and
`decode_encode_objectPieces` roundtrip. Independent read views into one shared
memory permit partially or completely aliased encoder inputs without assuming
pairwise separation. Only the output must be separate from that read-only memory.

The trusted boundary includes Lean's kernel, pinned Kraken semantics/layout,
the ATT printer, assembler/linker, OS/CPU, and caller-owned mapped memory. Axiom
audits cover private declarations, definitions and instances under both
`Libp2pAsm.X64` and `Libp2pAsm.Waggle`; only `propext`, `Quot.sound`, and
`Classical.choice` are allowed. These audits also check the roundtrip theorem.

CI regenerates both assemblies twice, checks their exact manifest/checksums,
compiles with GCC and Clang, and runs independent Lean/Python/official-Go
comparisons. Decoder cases include all two-byte strings, malformed suffixes,
unknown wire types, duplicate fields, varint overflow and group limits. Encoder
cases cover all optional-presence combinations, present-empty fields, aliased
inputs, varint boundaries, exact capacity and inaccessible rejected pointers.
Guard pages, caller-frame probes and deliberately corrupted assemblies check the
native test harness. The full length domain is proved; copying a near-2-GiB
ObjectPieces body has not been measured in native tests.

## Audit completeness

All five shipped entry points pin the complete types of their total machine
correctness theorem, end-to-end refinement theorem and context-preservation
statement in their audit files. These are separately maintained type checks, not
types inferred from the declaration under audit. CI mutates each machine and
end-to-end theorem to delete it, replace it with `True`, or add a vacuous `False`
assumption; all thirty mutations must fail, and all ten unchanged controls pass.

Each entry also imports a `Nonvacuity` module that constructs concrete context,
data, output, return-cell and machine-state values, proves the caller precondition,
and applies its actual `end_to_end` theorem. The examples cover nonempty payloads,
a chunk remainder, duplicate selection, present-empty optionals and aliased encoder
inputs. CI additionally replaces each decoder's `dataFrame` with `False` and proves
the unchanged total theorem by contradiction: the type checks alone still pass,
but the concrete precondition proofs must fail. These examples guard against empty
contracts; they do not replace the universal theorems or prove that every possible
future specification edit is meaningful.

The emitter has one command/unit/symbol/Program registry. `emit-woof --list` drives
both the expected assembly/checksum set and the final-theorem mutation tests;
regeneration compares every registry entry to its shipped assembly. An extra `.s`
with its own correct checksum is a required negative control, not a new expected
entry inferred from the directory.

The aggregate `Tests.Woof.X64Axioms` audit imports every local Lean source under the
x86-64, Waggle and WOOF source trees (including their umbrella modules). CI checks
Lean's actual imported module names against the filesystem and rejects a fixture
with an unimported source. The aggregate axiom check covers all declarations in
these namespaces, including private declarations, definitions and instances.
This extends the import closure beyond the per-entry-point dependency graphs;
it does not claim new machine refinements for the unported protocol operations.
The only permitted proof axioms remain `propext`, `Quot.sound` and
`Classical.choice`. Contract definitions and these checked type statements remain
reviewed source, and the previously stated semantics/toolchain trust boundary is
unchanged.

The aggregate audit is a test target. The public `Libp2pAsm.X64` module does not
import the test executable's root-level `main`; CI compiles a consumer that
imports this public module and defines its own entry point.

Official Python protobuf 7.37.1 (upb) has two additional known differences,
observed in independent review: it rejects tag/LEN varints of six or more bytes
that this contract and Go accept (for example `92 80 80 80 80 00 00`), and accepts
unknown VARINT payloads whose tenth byte is 2..127 by discarding overflow bits,
which this contract and Go reject (for example `12 00 08` followed by nine `80`
bytes and `02`). Both implementations accept group depth 100 and reject 101.
Canonical encoders do not produce these disputed varints. The upb comparison
was a review experiment, not a CI guarantee; the contract remains unchanged.
