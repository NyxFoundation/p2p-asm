---
title: WOOF SSZ and proof leaves
last_updated: 2026-12-20
tags:
  - woof
  - rv64
  - ssz
  - differential-testing
---

# WOOF SSZ and proof leaves

S-4 implements the EIP-8529 WOOF containers and proof operations as RV64IM
leaves. The optional `Waggle` and `WaggleAsm` targets remain separate from
the default library. There are no new theorem claims.

The wire layout source is [EIP-8529 at 2d8a596](https://github.com/ethereum/EIPs/blob/2d8a59636040eec42fc417f58a6c55fddbb81d02/EIPS/eip-8529.md).
PQ sizes follow [consensus-specs at 4aa9b2e5](https://github.com/ethereum/consensus-specs/blob/4aa9b2e5dcb4062f6314ec48a780c80ff5673287/specs/_features/pq/beacon-chain.md),
the tentative target in the [pq-devnet-5 notes](https://notes.ethereum.org/@ethpandaops/pq-devnet-5):
leanVM bindings-v0.24.0 (`8b49ee6b`), single-layer leanXMSS at 160 bits.
The owner-approved target uses 2,264-byte signatures. The pinned EIP still
specifies 2,404 bytes, 6,683-byte headers and 23,276-byte pieces; this is an
intentional divergence, not a claim that the EIP was updated. Old signature
widths and offsets are rejected.

## Size derivation and specification audit

The EIP's formulas with the target PQ size give:

| Container or bound | SSZ calculation | Bytes |
| --- | --- | ---: |
| Aggregation bitlist | `32768 / 8 + 1` (terminator) | 4,097 |
| Attestation | `4 + 128 + 2 + 4097` | 4,231 |
| SignedAggregateAndProof | `4 + 2264 + (8 + 4 + 4) + 4231 + 1048576` | 1,055,091 |
| SignedAggregateHeader | `1055091 - (1048576 + 4) + 32` | 6,543 |
| ProofChunk | `1 + 4 + 6 * 32 + 16384` | 16,581 |
| AggregatePiece with header | `8 + 4 + 6543 + 16581` | 23,136 |
| Snappy worst case | `32 + 23136 + floor(23136 / 6)` | 27,024 |
| Waggle frame including prefix | `27024 + 1024` | 28,048 |

The piece's first 8 bytes are two container offsets; the next 4 bytes are
the occupied variable-element list's offset. With 2,048 aggregation bits,
the bitlist is 257 bytes and the signed header is `4 + 2264 + 44 + 134 + 257 = 2703` bytes.
The signed-message offset is 2,268; a headed piece's chunk begins at
`8 + 4 + 2268 + 44 + 134 + bitlist_bytes = 2458 + bitlist_bytes`.

Compared the prior `pq@2f2bf712` pin and the target beacon-chain specification,
and checked the target [validator containers](https://github.com/ethereum/consensus-specs/blob/4aa9b2e5dcb4062f6314ec48a780c80ff5673287/specs/_features/pq/validator.md)
and [mainnet preset](https://github.com/ethereum/consensus-specs/blob/4aa9b2e5dcb4062f6314ec48a780c80ff5673287/presets/mainnet/phase0.yaml).
No further WOOF wire changes are required: Attestation still has progressive
fields 0, 1 and 3, AttestationData is 128 bytes, CommitteeBits has 16 bits,
and AggregateAndProof retains index/aggregate/proof with no selection proof.
The target explicitly bounds AggregationBits by `2048 * 16 = 32768`, matching
our existing cap. The proof cap remains 1 MiB; the pinned EIP still defines
64 chunks, depth 6, and a 16,384-byte maximum chunk. SSZ roots and inclusion
branch nodes remain 32 bytes, AggregateID 48 bytes, and metadata 16 bytes.

The target also changes XMSSPubkey and VRFRoot to 40 bytes and pads the
32-byte SSZ signing root with 8 zero bytes before XMSS signing/verification.
This repository's WOOF layer serializes neither public keys nor VRF roots
and does not compute the consensus signing root. `Consensus.signatureValid`
and `Consensus.proofValid` receive the header and delegate those operations
to the caller; adapters must implement the target's 40-byte contract.
No key/root field or cryptographic implementation needs updating here.

The size dependency audit covers `Woof.Constants`, SSZ codecs, framing caps,
RV64 `Woof.Schema` and the piece split offset in `Woof.Ssz`, Lean fixtures
and boundary tests, Python fixture offsets and truncation locations, and the
independent Go SSZ oracle's fixed signature array and size policy. The
152-byte borrowed-span descriptor is unchanged: its spans reference the
shorter signature without changing the number of fields. Differential output
capacities derive from serialized lengths. Composed framing and loopback
harnesses use these same updated fixture generators. The committed S-1 JSON
must byte-match a fresh `lake exe waggle-tests --fixtures <path>` export.

## Layout and commitments

The Lean codec replaces S-1's commitment-only AttestationData with the real
128-byte container. Progressive bitlists have a terminal bit; an occupied
`List[SignedAggregateHeader, 1]` includes its own four-byte element offset.
Header roots use [EIP-7495](https://eips.ethereum.org/EIPS/eip-7495) and
[EIP-7916](https://eips.ethereum.org/EIPS/eip-7916), including inactive
signature position 2 and active-field mask 0b1011. Every Merkle node uses
full SHA-256, including internal 64-byte messages.

## SSZ interface

`decodeSsz kind`: a0=input, a1=length, a2=descriptor output, a3=capacity.
Success returns a0=0, a1=consumed, a2=152.

`encodeSsz kind`: a0=input arena, a1=arena length, a2=descriptor, a3=descriptor
capacity, a4=output, a5=output capacity. Success returns a0=0, a1=written,
a2=0. The arena can have arbitrary gaps between fields.

A descriptor has 19 little-endian 64-bit words: header-present, then nine
offset/length pairs relative to the input arena. The present word is 0 or 1
for `piece` and zero for other kinds. Unused pairs are zero.

| Kind | Slots in order |
| --- | --- |
| id | 48-byte AggregateID |
| metadata | 16-byte have/request masks |
| data | 128-byte AttestationData |
| attestation | data, committee bits, terminated aggregation bitlist |
| header | aggregator index, proof root, data, committee bits, bitlist |
| signed | signature, aggregator index, proof root, data, committee bits, bitlist |
| chunk | index, six concatenated sibling roots, chunk bytes |
| piece | signed-header slots 0–5 when present; chunk slots 6–8 |

Both directions enforce field widths, offsets, bitlist termination and
bounds, and index < 64. All validation precedes output publication.
Status 1 means length/span, 2 value/mask, 3 SSZ offset, 4 geometry, and 5
capacity. On failure a1=a2=0 and output stays unchanged.

## Proof interface

`computeProofChunks`: a0=proof, a1=length, a2=output, a3=capacity. The output
is 64 little-endian offset/length pairs (1,024 bytes). Success returns
a0=0, a1=64, a2=ceil(length/64). Trailing empty chunks use offset=proof length.
The routine does not read the proof bytes.

`computeProofChunksRoot`: a0=proof, a1=length, a2=root output, a3=root
capacity, a4=workspace, a5=workspace capacity, a6=SHA constants, a7=constants
capacity. Success returns a0=0, a1=32, a2=0. Workspace is 2,816 bytes;
constants are the 64 FIPS SHA-256 words, zero-extended into little-endian
64-bit words (512 bytes). The caller supplies the immutable constants.

`verifyProofChunkInclusion` takes the same arguments, except a0/a1 contain
the SSZ ProofChunk and a2 points to the expected read-only root. Success
returns a0=0, a1=validity, a2=0. A root mismatch is a completed check with
validity zero. Malformed size, index and offset return status 1, 2 and 3.
The implementation links `CryptoAsm.Asm.Crypto.Whole.body .sha256`.

## Ownership

Input/descriptor/constants are readable, output/workspace/stack writable;
all accessed regions are caller-mapped and disjoint from code. The leaves
check integer ranges and conflicting data/stack ranges before access.
Read-only arenas can contain overlapping borrowed spans. Descriptor,
chunk-layout output, workspace and constants pointers are 8-aligned;
sp is 16-aligned. Byte payloads and digest pointers need no alignment.

ra/sp/gp/tp and s0–s11 are preserved. Other registers are cleared except
the documented results. Owned stack bytes are wiped on return:

| Routine | Stack bytes |
| --- | ---: |
| SSZ decode | 272 |
| SSZ encode, chunk layout | 112 |
| root or valid/mismatched inclusion check | 288 |
| inclusion malformed index/offset | 112 |

Successful hashing wipes all 2,816 workspace bytes. Geometry, length and
capacity failures before stack entry modify no memory. Invalid inclusion
index/offset preserves workspace. No proof operation writes partial output.

## Reproduction

The independent oracle is
[`github.com/pk910/dynamic-ssz v1.4.0`](https://github.com/pk910/dynamic-ssz/tree/v1.4.0),
pinned in `tests/woof/go/go.mod` and `go.sum`. It encodes, decodes and hashes
typed containers through the generic library. Go's `crypto/sha256` hashes
chunks, and generic SSZ hashes the 64-root vector. Fixtures are deterministic
and generated by the harness; no external fixture corpus is required.

Required executables: Lean/Lake from `lean-toolchain`, Go, `qemu-riscv64`,
and GNU `riscv64-unknown-elf-{as,ld,objcopy}`.

```sh
lake build
lake exe libp2p-asm-tests
lake build Tests.Axioms Waggle WaggleAsm waggle-tests
lake exe waggle-tests
python3 tests/waggle/check.py
python3 tests/woof/check.py
python3 tests/woof/merkle.py
```

Each native case compares the Lean RV64 machine state, all registers,
guarded buffers, input immutability and stack/workspace wipes. GNU encoding
must equal generated instruction bytes. QEMU runs both GNU-assembled and
directly encoded images. SSZ wire cases also compare the Lean codec and
progressive Merkle roots to Go. Proof roots additionally compare the Lean
chunking specification. Both runners require at least 80% instruction
coverage per routine on an unfiltered run.

Reports are `.lake/build/native/woof/report.json` and
`merkle-report.json`; case counts distinguish cases from the two QEMU
executions per case. The runners snapshot their probe executables so a
subsequent rebuild cannot remove the executable during a test run.
