import Std
import Libp2pAsm.Woof.Constants

/-! WOOF v1 message-layer types (EIP-8529 draft, EIPs PR #12792).
Structures and wire shapes only — no Merkle proofs computed, no dissemination
implemented (Phase 3), no theorem proofs (Phase 4, after the spec pins are
confirmed). SSZ serialization is defined-layout byte encoding (see Woof/Codec);
there is no generic SSZ implementation here per the family plan. -/

namespace Libp2pAsm.Woof

abbrev Slot := Nat
abbrev Root := List UInt8

/-- `XMSSSignature`: `ByteVector[XMSS_SIGNATURE_SIZE]` (2,404 bytes). -/
abbrev XMSSSignature := List UInt8

abbrev ChunkIndex := Nat
abbrev Chunk := List UInt8

/-- Attestation data of the PQ fork (Gloas layout): two uint64 slots, three
32-byte roots, two uint64 checkpoints. Fixed SSZ view: 128 bytes. -/
structure AttestationData where
  slot : Nat
  index : Nat
  beaconBlockRoot : Root
  sourceEpoch : Nat
  sourceRoot : Root
  targetEpoch : Nat
  targetRoot : Root

deriving instance BEq, DecidableEq, Repr for AttestationData

/-- Attestation per EIP-8529: the Gloas progressive container; field order in
the draft is aggregation_bits, data, committee_bits. `AggregationBits` is a
`ProgressiveBitList` (serialized like `Bitlist[N]`, terminator bit included)
and `CommitteeBits` is `Bitvector[MAX_COMMITTEES_PER_SLOT_PQ]`. -/
structure Attestation where
  aggregationBits : List Bool
  data : AttestationData
  committeeBits : List Bool

deriving instance BEq, DecidableEq, Repr for Attestation

/-- `AggregateID`: the waggle object ID of an aggregate, SSZ serialized to
48 bytes. -/
structure AggregateID where
  slot : Nat
  aggregatorIndex : Nat
  headerRoot : Root

deriving instance BEq, DecidableEq, Repr for AggregateID

/-- `AggregateHeader`: the signed object (EIP-8529 draft). -/
structure AggregateHeader where
  aggregatorIndex : Nat
  aggregate : Attestation
  proofChunksRoot : Root

deriving instance BEq, DecidableEq, Repr for AggregateHeader

/-- `SignedAggregateHeader`: `AggregateHeader` plus the 2,404-byte leanXMSS
signature, treated as an opaque byte vector. -/
structure SignedAggregateHeader where
  message : AggregateHeader
  signature : XMSSSignature

deriving instance BEq, DecidableEq, Repr for SignedAggregateHeader

/-- `ProofChunkMetadata`: `have`/`request`, each `Bitvector[64]`, one bit per
proof chunk. SSZ bit vectors pack least-significant-bit first. -/
structure ProofChunkMetadata where
  haveBits : List Bool
  requestBits : List Bool

deriving instance BEq, DecidableEq, Repr for ProofChunkMetadata

/-- `ProofChunk`: one disseminated proof chunk with its Merkle branch
(Vector[Bytes32, 6]) against `proof_chunks_root`. -/
structure ProofChunk where
  index : ChunkIndex
  chunk : Chunk
  chunkInclusionProof : List Root

deriving instance BEq, DecidableEq, Repr for ProofChunk

/-- `AggregatePiece`: one waggle piece; the signed header travels with the
peer's first chunk (`List[SignedAggregateHeader, 1]` on the wire). -/
structure AggregatePiece where
  signedHeader : Option SignedAggregateHeader := none
  chunk : ProofChunk

deriving instance BEq, DecidableEq, Repr for AggregatePiece

/-- Tracking window end: slot + MIN_ATTESTATION_INCLUSION_DELAY_PQ (2,
consensus-specs pq preset at 2f2bf712), plus clock disparity. -/
def trackingWindowSlots : Nat := 2

/-- Committee bit-vector byte width: ceil(16 / 8) = 2 bytes. -/
def committeeBitsBytes : Nat := (maxCommitteesPerSlotPQ + 7) / 8

end Libp2pAsm.Woof
