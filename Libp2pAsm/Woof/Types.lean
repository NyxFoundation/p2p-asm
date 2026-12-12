import Std

/-! WOOF v1 message-layer types (EIP-8529 draft). Skeleton definitions only —
no merkle proofs computed, no dissemination implemented (Phase 3). -/

namespace Libp2pAsm.Woof

abbrev Slot := Nat
abbrev Root := List UInt8

/-- AggregateID: slot + aggregator index + header root (48 bytes). -/
structure AggregateID where
  slot : Nat
  aggregatorIndex : Nat
  headerRoot : Root

/-- SignedAggregateHeader: AggregateAndProof with proof replaced by chunks root. -/
structure AggregateHeader where
  aggregatorIndex : Nat
  aggregationBits : List Bool
  committeeBits : List Bool
  proofChunksRoot : Root

structure SignedAggregateHeader where
  message : AggregateHeader
  signature : List UInt8

abbrev ChunkIndex := Nat
abbrev Chunk := List UInt8

/-- One disseminated piece: optional signed header plus a proof chunk. -/
structure AggregatePiece where
  signedHeader : Option SignedAggregateHeader := none
  index : ChunkIndex
  chunk : Chunk

/-- ProofChunkMetadata: have/request bitvectors of 64 chunks. -/
structure ProofChunkMetadata where
  haveBits : Nat     -- Bitvector[64] packed (field named have in the EIP)
  requestBits : Nat  -- Bitvector[64] packed (field named request in the EIP)

/-- Proof chunk inclusion proof: depth-6 sibling branch. -/
structure ChunkInclusionProof where
  branch : List Root

/-- Tracking window end: slot + MIN_ATTESTATION_INCLUSION_DELAY_PQ (2), plus clock disparity. -/
def trackingWindowSlots : Nat := 2

end Libp2pAsm.Woof
