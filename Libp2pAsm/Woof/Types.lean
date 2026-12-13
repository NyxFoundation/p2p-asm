import Std
import Libp2pAsm.Woof.Constants

/-! WOOF v1 wire types (EIP-8529). The skeleton types from the Stage-C
commit are aligned with the EIP field layout. `header_root` names the
`hash_tree_root` slot of an `AggregateHeader`; the in-repo commitment
convention (SHA-256 over the SSZ serialization) lives in `Ssz.lean` and
is the single place to swap in the full progressive merkleization during
the proof phase. -/

namespace Libp2pAsm.Woof

abbrev Slot := Nat
abbrev Root := List UInt8

/-- Attestation of the PQ fork, without its inactive signature position.
`data` holds the `AttestationData` commitment (in-repo convention). -/
structure Attestation where
  aggregationBits : List Bool
  data : Root
  committeeBits : List Bool
  deriving BEq, DecidableEq

/-- AggregateHeader: the PQ `AggregateAndProof` with the proof replaced by
the root of its chunks. -/
structure AggregateHeader where
  aggregatorIndex : Nat
  aggregate : Attestation
  proofChunksRoot : Root
  deriving BEq, DecidableEq

/-- SignedAggregateHeader: the signed header whose signature commits to
every chunk through `proof_chunks_root`. -/
structure SignedAggregateHeader where
  message : AggregateHeader
  signature : List UInt8
  deriving BEq, DecidableEq

abbrev ChunkIndex := Nat
abbrev Chunk := List UInt8

/-- AggregateID: slot + aggregator index + header root (48 bytes). -/
structure AggregateID where
  slot : Nat
  aggregatorIndex : Nat
  headerRoot : Root
  deriving BEq, DecidableEq

/-- ProofChunkMetadata: have/request bitvectors over the 64 chunks. -/
structure ProofChunkMetadata where
  haveBits : List Bool
  requestBits : List Bool
  deriving BEq, DecidableEq

/-- One disseminated proof chunk with its inclusion branch. -/
structure ChunkWithProof where
  index : ChunkIndex
  chunk : Chunk
  branch : List Root
  deriving BEq, DecidableEq

/-- AggregatePiece: optional signed header plus one chunk. -/
structure AggregatePiece where
  signedHeader : Option SignedAggregateHeader := none
  chunk : ChunkWithProof
  deriving BEq, DecidableEq

/-- Tracking window end: slot + MIN_ATTESTATION_INCLUSION_DELAY_PQ plus the
clock disparity slack, in slots. -/
def trackingWindowSlots : Nat := MIN_ATTESTATION_INCLUSION_DELAY_PQ

end Libp2pAsm.Woof
