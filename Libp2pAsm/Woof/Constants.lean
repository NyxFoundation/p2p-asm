import Std

/-! WOOF v1 constants and spec pins (EIP-8529 draft, EIPs PR #12792).
The family plan keeps every pin-bound constant in this one module so that a
spec pin change stays a single-module diff. The consensus-derived constants
follow the consensus-specs pq preset at 2f2bf712; the size bound follows the
EIP-8529 draft. Pins are TBD. -/

namespace Libp2pAsm.Woof

/-- `TOTAL_PROOF_CHUNKS`: proof chunks per aggregate. -/
def totalProofChunks : Nat := 64

/-- `PROOF_CHUNK_INCLUSION_PROOF_DEPTH`: Merkle branch entries per chunk. -/
def proofChunkInclusionProofDepth : Nat := 6

/-- `MAX_PROOF_CHUNK_SIZE = MAX_STARK_PROOF_SIZE // 64` (16,384 bytes). -/
def maxProofChunkSize : Nat := 16384

/-- `XMSS_SIGNATURE_SIZE`: leanXMSS signature, in bytes. -/
def xmssSignatureSize : Nat := 2404

/-- `MAX_SIGNED_AGGREGATE_HEADER_SIZE` (EIP-8529 draft). -/
def maxSignedAggregateHeaderSize : Nat := 6683

/-- `MAX_COMMITTEES_PER_SLOT_PQ` = 2**4 = 16 (consensus-specs pq preset at
2f2bf712, provisional until the EIP pin is confirmed). -/
def maxCommitteesPerSlotPQ : Nat := 16

end Libp2pAsm.Woof
