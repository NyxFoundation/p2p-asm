import Std

/-! WOOF v1 constants (EIP-8529) and Waggle dissemination parameters.

The WOOF constants follow the PQ fork as pinned in consensus-specs at
`pq@2f2bf712`. Values that the v5 one-layer change may revise (e.g. the
leanXMSS signature size) are single named definitions, so a follow-up
pins the new numbers in one place. The devnet tuning of the
dissemination parameters is deliberately re-read from the EIP text:
`PUSH_PHASE` and `REQUEST_DELAY` stay `0` pending the devnet-3/4
results. -/

namespace Libp2pAsm.Woof

/-- Size of a leanXMSS signature in bytes (consensus-specs pq pinned). -/
def XMSS_SIGNATURE_SIZE : Nat := 2404

/-- Maximum leanVM proof size in bytes. -/
def MAX_STARK_PROOF_SIZE : Nat := 2 ^ 20

/-- Maximum number of committees in a slot (PQ fork). -/
def MAX_COMMITTEES_PER_SLOT_PQ : Nat := 2 ^ 4

/-- Number of aggregators per committee (PQ fork). -/
def AGGREGATORS_PER_COMMITTEE : Nat := 2 ^ 2

/-- Minimum number of slots between an attestation's slot and its block. -/
def MIN_ATTESTATION_INCLUSION_DELAY_PQ : Nat := 2

/-- Chunks every proof is split into. -/
def TOTAL_PROOF_CHUNKS : Nat := 64

/-- Merkle depth of the chunks tree. -/
def PROOF_CHUNK_INCLUSION_PROOF_DEPTH : Nat := 6

/-- Maximum chunk size in bytes. -/
def MAX_PROOF_CHUNK_SIZE : Nat := MAX_STARK_PROOF_SIZE / TOTAL_PROOF_CHUNKS

/-- Type-specific bound of a serialized `SignedAggregateHeader`. -/
def MAX_SIGNED_AGGREGATE_HEADER_SIZE : Nat := 6683

/-- Length of the largest valid serialized `AggregatePiece`. -/
def MAX_PIECE_LENGTH : Nat := 23276

/-- Sanity bound on attestation aggregation bits. -/
def MAX_AGGREGATION_BITS : Nat := 65536

/-- Chunks each valid chunk is pushed to (EIP-8529 dissemination). -/
def PUSH_PEERS : Nat := 2

/-- Milliseconds after a chunk becomes valid before it is announced. -/
def ANNOUNCE_INTERVAL_MS : Nat := 50

/-- Outstanding chunk requests per peer and aggregate. -/
def MAX_REQUESTS_PER_PEER : Nat := 1

/-- Milliseconds after which a requested chunk can be requested again. -/
def REQUEST_TIMEOUT_MS : Nat := 500

/-- Microseconds added to `REQUEST_TIMEOUT_MS` per chunk byte. -/
def REQUEST_TIMEOUT_PER_BYTE_US : Nat := 16

/-- Milliseconds during which a node pushes the chunks of an aggregate.
`0` pending the devnet-3/4 results. -/
def PUSH_PHASE_MS : Nat := 0

/-- Milliseconds before a node starts requesting missing chunks.
`0` pending the devnet-3/4 results. -/
def REQUEST_DELAY_MS : Nat := 0

end Libp2pAsm.Woof
