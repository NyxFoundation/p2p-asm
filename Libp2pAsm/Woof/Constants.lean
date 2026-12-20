import Std

/-! WOOF v1 constants (EIP-8529) and Waggle dissemination parameters.

The PQ sizes follow consensus-specs at
`4aa9b2e5dcb4062f6314ec48a780c80ff5673287` (pq-devnet-5, leanVM 0.24).
EIP-8529 at `2d8a59636040eec42fc417f58a6c55fddbb81d02` still specifies
2404-byte signatures, 6683-byte headers and 23276-byte pieces. We use its
container layouts and size formulas with the target PQ signature size instead.
See docs/woof-leaves.md for the derivation and the integration boundary.
The devnet tuning of the dissemination parameters follows the EIP text:
`PUSH_PHASE` and `REQUEST_DELAY` stay `0` pending the devnet-3/4
results. -/

namespace Libp2pAsm.Woof

/-- Size of a leanXMSS signature in bytes (consensus-specs pq pinned). -/
def XMSS_SIGNATURE_SIZE : Nat := 2264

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

/-- Mainnet PQ aggregation limit: 2048 validators times 16 committees. -/
def MAX_AGGREGATION_BITS : Nat := 2048 * MAX_COMMITTEES_PER_SLOT_PQ

/-- SSZ offset + signature + header fixed part + attestation fixed part + bitlist.
Equivalent to EIP-8529's signed-aggregate bound minus proof/offset plus root: 6543. -/
def MAX_SIGNED_AGGREGATE_HEADER_SIZE : Nat :=
  4 + XMSS_SIGNATURE_SIZE + 44 + 134 + (MAX_AGGREGATION_BITS / 8 + 1)

/-- Two container offsets + occupied header-list offset + header + chunk
index/offset/inclusion branch + maximum chunk payload: 23136. -/
def MAX_PIECE_LENGTH : Nat :=
  8 + 4 + MAX_SIGNED_AGGREGATE_HEADER_SIZE + 1 + 4 +
    32 * PROOF_CHUNK_INCLUSION_PROOF_DEPTH + MAX_PROOF_CHUNK_SIZE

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
