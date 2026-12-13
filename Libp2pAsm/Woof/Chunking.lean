import Std
import Libp2pAsm.Woof.Types
import Libp2pAsm.Woof.Constants
import CryptoAsm.Spec.Crypto.SHA256

/-! EIP-8529 §Chunking at the Lean layer: `compute_proof_chunks`,
`compute_proof_chunks_root` and `verify_proof_chunk_inclusion_proof`
exactly as the EIP specifies them, on top of the Lean SHA-256
specification. The proof serializes as a `ByteList` (raw bytes, no
length prefix); the chunk size is `ceil(len / TOTAL_PROOF_CHUNKS)`; no
padding is added, so the trailing chunks may be empty.

Leaf hashes are the padded SHA-256 of a chunk. Internal node hashes are
the unpadded one-block compression of two concatenated 32-byte nodes —
the SSZ `hash` of the tree, never a padded full-message hash. -/

namespace Libp2pAsm.Woof

open CryptoAsm.Spec.Crypto.SHA256

/-- Padded SHA-256 of a message, the EIP's `hash`. -/
def sha256 (message : List UInt8) : List UInt8 :=
  match CryptoAsm.Spec.Crypto.SHA256.hash message with
  | .ok bytes => bytes
  | .error _ => []

/-- Unpadded one-block SHA-256 over at most 64 bytes, zero-padded to the
block: the internal node hash of the chunks tree. -/
def sha256Block (node : List UInt8) : List UInt8 :=
  let head := node.take 64
  let padded := head ++ List.replicate (64 - head.length) 0
  let block : Vector UInt8 64 :=
    Vector.ofFn fun i : Fin 64 => (padded.toArray.getD i.val 0)
  (CryptoAsm.Spec.Crypto.SHA256.compress initial block).toBytes

-- EIP-8529 §Chunking ------------------------------------------------------

/-- Chunk size `ceil(len / TOTAL_PROOF_CHUNKS)`; zero for an empty proof. -/
def chunkSize (proofLength : Nat) : Nat :=
  (proofLength + TOTAL_PROOF_CHUNKS - 1) / TOTAL_PROOF_CHUNKS

/-- `compute_proof_chunks`: the 64 chunks of the serialized proof. -/
def computeProofChunks (proof : List UInt8) : List Chunk :=
  let size := chunkSize proof.length
  (List.range TOTAL_PROOF_CHUNKS).map (fun i => ((proof.drop (i * size)).take size))

/-- Sibling index of a tree node at some depth. -/
def siblingAt : Nat → Nat := fun i => i ^^^ 1

def levelOf : List Root → List Root
  | level =>
    (List.range (level.length / 2)).map (fun j =>
      match level[2 * j]?, level[2 * j + 1]? with
      | some a, some b => sha256Block (a ++ b)
      | some a, none => sha256Block a
      | _, _ => [])

/-- The levels of the chunks tree, leaf level first, 64 leaves deep 0. -/
def merkleLevels (leaves : List Root) : List (List Root) :=
  (((List.range (PROOF_CHUNK_INCLUSION_PROOF_DEPTH + 1)).foldl
      (fun acc _ => levelOf (acc.head?.getD []) :: acc) [leaves]).reverse)

/-- Root of the padded 64-leaf tree over the chunk hashes. -/
def treeRoot : List (List Root) → Root
  | levels => match (levels.filter (fun level => !level.isEmpty)).getLast? with
              | some last => last.headD [] | none => []

/-- `compute_proof_chunks_root`: the chunks, their padded SHA-256 leaves and
the depth-6 tree root. -/
def computeProofChunksRoot (proof : List UInt8) : Root :=
  treeRoot (merkleLevels ((computeProofChunks proof).map sha256))

/-- Merkle branch of chunk `index` against its proof. -/
def chunkInclusionBranch (proof : List UInt8) (index : ChunkIndex) : List Root :=
  let levels := merkleLevels ((computeProofChunks proof).map sha256)
  (List.range PROOF_CHUNK_INCLUSION_PROOF_DEPTH).map (fun depth =>
    match levels[depth]? with
    | some level => match level[siblingAt (index / 2 ^ depth)]? with
      | some node => node | none => []
    | none => [])

/-- `verify_proof_chunk_inclusion_proof`: `is_valid_merkle_branch` of
`hash(chunk)` over the depth-6 branch at `index` (only the low 6 bits of
the index are read) to the root. -/
def verifyChunkInclusionProof (chunk : Chunk) (branch : List Root)
    (index : ChunkIndex) (root : Root) : Bool :=
  if branch.length != PROOF_CHUNK_INCLUSION_PROOF_DEPTH then false else
  let idx := index % TOTAL_PROOF_CHUNKS
  let compute := branch.zipIdx.foldl (fun acc (sibling, depth) =>
    let right := (idx / 2 ^ depth) % 2 == 1
    if right then sha256Block (sibling ++ acc) else sha256Block (acc ++ sibling))
    (sha256 chunk)
  compute == root

/-- Reconstruction check of a completed aggregate: the concatenation of the
64 chunks, re-chunked and re-hashed, reproduces the signed root. -/
def reconstructedProofValid (chunks : List Chunk) (root : Root) : Bool :=
  let proof := chunks.foldl (fun acc c => acc ++ c) []
  computeProofChunksRoot proof == root

end Libp2pAsm.Woof
