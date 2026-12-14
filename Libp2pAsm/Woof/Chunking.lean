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

Leaf and internal-node hashes use full, padded SHA-256. -/

namespace Libp2pAsm.Woof

open CryptoAsm.Spec.Crypto.SHA256

/-- Padded SHA-256 of a message, the EIP's `hash`. -/
def sha256 (message : List UInt8) : List UInt8 :=
  match CryptoAsm.Spec.Crypto.SHA256.hash message with
  | .ok bytes => bytes
  | .error _ => []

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
      | some a, some b => sha256 (a ++ b)
      | some a, none => sha256 a
      | _, _ => [])

/-- The levels of the chunks tree, leaf level first, 64 leaves deep 0. -/
def merkleLevels (leaves : List Root) : List (List Root) :=
  (((List.range PROOF_CHUNK_INCLUSION_PROOF_DEPTH).foldl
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
`hash(chunk)` over the depth-6 branch at `index` to the root. -/
def verifyChunkInclusionProof (chunk : Chunk) (branch : List Root)
    (index : ChunkIndex) (root : Root) : Bool :=
  if index ≥ TOTAL_PROOF_CHUNKS || chunk.length > MAX_PROOF_CHUNK_SIZE ||
      branch.length != PROOF_CHUNK_INCLUSION_PROOF_DEPTH || root.length != 32 ||
      !(branch.all fun node => node.length == 32) then false else
  let idx := index
  let compute := branch.zipIdx.foldl (fun acc (sibling, depth) =>
    let right := (idx / 2 ^ depth) % 2 == 1
    if right then sha256 (sibling ++ acc) else sha256 (acc ++ sibling))
    (sha256 chunk)
  compute == root

/-- Reconstruction check of a completed aggregate: the concatenation of the
64 chunks, re-chunked and re-hashed, reproduces the signed root. -/
def reconstructedProofValid (chunks : List Chunk) (root : Root) : Bool :=
  let proof := chunks.foldl (fun acc c => acc ++ c) []
  chunks.length == TOTAL_PROOF_CHUNKS && proof.length ≤ MAX_STARK_PROOF_SIZE &&
  chunks == computeProofChunks proof && computeProofChunksRoot proof == root

end Libp2pAsm.Woof
