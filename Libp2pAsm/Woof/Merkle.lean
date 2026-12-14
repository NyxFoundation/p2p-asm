import Libp2pAsm.Woof.Ssz
import Libp2pAsm.Woof.Chunking

/-! SSZ Merkleization, including EIP-7916 progressive lists and EIP-7495
active field positions. Every node uses full SHA-256. -/
namespace Libp2pAsm.Woof

def zeroRoot : Root := List.replicate 32 0

def uintRoot (n : Nat) : Root :=
  (List.range 32).map fun i => UInt8.ofNat (n / 2^(8*i) % 256)

def byteChunks (bytes : List UInt8) : List Root :=
  (List.range ((bytes.length + 31) / 32)).map fun i =>
    let chunk := (bytes.drop (i*32)).take 32
    chunk ++ List.replicate (32 - chunk.length) 0

/-- The caller chooses a power-of-two width at least as large as the input. -/
def merkleize (chunks : List Root) (width : Nat) : Root :=
  let leaves := chunks ++ List.replicate (width - chunks.length) zeroRoot
  ((List.range (Nat.log2 width)).foldl (fun nodes _ => levelOf nodes) leaves).headD zeroRoot

private def progressiveAux : Nat → List Root → Nat → Root
  | 0, _, _ => zeroRoot
  | fuel + 1, chunks, width =>
    if chunks.isEmpty then zeroRoot else
    sha256 (merkleize (chunks.take width) width ++
      progressiveAux fuel (chunks.drop width) (width * 4))

def merkleizeProgressive (chunks : List Root) : Root :=
  progressiveAux (chunks.length + 1) chunks 1

def attestationDataRoot (data : AttestationData) : Root :=
  let source := sha256 (uintRoot data.sourceEpoch ++ data.sourceRoot)
  let target := sha256 (uintRoot data.targetEpoch ++ data.targetRoot)
  merkleize [uintRoot data.slot, uintRoot data.index, data.beaconBlockRoot, source, target] 8

def attestationRoot (a : Attestation) : Root :=
  let bits := sha256 (merkleizeProgressive (byteChunks (packBits a.aggregationBits)) ++
    uintRoot a.aggregationBits.length)
  let committee := packBits a.committeeBits ++ List.replicate 30 0
  let fields := [bits, attestationDataRoot a.data, zeroRoot, committee]
  sha256 (merkleizeProgressive fields ++ uintRoot 11)

def headerRootOf (h : AggregateHeader) : Except SszError Root := do
  let _ ← encodeAggregateHeader h
  return merkleize [uintRoot h.aggregatorIndex, attestationRoot h.aggregate, h.proofChunksRoot] 4

def aggregateIDOf (h : AggregateHeader) : Except SszError AggregateID := do
  return ⟨h.aggregate.data.slot, h.aggregatorIndex, ← headerRootOf h⟩

end Libp2pAsm.Woof
