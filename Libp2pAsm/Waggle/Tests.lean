import Std
import Tests.Waggle.State
import Tests.Waggle.PqSizes
import Tests.Waggle.Objects
import Libp2pAsm.Waggle.Types
import Libp2pAsm.Waggle.Wire
import Libp2pAsm.Woof.Types
import Libp2pAsm.Woof.Constants
import Libp2pAsm.Woof.Ssz
import Libp2pAsm.Woof.Merkle

/-! S-1 skeleton tests: wire-shape roundtrips and width checks at the Lean
layer. The generated vectors double as the QEMU differential fixtures for
the waggle protobuf (S-3) and WOOF chunking (S-4) asm leaves. -/

namespace Libp2pAsm.Waggle.Tests

open Libp2pAsm.Waggle Libp2pAsm.Woof

private def encoded (encoder : α → Except SszError (List UInt8)) (value : α) : List UInt8 :=
  (encoder value).toOption.get!

private def decoded (decoder : List UInt8 → Except SszError α) (value : List UInt8) : Option α :=
  (decoder value).toOption

private def wellFormedID (value : AggregateID) : Bool := (encodeAggregateID value).isOk
private def wellFormedHeader (value : SignedAggregateHeader) : Bool :=
  (encodeSignedAggregateHeader value).isOk

private def check (name : String) (ok : Bool) : IO Unit := do
  unless ok do throw (IO.userError s!"FAIL: {name}")
  IO.println s!"PASS: {name}"

/-- Deterministic byte vector. -/
def fixture (seed n : Nat) : List UInt8 :=
  (List.range n).map (fun i =>
    let value := (seed * 2654435761 + i * 40503 + (i * seed) % 251) % 256
    UInt8.ofNat value)

/-- Deterministic bitvector. -/
def fixtureBits (n seed : Nat) : List Bool :=
  (List.range n).map (fun i => (seed * (i + 3) + i / 7) % 5 < 2)

def rootAt (xs : List Root) (i : Nat) : Root :=
  match xs[i]? with | some r => r | none => []

def sampleHeader (seed : Nat) : AggregateHeader :=
  { aggregatorIndex := 7 + seed
  , aggregate :=
      { aggregationBits := fixtureBits (17 + seed % 9) seed
      , data := ⟨seed, 0, fixture seed 32, 1, fixture (seed+1) 32, 2, fixture (seed+2) 32⟩
      , committeeBits := fixtureBits 16 seed }
  , proofChunksRoot := fixture (seed + 1) 32 }

def sampleSignature (seed : Nat) : List UInt8 := fixture (seed + 5) XMSS_SIGNATURE_SIZE

def sampleSignedHeader (seed : Nat) : SignedAggregateHeader :=
  { message := sampleHeader seed, signature := sampleSignature seed }

def samplePiece (seed : Nat) (withHeader : Bool) : AggregatePiece :=
  { signedHeader := if withHeader then some (sampleSignedHeader seed) else none
  , chunk :=
      { index := seed % TOTAL_PROOF_CHUNKS
      , chunk := fixture seed (1000 + seed * 17)
      , branch := (List.range PROOF_CHUNK_INCLUSION_PROOF_DEPTH).map (fun d => fixture (seed + 3 + d) 32) } }

-- S-1 (a) protobuf shapes ---------------------------------------------------

def subscriptionCase (topic : List UInt8) : Bool :=
  subscriptionRoundtrip { topicID := topic }

def piecesCase (objectID metadata pieces : List UInt8) : Bool :=
  piecesRoundtrip (fullObjectPieces objectID metadata pieces) &&
  piecesRoundtrip { objectID := objectID } &&
  piecesRoundtrip { objectID := objectID, piecesMetadata := some metadata } &&
  piecesRoundtrip { objectID := objectID, pieces := some pieces }

-- S-1 (b) WOOF container roundtrips -----------------------------------------

def aggregateIDCase (slot aggregator : Nat) (header : AggregateHeader) : Bool :=
  let id : AggregateID := ⟨slot, aggregator, (headerRootOf header).toOption.get!⟩
  wellFormedID id &&
  (decoded decodeAggregateID) ((encoded encodeAggregateID) id) == some id &&
  ((encoded encodeAggregateID) id).length == 48

def metadataCase (haveBitsMask requestMask : Nat) : Bool :=
  let m : ProofChunkMetadata := { haveBits := fixtureBits 64 haveBitsMask, requestBits := fixtureBits 64 requestMask }
  (decoded decodeProofChunkMetadata) ((encoded encodeProofChunkMetadata) m) == some m && ((encoded encodeProofChunkMetadata) m).length == 16

def signedHeaderCase (s : SignedAggregateHeader) : Bool :=
  wellFormedHeader s &&
  (decoded decodeSignedAggregateHeader) ((encoded encodeSignedAggregateHeader) s) == some s &&
  ((encoded encodeSignedAggregateHeader) s).length == 4 + XMSS_SIGNATURE_SIZE + ((encoded encodeAggregateHeader) s.message).length

def pieceCase (p : AggregatePiece) : Bool :=
  (decoded decodeAggregatePiece) ((encoded encodeAggregatePiece) p) == some p

-- S-1 (c) chunking + merkle --------------------------------------------------

def chunkingCase (proofLength seed : Nat) : Bool :=
  let proof := fixture seed proofLength
  let chunks := computeProofChunks proof
  let size := chunkSize proof.length
  let layout := chunks.length == TOTAL_PROOF_CHUNKS &&
    chunks.foldl (fun acc c => acc ++ c) [] == proof &&
    chunks.all (fun c => c.length ≤ size) &&
    (if proofLength == 0 then chunks.all (fun c => c.isEmpty)
     else (chunks.filter (fun c => !c.isEmpty)).length * size ≥ proofLength)
  let levels := merkleLevels (chunks.map sha256)
  let root := treeRoot levels
  let branch := fun index => (List.range 6).map fun depth =>
    ((levels[depth]?.getD []).toArray.getD ((index / 2^depth) ^^^ 1) [])
  layout && reconstructedProofValid chunks root &&
  (List.range TOTAL_PROOF_CHUNKS).all (fun i =>
    verifyChunkInclusionProof (rootAt chunks i) (branch i) i root) &&
  !verifyChunkInclusionProof (rootAt chunks 3) (branch 3) 3
      (computeProofChunksRoot (fixture (seed + 1) (proofLength + 1))) &&
  !verifyChunkInclusionProof (fixture (seed + 2) (proofLength % 17 + 1))
      (branch 3) 3 root &&
  !verifyChunkInclusionProof (rootAt chunks 5) ((branch 5).take 5) 5 root

-- S-1 (d) tracking window and width checks ----------------------------------



/-- A wire chunk index of 64 is malformed. -/
private def desChunkIndex64 : Bool :=
  ((decoded decodeProofChunk) ([UInt8.ofNat 64] ++ (encoded uint32LE 197) ++
    ((List.range 6).map (fun _ => fixture 7 32)).foldl (fun acc r => acc ++ r) [])).isNone

/-- Tracking window: `slot + MIN_ATTESTATION_INCLUSION_DELAY_PQ`, plus the
clock disparity slack the caller keeps. -/
def trackingWindowEnd (slot : Nat) : Nat := slot + trackingWindowSlots

def widthCase : Bool :=
  -- uint64 fields: a slot of 2^64 is malformed, a 33-byte root is malformed
  wellFormedID { slot := 2 ^ 64 - 1, aggregatorIndex := 0, headerRoot := fixture 1 32 } &&
  !wellFormedID { slot := 0, aggregatorIndex := 0, headerRoot := fixture 1 33 } &&
  !wellFormedID { slot := 0, aggregatorIndex := 2 ^ 64, headerRoot := fixture 1 32 } &&
  -- signature width: exactly 2264 bytes
  signedHeaderCase (sampleSignedHeader 0) &&
  !wellFormedHeader { message := sampleHeader 0, signature := (sampleSignature 0).drop 1 } &&
  !wellFormedHeader { message := sampleHeader 0, signature := sampleSignature 0 ++ [0] } &&
  -- Out-of-range indices must not alias a valid leaf.
  (desChunkIndex64 == true) &&
  !verifyChunkInclusionProof [] (chunkInclusionBranch [] 0) 64 (computeProofChunksRoot [])

-- Fixture vectors for the S-3/S-4 asm differential harnesses ------------------

private def digitChar (c : Nat) : UInt8 :=
  if c < 10 then UInt8.ofNat (48 + c) else UInt8.ofNat (87 + c)

/-- Hex of a byte list. -/
def hex (bytes : List UInt8) : String :=
  (String.fromUTF8? ((bytes.flatMap (fun b =>
    [digitChar (b.toNat / 16), digitChar (b.toNat % 16)])).foldl (fun acc b => acc.push b) ByteArray.empty)) |>.getD ""

/-- The S-1 vectors as a JSON object consumed by the QEMU drivers. -/
def fixtures : String :=
  let proofs := [0, 1, 63, 64, 65, 2047, 4096, 16384, 16385, 131072, 200000]
  let chunksOf := proofs.map (fun n => fixture (n % 11 + 1) n)
  let sub := { topicID := fixture 1 48 : TopicSubscription }
  let pieces := fullObjectPieces (fixture 3 48) (fixture 4 24) (fixture 5 300)
  let pieceWith := samplePiece 0 true
  let pieceWithout := samplePiece 1 false
  let header := sampleSignedHeader 2
  let id : AggregateID := ⟨424242, 77, (headerRootOf header.message).toOption.get!⟩
  "{\"protocol_id\": \"" ++ hex protocolId ++ "\",\n" ++
  "\"subscription\": \"" ++ hex (encodeTopicSubscription sub) ++ "\",\n" ++
  "\"subscription_topic\": \"" ++ hex sub.topicID ++ "\",\n" ++
  "\"pieces\": \"" ++ hex (encodeObjectPieces pieces) ++ "\",\n" ++
  "\"pieces_object\": \"" ++ hex pieces.objectID ++ "\",\n" ++
  "\"pieces_metadata\": \"" ++ hex (pieces.piecesMetadata.getD []) ++ "\",\n" ++
  "\"pieces_content\": \"" ++ hex (pieces.pieces.getD []) ++ "\",\n" ++
  "\"aggregate_id\": \"" ++ hex ((encoded encodeAggregateID) id) ++ "\",\n" ++
  "\"signed_header\": \"" ++ hex ((encoded encodeSignedAggregateHeader) header) ++ "\",\n" ++
  "\"header_root\": \"" ++ hex header.message.proofChunksRoot ++ "\",\n" ++
  "\"piece_with_header\": \"" ++ hex ((encoded encodeAggregatePiece) pieceWith) ++ "\",\n" ++
  "\"piece_without_header\": \"" ++ hex ((encoded encodeAggregatePiece) pieceWithout) ++ "\",\n" ++
  "\"metadata\": \"" ++ hex ((encoded encodeProofChunkMetadata) { haveBits := fixtureBits 64 5, requestBits := fixtureBits 64 9 }) ++ "\",\n" ++
  "\"chunk_roots\": [" ++
    (chunksOf.map (fun p => "\"" ++ hex (computeProofChunksRoot p) ++ "\"")).foldl
      (fun a s => if a == "" then s else a ++ ", " ++ s) "" ++ "],\n" ++
  "\"proofs\": [" ++
    (chunksOf.map (fun p => "\"" ++ hex p ++ "\"")).foldl
      (fun a s => if a == "" then s else a ++ ", " ++ s) "" ++ "]\n}"

-- Suite ----------------------------------------------------------------------

private def specSuite : IO Unit := do
  Tests.Waggle.Objects.run
  check "should use the protocol ID from libp2p/specs#732 at 9328b68"
    (protocolId == "/waggle/1.0".toUTF8.data.toList)
  check "S-1a: protobuf TopicSubscription roundtrip"
    (subscriptionCase (fixture 1 48) && subscriptionCase (fixture 2 96))
  check "S-1a: protobuf ObjectPieces roundtrip (all option combinations)"
    (piecesCase (fixture 3 48) (fixture 4 24) (fixture 5 300))
  check "should accept non-minimal protobuf varints and reject uint32 overflow"
    (decodeTopicSubscription [138, 128, 128, 128, 128, 128, 128, 128, 128, 0, 128, 0] ==
        some { topicID := [] } &&
      (decodeTopicSubscription [10, 128, 128, 128, 128, 16]).isNone &&
      (decodeTopicSubscription [138, 128, 128, 128, 16, 0]).isNone)
  check "should select the last object, skip unknown fields, and require object presence"
    ((decodeObjectPieces (field 2 (fixture 8 8) ++ field 2 (fixture 9 8)) ==
        some { objectID := fixture 9 8 } &&
      decodeObjectPieces (field 2 (fixture 8 8) ++ field 5 (fixture 9 4)) ==
        some { objectID := fixture 8 8 } &&
      (decodeObjectPieces (field 3 (fixture 8 8))).isNone) &&
     subscriptionCase (fixture 10 8))
  check "S-1b: AggregateID SSZ roundtrip (48 bytes)"
    ((List.range 5).all (fun i => aggregateIDCase (10 ^ i * 3) (i * 11) (sampleHeader i)))
  check "S-1b: ProofChunkMetadata SSZ roundtrip (16 bytes)"
    ((List.range 7).all (fun i => metadataCase (i * 613) (i * 991)))
  check "S-1b: SignedAggregateHeader SSZ roundtrip (2264-byte signature)"
    ((List.range 5).all (fun i => signedHeaderCase (sampleSignedHeader i)))
  check "S-1b: AggregatePiece SSZ roundtrip with and without header"
    ((List.range 6).all (fun i => pieceCase (samplePiece i (i % 2 == 0)) &&
      pieceCase (samplePiece i false)))
  check "should bind all progressive header fields to the Merkle root"
    ((List.range 5).all fun i =>
      let h := sampleHeader i
      (headerRootOf h).toOption != (headerRootOf { h with aggregatorIndex := h.aggregatorIndex + 1 }).toOption)
  check "S-1c: chunking + merkle root + inclusion proofs (varied sizes)"
    ([0, 1, 63, 64, 65, 2047, 4096, 16384, 16385, 131072, 200000].all (fun n =>
      chunkingCase n (n % 11 + 1)))
  check "S-1d: tracking window and width checks"
    (trackingWindowEnd 900 == 902 && widthCase)
  check "should reject a noncanonical chunk distribution during reconstruction"
    (let proof : List UInt8 := [1, 2]
     let root := computeProofChunksRoot proof
     reconstructedProofValid (computeProofChunks proof) root &&
     !reconstructedProofValid (proof :: List.replicate 63 []) root &&
     !reconstructedProofValid (computeProofChunks proof |>.take 63) root)

/-- `waggle-tests` runs the S-1 suite, or dumps the QEMU fixture vectors
with `waggle-tests --fixtures <path>`. -/
private def runSuite : IO UInt32 := do
  try
    specSuite
    Tests.Waggle.PqSizes.run
    Tests.Waggle.State.run
    return 0
  catch err =>
    IO.eprintln s!"{err}"
    return 1

def main (args : List String) : IO UInt32 :=
  match args with
  | ["--fixtures", path] => do IO.FS.writeFile path fixtures; return 0
  | _ => runSuite

end Libp2pAsm.Waggle.Tests

-- Lake binds the executable entry to a root-level main of the root module.
def main (args : List String) : IO UInt32 := Libp2pAsm.Waggle.Tests.main args
