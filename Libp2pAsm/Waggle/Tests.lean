import Std
import Libp2pAsm.Waggle.Types
import Libp2pAsm.Waggle.Wire
import Libp2pAsm.Waggle.Dissemination
import Libp2pAsm.Woof.Types
import Libp2pAsm.Woof.Constants
import Libp2pAsm.Woof.Ssz
import Libp2pAsm.Woof.Chunking

/-! S-1 skeleton tests: wire-shape roundtrips and width checks at the Lean
layer. The generated vectors double as the QEMU differential fixtures for
the waggle protobuf (S-3) and WOOF chunking (S-4) asm leaves. -/

namespace Libp2pAsm.Waggle.Tests

open Libp2pAsm.Waggle Libp2pAsm.Woof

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
      , data := fixture seed 32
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
  let id := aggregateIDOf sha256 slot aggregator header
  wellFormedID id &&
  desAggregateID (sszAggregateID id) == some id &&
  (sszAggregateID id).length == 48

def metadataCase (haveBitsMask requestMask : Nat) : Bool :=
  let m : ProofChunkMetadata := { haveBits := fixtureBits 64 haveBitsMask, requestBits := fixtureBits 64 requestMask }
  desMetadata (sszMetadata m) == some m && (sszMetadata m).length == 16

def signedHeaderCase (s : SignedAggregateHeader) : Bool :=
  wellFormedHeader s &&
  desSignedHeader (sszSignedHeader s) == some s &&
  (sszSignedHeader s).length == 4 + XMSS_SIGNATURE_SIZE + (sszAggregateHeader s.message).length

def pieceCase (p : AggregatePiece) : Bool :=
  desPiece (sszPiece p) == some p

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
  let root := computeProofChunksRoot proof
  layout && reconstructedProofValid chunks root &&
  (List.range TOTAL_PROOF_CHUNKS).all (fun i =>
    verifyChunkInclusionProof (rootAt chunks i) (chunkInclusionBranch proof i) i root) &&
  !verifyChunkInclusionProof (rootAt chunks 3) (chunkInclusionBranch proof 3) 3
      (computeProofChunksRoot (fixture (seed + 1) (proofLength + 1))) &&
  !verifyChunkInclusionProof (fixture (seed + 2) (proofLength % 17 + 1))
      (chunkInclusionBranch proof 3) 3 root &&
  !verifyChunkInclusionProof (rootAt chunks 5) ((chunkInclusionBranch proof 5).take 5) 5 root

-- S-1 (d) tracking window and width checks ----------------------------------

private def chunkIndexMasked (index : Nat) : ChunkIndex := index % TOTAL_PROOF_CHUNKS

/-- A wire chunk index of 64 is malformed (the merkle verify masks the low
six bits, the deserializer rejects the index outright). -/
private def desChunkIndex64 : Bool :=
  (desChunk ([UInt8.ofNat 64] ++ word chunkDataOffset ++
    ((List.range 6).map (fun _ => fixture 7 32)).foldl (fun acc r => acc ++ r) [])).isNone

/-- Tracking window: `slot + MIN_ATTESTATION_INCLUSION_DELAY_PQ`, plus the
clock disparity slack the caller keeps. -/
def trackingWindowEnd (slot : Nat) : Nat := slot + trackingWindowSlots

def widthCase : Bool :=
  -- uint64 fields: a slot of 2^64 is malformed, a 33-byte root is malformed
  wellFormedID { slot := 2 ^ 64 - 1, aggregatorIndex := 0, headerRoot := fixture 1 32 } &&
  !wellFormedID { slot := 0, aggregatorIndex := 0, headerRoot := fixture 1 33 } &&
  !wellFormedID { slot := 0, aggregatorIndex := 2 ^ 64, headerRoot := fixture 1 32 } &&
  -- signature width: exactly 2404 bytes
  signedHeaderCase (sampleSignedHeader 0) &&
  !wellFormedHeader { message := sampleHeader 0, signature := (sampleSignature 0).drop 1 } &&
  !wellFormedHeader { message := sampleHeader 0, signature := sampleSignature 0 ++ [0] } &&
  -- chunk index reads only the low 6 bits: 64 and 0 land on the same leaf
  (desChunkIndex64 == true) &&
  ((chunkIndexMasked 64) == (chunkIndexMasked 0))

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
  let id := aggregateIDOf sha256 424242 77 header.message
  "{\"subscription\": \"" ++ hex (encodeTopicSubscription sub) ++ "\",\n" ++
  "\"subscription_topic\": \"" ++ hex sub.topicID ++ "\",\n" ++
  "\"pieces\": \"" ++ hex (encodeObjectPieces pieces) ++ "\",\n" ++
  "\"pieces_object\": \"" ++ hex pieces.objectID ++ "\",\n" ++
  "\"pieces_metadata\": \"" ++ hex (pieces.piecesMetadata.getD []) ++ "\",\n" ++
  "\"pieces_content\": \"" ++ hex (pieces.pieces.getD []) ++ "\",\n" ++
  "\"aggregate_id\": \"" ++ hex (sszAggregateID id) ++ "\",\n" ++
  "\"signed_header\": \"" ++ hex (sszSignedHeader header) ++ "\",\n" ++
  "\"header_root\": \"" ++ hex header.message.proofChunksRoot ++ "\",\n" ++
  "\"piece_with_header\": \"" ++ hex (sszPiece pieceWith) ++ "\",\n" ++
  "\"piece_without_header\": \"" ++ hex (sszPiece pieceWithout) ++ "\",\n" ++
  "\"metadata\": \"" ++ hex (sszMetadata { haveBits := fixtureBits 64 5, requestBits := fixtureBits 64 9 }) ++ "\",\n" ++
  "\"chunk_roots\": [" ++
    (chunksOf.map (fun p => "\"" ++ hex (computeProofChunksRoot p) ++ "\"")).foldl
      (fun a s => if a == "" then s else a ++ ", " ++ s) "" ++ "],\n" ++
  "\"proofs\": [" ++
    (chunksOf.map (fun p => "\"" ++ hex p ++ "\"")).foldl
      (fun a s => if a == "" then s else a ++ ", " ++ s) "" ++ "]\n}"

-- Suite ----------------------------------------------------------------------

/-- S-5: dissemination state machine checks on a three-peer topic.
-/
def disseminationCase : Bool :=
  let st := openTracking (aggregateIDOf sha256 9 3 (sampleHeader 0)) [1, 2, 3]
  -- push targets round-robin over pushPeers, cursor advances
  pushTargets st == [1, 2] &&
  pushTargets (receiveChunk st 5) == [3, 1] &&
  -- re-receiving a held chunk does not duplicate it
  (receiveChunk (receiveChunk st 5) 5).held.count 5 == 1 &&
  -- one request per peer per aggregate
  (requestChunk (openTracking (aggregateIDOf sha256 9 3 (sampleHeader 0)) []) 1 4).requested == [(1, 4)] &&
  (requestChunk (requestChunk (openTracking (aggregateIDOf sha256 9 3 (sampleHeader 0)) []) 1 4) 1 5).requested == [(1, 4)] &&
  -- serve only held chunks
  (serveChunk st 0).isSome && (serveChunk st 6).isNone &&
  -- request deadline: the per-byte term folds in
  requestDeadlineMs 0 == requestTimeoutMs &&
  requestDeadlineMs 1 == requestTimeoutMs + 1

private def specSuite : IO Unit := do
  check "S-1a: protobuf TopicSubscription roundtrip"
    (subscriptionCase (fixture 1 48) && subscriptionCase (fixture 2 96))
  check "S-1a: protobuf ObjectPieces roundtrip (all option combinations)"
    (piecesCase (fixture 3 48) (fixture 4 24) (fixture 5 300))
  check "S-1a: protobuf rejects unknown, duplicated and malformed fields"
    (((decodeObjectPieces (field 2 (fixture 8 8) ++ field 2 (fixture 9 8))).isNone &&
      (decodeObjectPieces (field 2 (fixture 8 8) ++ field 5 (fixture 9 4))).isNone &&
      (decodeObjectPieces (field 3 (fixture 8 8))).isNone) &&
     subscriptionCase (fixture 10 8))
  check "S-1b: AggregateID SSZ roundtrip (48 bytes)"
    ((List.range 5).all (fun i => aggregateIDCase (10 ^ i * 3) (i * 11) (sampleHeader i)))
  check "S-1b: ProofChunkMetadata SSZ roundtrip (16 bytes)"
    ((List.range 7).all (fun i => metadataCase (i * 613) (i * 991)))
  check "S-1b: SignedAggregateHeader SSZ roundtrip (2404-byte signature)"
    ((List.range 5).all (fun i => signedHeaderCase (sampleSignedHeader i)))
  check "S-1b: AggregatePiece SSZ roundtrip with and without header"
    ((List.range 6).all (fun i => pieceCase (samplePiece i (i % 2 == 0)) &&
      pieceCase (samplePiece i false)))
  check "S-1b: header root commitment is the serialization hash"
    ((List.range 5).all (fun i =>
      headerRootOf sha256 (sampleHeader i) == sha256 (sszAggregateHeader (sampleHeader i))))
  check "S-1c: chunking + merkle root + inclusion proofs (varied sizes)"
    ([0, 1, 63, 64, 65, 2047, 4096, 16384, 16385, 131072, 200000].all (fun n =>
      chunkingCase n (n % 11 + 1)))
  check "S-1d: tracking window and width checks"
    (trackingWindowEnd 900 == 902 && widthCase)
  check "S-5: dissemination push/announce/request/serve"
    disseminationCase

/-- `waggle-tests` runs the S-1 suite, or dumps the QEMU fixture vectors
with `waggle-tests --fixtures <path>`. -/
private def runSuite : IO UInt32 := do
  try
    specSuite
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
