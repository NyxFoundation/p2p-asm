import Std
import Libp2pAsm.Waggle.Constants
import Libp2pAsm.Waggle.Types
import Libp2pAsm.Waggle.Codec
import Libp2pAsm.Woof.Constants
import Libp2pAsm.Woof.Types
import Libp2pAsm.Woof.Codec
import Libp2pAsm.Woof.Snappy
import Libp2pAsm.Woof.Framing

/-! Hand-made wire vectors for the waggle v1 protobuf messages and the WOOF
v1 SSZ layouts, plus boundary checks anchored to the EIP-8529 draft numbers
(2,843-byte header for a 2,048-validator committee, 6,683-byte type bound).
The differential harness in Tests/Wire covers the randomized cross-check
against an independent oracle; this module pins the exact bytes, the
canonical re-encoding, and the rejection behavior. -/

namespace WireUnit

open Libp2pAsm.Waggle
open Libp2pAsm.Woof

/- ## Hex helpers -/

private def hexDigit (c : Char) : Nat :=
  if c ≥ '0' && c ≤ '9' then c.toNat - '0'.toNat
  else if c ≥ 'a' && c ≤ 'f' then 10 + c.toNat - 'a'.toNat
  else 0

private def hexBytes (s : String) : List UInt8 :=
  let rec pairs : List Char → List UInt8
    | [] => []
    | a :: b :: rest => [(hexDigit a * 16 + hexDigit b).toUInt8] ++ pairs rest
    | [_] => []
  pairs s.toList


private def bytesRange (n : Nat) : List UInt8 :=
  List.range n |>.map (fun i => i.toUInt8)

private def hexOfDigit (v : Nat) : Char :=
  if v < 10 then Char.ofNat (48 + v) else Char.ofNat (87 + v)

private def hexOf (bytes : List UInt8) : String :=
  bytes.foldl (fun text b =>
    text ++ String.ofList [hexOfDigit (b.toNat / 16), hexOfDigit (b.toNat % 16)]) ""

private def repeated (s : String) (n : Nat) : String :=
  List.range n |>.foldl (fun text _ => text ++ s) ""

private def okHex (result : Except α (List UInt8)) : String :=
  match result with
  | .ok bytes => hexOf bytes
  | .error _ => ""

private def check (name : String) (ok : Bool) : IO Unit := do
  unless ok do throw (IO.userError name)
  IO.println s!"PASS: {name}"

private def expectHex (name : String) (result : Except α (List UInt8))
    (expected : String) : IO Unit :=
  check name (okHex result == expected)

private def expectError [BEq α] (name : String) (result : Except α β)
    (failureType : α) : IO Unit :=
  match result with
  | .ok _ => check name false
  | .error error => check name (error == failureType)

private def expectDecodeHex (name : String) (decoded : Except α β)
    (encode : β → Except α (List UInt8)) (expected : String) : IO Unit :=
  match decoded with
  | .error _ => check name false
  | .ok value => expectHex name (encode value) expected

private def expectDecodeError [BEq α] (name : String) (decoded : Except α β)
    (failureType : α) : IO Unit :=
  match decoded with
  | .error error => check name (error == failureType)
  | .ok _ => check name false

private def encoded (encode : α → Except β (List UInt8)) (value : α) : List UInt8 :=
  match encode value with
  | .ok bytes => bytes
  | .error _ => []

/- ## Shared WOOF values and their exact draft-layout bytes -/

/-- Attestation data of the draft layout: 10..41, 00..31, 40..71. -/
def attestationData : AttestationData :=
  ⟨8, 1, (bytesRange 42).drop 10, 3, bytesRange 32, 4, (bytesRange 72).drop 40⟩

/-- The fixed 128-byte layout of `attestationData`. -/
def attestationDataHex : String :=
  "08000000000000000100000000000000"
    ++ "0a0b0c0d0e0f101112131415161718191a1b1c1d1e1f20212223242526272829"
    ++ "0300000000000000"
    ++ "000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f"
    ++ "0400000000000000"
    ++ "28292a2b2c2d2e2f303132333435363738393a3b3c3d3e3f4041424344454647"

/-- aggregation bits t,t,f,t; committee bits {0, 15}. -/
def attestation : Attestation :=
  ⟨[true, true, false, true], attestationData,
   List.range 16 |>.map (fun i => i == 0 || i == 15)⟩

def attestationHex : String :=
  "86000000" ++ attestationDataHex ++ "01801b"

def aggregateHeader : AggregateHeader :=
  ⟨5, attestation, List.replicate 32 0xee.toUInt8⟩

def aggregateHeaderHex : String :=
  "05000000000000002c000000" ++ repeated "ee" 32 ++ attestationHex

def signedHeader : SignedAggregateHeader :=
  ⟨aggregateHeader, List.replicate 2404 0xf3.toUInt8⟩

def signedHeaderHex : String :=
  "68090000" ++ repeated "f3" 2404 ++ aggregateHeaderHex

/-- Proof chunk: index 3, eight data bytes, branch of six filled roots. -/
def proofBranch : List Root :=
  List.range 6 |>.map (fun i => List.replicate 32 (i + 1).toUInt8)

def smallProofChunk : ProofChunk :=
  ⟨3, bytesRange 8, proofBranch⟩

def proofChunkHex : String :=
  "03c5000000"
    ++ (List.range 6 |>.foldl
      (fun text i => text ++ hexOf (List.replicate 32 (i + 1).toUInt8)) "")
    ++ "0001020304050607"

/-- Proof chunk: empty chunk at the top index. -/
def emptyProofChunk : ProofChunk := ⟨63, [], List.replicate 6 (List.replicate 32 0)⟩

def emptyProofChunkHex : String :=
  "3fc5000000" ++ repeated "00" 192

/-- AggregateID: slot 1048576, aggregator index 77, root 01..20. -/
def aggregateIDHex : String :=
  "00001000000000004d00000000000000"
    ++ "0102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f20"

/- ## Waggle vectors -/

def topic : List UInt8 :=
  "/eth2/abcdefab/beacon_aggregate_and_proof/ssz_snappy".toUTF8.data.toList

def topicHex : String :=
  "0a342f657468322f61626364656661622f626561636f6e5f6167677265676174655f616e645f70726f6f662f73737a5f736e61707079"

private def testWaggle : IO Unit := do
  expectHex "should encode TopicSubscription as the single length-delimited field 1"
    (encodeTopicSubscription ⟨topic⟩) topicHex
  check "should decode TopicSubscription"
    (match decodeTopicSubscription (hexBytes topicHex) with
    | .ok value => value.topicID == topic
    | .error _ => false)
  check "should decode TopicSubscription with an empty topic"
    (match decodeTopicSubscription (hexBytes "0a00") with
    | .ok value => value.topicID == []
    | .error _ => false)
  expectHex "should encode ObjectPieces with the optional fields absent"
    (encodeObjectPieces ⟨hexBytes "c3", none, none⟩) "1201c3"
  expectHex "should encode ObjectPieces with all fields in field-number order"
    (encodeObjectPieces ⟨hexBytes "41414242", some (hexBytes "0102"), some (hexBytes "030405")⟩)
    "1204414142421a0201022203030405"
  check "should encode ObjectPieces with fields explicitly present and empty"
    (okHex (encodeObjectPieces ⟨bytesRange 48, some [], some []⟩)
      == "1230" ++ hexOf (bytesRange 48) ++ "1a002200")
  expectDecodeHex "should decode the ObjectPieces draft vector"
    (decodeObjectPieces (hexBytes "1204414142421a0201022203030405"))
    encodeObjectPieces "1204414142421a0201022203030405"
  expectDecodeHex "should re-encode a stream whose fields are out of order canonically"
    (decodeObjectPieces
      (hexBytes ("2201551230" ++ repeated "02" 48 ++ "1a027788")))
    encodeObjectPieces ("1230" ++ repeated "02" 48 ++ "1a027788" ++ "220155")
  expectDecodeHex "should accept a non-minimal length varint on decode"
    (decodeObjectPieces
      (hexBytes ("1230" ++ repeated "01" 48 ++ "1a8000" ++ "2203aabbcc")))
    encodeObjectPieces ("1230" ++ repeated "01" 48 ++ "1a00" ++ "2203aabbcc")
  expectError "should reject a wire type other than length-delimited"
    (decodeTopicSubscription (hexBytes ("08" ++ "34" ++ repeated "ff" 10)))
    .wireType
  expectError "should reject a field outside the draft schema"
    (decodeObjectPieces (hexBytes "1201c32a01ff")) .fieldUnknown
  expectError "should reject a duplicated required field"
    (decodeTopicSubscription (hexBytes (topicHex ++ topicHex))) .fieldDuplicate
  expectError "should reject a missing required field"
    (decodeObjectPieces (hexBytes "1a00220101")) .fieldMissing
  expectError "should reject an empty TopicSubscription message"
    (decodeTopicSubscription []) .fieldMissing
  expectError "should reject a length prefix beyond the remaining bytes"
    (decodeTopicSubscription (hexBytes "0a10" ++ topic.take 4)) .truncated
  expectError "should reject a varint whose tenth byte exceeds one"
    (decodeTopicSubscription
      (hexBytes ("0a" ++ repeated "ff" 9 ++ "0e01020304")))
    .varint

/- ## WOOF vectors: encode -/

private def testWoofEncode : IO Unit := do
  expectHex "should encode AggregateID as slot, aggregator index, root (48 bytes)"
    (encodeAggregateID ⟨1048576, 77, bytesRange 32 |>.map (fun i => i + 1)⟩)
    aggregateIDHex
  expectHex "should pack ProofChunkMetadata bit vectors least-significant bit first"
    (encodeProofChunkMetadata
      ⟨List.range 64 |>.map (fun i => i == 0 || i == 1 || i == 4),
       List.replicate 64 false⟩)
    "13000000000000000000000000000000"
  expectHex "should pack the high bit of the last byte as bit 63"
    (encodeProofChunkMetadata
      ⟨List.range 64 |>.map (fun i => i % 2 == 1),
       List.range 64 |>.map (fun i => i == 0 || i == 63)⟩)
    "aaaaaaaaaaaaaaaa0100000000000080"
  expectHex "should encode AttestationData as the fixed 128-byte block"
    (encodeAttestationData attestationData) attestationDataHex
  expectHex "should encode Attestation with the offset of aggregation bits in field order"
    (encodeAttestation attestation) attestationHex
  expectHex "should encode AggregateHeader with the offset before the root"
    (encodeAggregateHeader aggregateHeader) aggregateHeaderHex
  expectHex "should encode SignedAggregateHeader as offset, signature, message"
    (encodeSignedAggregateHeader signedHeader) signedHeaderHex
  expectHex "should encode ProofChunk with index, offset, branch, chunk"
    (encodeProofChunk smallProofChunk) proofChunkHex
  expectHex "should encode an empty chunk at the top index"
    (encodeProofChunk emptyProofChunk) emptyProofChunkHex
  expectHex "should encode a header-less AggregatePiece with both offsets at 8"
    (encodeAggregatePiece ⟨none, smallProofChunk⟩)
    ("0800000008000000" ++ proofChunkHex)
  check "should encode an AggregatePiece whose header travels with the chunk"
    (hexOf (encoded encodeAggregatePiece ⟨some signedHeader, smallProofChunk⟩)
      == "08000000" ++ "270a0000" ++ "04000000" ++ signedHeaderHex ++ proofChunkHex)
  expectHex "should keep the piece list offset at 4 for the single element"
    (encodeAggregatePiece ⟨some signedHeader, emptyProofChunk⟩)
    ("08000000270a000004000000" ++ signedHeaderHex ++ emptyProofChunkHex)

/- ## WOOF vectors: decode -/

private def testWoofDecode : IO Unit := do
  expectDecodeHex "should decode AggregateID unchanged"
    (decodeAggregateID (hexBytes aggregateIDHex)) encodeAggregateID aggregateIDHex
  check "should decode AggregateID values"
    (match decodeAggregateID (hexBytes aggregateIDHex) with
    | .ok value => value.slot == 1048576 && value.aggregatorIndex == 77
    | .error _ => false)
  expectDecodeHex "should decode ProofChunkMetadata least-significant bit first"
    (decodeProofChunkMetadata (hexBytes "aaaaaaaaaaaaaaaa0100000000000080"))
    encodeProofChunkMetadata "aaaaaaaaaaaaaaaa0100000000000080"
  expectDecodeHex "should decode AttestationData unchanged"
    (decodeAttestationData (hexBytes attestationDataHex))
    encodeAttestationData attestationDataHex
  expectDecodeHex "should decode Attestation unchanged"
    (decodeAttestation (hexBytes attestationHex)) encodeAttestation attestationHex
  expectDecodeHex "should decode AggregateHeader unchanged"
    (decodeAggregateHeader (hexBytes aggregateHeaderHex))
    encodeAggregateHeader aggregateHeaderHex
  expectDecodeHex "should decode SignedAggregateHeader unchanged"
    (decodeSignedAggregateHeader (hexBytes signedHeaderHex))
    encodeSignedAggregateHeader signedHeaderHex
  expectDecodeHex "should decode ProofChunk unchanged"
    (decodeProofChunk (hexBytes proofChunkHex)) encodeProofChunk proofChunkHex
  expectDecodeHex "should decode the empty chunk at the top index"
    (decodeProofChunk (hexBytes emptyProofChunkHex)) encodeProofChunk emptyProofChunkHex
  check "should decode an AggregatePiece with the header (list carries its own offset)"
    (match decodeAggregatePiece
      (hexBytes ("08000000270a000004000000" ++ signedHeaderHex ++ proofChunkHex)) with
    | .ok piece => piece.signedHeader == some signedHeader && piece.chunk == smallProofChunk
    | .error _ => false)
  check "should decode a header-less AggregatePiece"
    (match decodeAggregatePiece (hexBytes ("0800000008000000" ++ proofChunkHex)) with
    | .ok piece => piece.signedHeader == none && piece.chunk == smallProofChunk
    | .error _ => false)
  check "should decode a terminated bit list by its highest set bit"
    (match unpackBitlistTerminated (hexBytes "1b") with
    | .ok bits => bits == [true, true, false, true]
    | .error _ => false)
  check "should reject a bit list whose last byte has no terminator"
    (match unpackBitlistTerminated (hexBytes "00") with
    | .error .bits => true
    | _ => false)

/- ## WOOF boundaries and malformed inputs -/

private def testWoofBounds : IO Unit := do
  expectError "should reject a slot beyond uint64"
    (encodeAggregateID ⟨2^64, 0, List.replicate 32 1⟩) .range
  expectError "should reject an aggregator index beyond uint64"
    (encodeAggregateID ⟨0, 2^64, List.replicate 32 1⟩) .range
  expectError "should reject a root that is not 32 bytes"
    (encodeAggregateID ⟨0, 0, List.range 31 |>.map (fun i => i.toUInt8)⟩) .length
  expectError "should reject a 47-byte AggregateID"
    (decodeAggregateID (bytesRange 47)) .length
  expectError "should reject a 49-byte AggregateID"
    (decodeAggregateID (bytesRange 49)) .length
  expectError "should reject 15-byte chunk metadata"
    (decodeProofChunkMetadata (bytesRange 15)) .length
  expectError "should reject 17-byte chunk metadata"
    (decodeProofChunkMetadata (bytesRange 17)) .length
  expectError "should reject a 63-bit have vector on encode"
    (encodeProofChunkMetadata ⟨List.replicate 63 true, List.replicate 64 false⟩)
    .length

  expectError "should reject a truncated Attestation"
    (decodeAttestation ((hexBytes attestationHex).take 130)) .truncated
  expectError "should reject a wrong aggregation-bits offset"
    (decodeAttestation (hexBytes "85000000" ++ (hexBytes attestationHex).drop 4))
    .offset
  expectError "should reject an Attestation whose bit list lost its terminator"
    (decodeAttestation
      ((hexBytes attestationHex).take ((hexBytes attestationHex).length - 1) ++ [0]))
    .bits
  expectError "should reject a wrong proof-chunks-root offset"
    (decodeAggregateHeader
      (hexBytes "05000000000000002b000000" ++ (hexBytes aggregateHeaderHex).drop 12))
    .offset
  expectError "should reject a wrong signature-region offset"
    (decodeSignedAggregateHeader (hexBytes "67090000" ++ (hexBytes signedHeaderHex).drop 4))
    .offset
  expectError "should reject a SignedAggregateHeader shorter than the signature"
    (decodeSignedAggregateHeader (hexBytes ("67090000" ++ repeated "f3" 2403)))
    .truncated

  expectError "should reject a wrong chunk offset"
    (decodeProofChunk (hexBytes "02c4000000" ++ (hexBytes proofChunkHex).drop 5))
    .offset
  expectError "should reject a chunk beyond MAX_PROOF_CHUNK_SIZE"
    (decodeProofChunk
      (hexBytes ("02c5000000" ++ repeated "00" 192 ++ repeated "07" 32770))) .length
  expectError "should reject a truncated ProofChunk"
    (decodeProofChunk (bytesRange 196)) .truncated
  expectError "should reject a chunk index beyond uint8 on encode"
    (encodeProofChunk ⟨256, [], proofBranch⟩) .range
  expectError "should reject a chunk beyond the size bound on encode"
    (encodeProofChunk ⟨2, List.replicate 16385 7, proofBranch⟩) .length
  expectError "should reject a branch that is not six roots"
    (encodeProofChunk ⟨2, [], List.range 5 |>.map (fun _ => List.replicate 32 1)⟩)
    .length

  expectError "should reject a piece offset beyond the message"
    (decodeAggregatePiece (hexBytes "08000000ffff0000" ++ hexBytes proofChunkHex))
    .offset
  expectError "should reject a piece whose header list offset skips the element slot"
    (decodeAggregatePiece
      (hexBytes ("080000006f090000" ++ "67090000" ++ repeated "f3" 2403)))
    .offset

  let wideHeader : SignedAggregateHeader :=
    ⟨⟨5, ⟨List.replicate 2048 true, attestationData, List.replicate 16 false⟩,
      List.replicate 32 0xee.toUInt8⟩, List.replicate 2404 0xf3.toUInt8⟩
  check "should hit the EIP-8529 draft size of 2,843 bytes for 2,048 attesters"
    ((encoded encodeSignedAggregateHeader wideHeader).length == 2843)
  check "should decode the 2,843-byte header back unchanged"
    (match decodeSignedAggregateHeader (encoded encodeSignedAggregateHeader wideHeader) with
    | .ok header => header == wideHeader
    | .error _ => false)
  let maxHeader : SignedAggregateHeader :=
    ⟨⟨5, ⟨List.replicate 32768 true, attestationData, List.replicate 16 false⟩,
      List.replicate 32 0xee.toUInt8⟩, List.replicate 2404 0xf3.toUInt8⟩
  check "should fill the 6,683-byte type bound exactly"
    ((encoded encodeSignedAggregateHeader maxHeader).length
      == maxSignedAggregateHeaderSize)
  expectError "should reject a header beyond the 6,683-byte bound on encode"
    (encodeSignedAggregateHeader
      ⟨⟨5, ⟨List.replicate 32777 true, attestationData, List.replicate 16 false⟩,
        List.replicate 32 0xee.toUInt8⟩, List.replicate 2404 0xf3.toUInt8⟩)
    .length
  expectError "should reject a signature of 2,403 bytes on encode"
    (encodeSignedAggregateHeader ⟨signedHeader.message, List.replicate 2403 0xf3.toUInt8⟩)
    .length
  expectError "should reject a signature of 2,405 bytes on encode"
    (encodeSignedAggregateHeader ⟨signedHeader.message, List.replicate 2405 0xf3.toUInt8⟩)
    .length

private def testSnappy : IO Unit := do
  check "should round-trip a snappy literal-only block"
    (match snappyDecode (snappyEncode (bytesRange 70)) with
    | .ok back => back == bytesRange 70
    | .error _ => false)
  check "should decode the python-snappy encoding of a literal payload"
    (match snappyDecode (hexBytes "0f38000102030405060708090a0b0c0d0e") with
    | .ok back => back == bytesRange 15
    | .error _ => false)
  check "should reject an empty snappy stream"
    (match snappyDecode [] with
    | .error .truncated => true
    | _ => false)
  check "should decode the empty block"
    (match snappyDecode [0] with
    | .ok back => back == []
    | .error _ => false)
  check "should round-trip the maximum framed piece payload through snappy"
    (match snappyDecode (snappyEncode (List.replicate 23276 7)) with
    | .ok back => back == List.replicate 23276 7
    | .error _ => false)

private def testFraming : IO Unit := do
  let piece := match encodeAggregatePiece ⟨some signedHeader, smallProofChunk⟩ with
    | .ok pieceBytes => pieceBytes
    | .error _ => []
  let framedPiece : AggregatePiece := ⟨some signedHeader, smallProofChunk⟩
  check "should frame a piece at or below maxPieceLength"
    (match decodeAggregatePieceSnappy (snappyEncode piece) false with
    | .ok back => back == framedPiece
    | .error _ => false)
  check "should apply the strict chunk-index shim"
    (match decodeAggregatePieceSnappy (snappyEncode piece) true with
    | .ok back => back == framedPiece && proofChunkIndexInRange smallProofChunk
    | .error _ => false)
  check "should reject framing beyond maxPieceLength before decompressing"
    (match decodeAggregatePieceSnappy (hexBytes "c0b60141") false with
    | .error .oversize => true
    | _ => false)
  check "maxPieceLength equals the EIP-8529 draft number 23,276"
    (maxPieceLength == 23276)

def run : IO Unit := do
  testWaggle
  testWoofEncode
  testWoofDecode
  testWoofBounds
  testSnappy
  testFraming

end WireUnit
