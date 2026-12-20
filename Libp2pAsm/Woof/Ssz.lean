import Std
import Libp2pAsm.Woof.Constants
import Libp2pAsm.Woof.Types

/-! WOOF v1 wire codec (EIP-8529 draft): direct SSZ byte layouts for the
defined message types. No generic SSZ implementation — each encode/decode is
written for its layout, so a pin change to a field order or width stays a
local edit (and the primitives are promotion candidates for a later SSZ
package, see docs/implementation-status.md).

Layout rules follow the SSZ spec as amended by EIP-7916: containers serialize
in field order with the offsets of variable parts interleaved in place (the
offset value is where the referenced part's data starts); a progressive bit
list serializes exactly like a bit list, with the terminator bit at the end.
Offsets are uint32 little-endian. Using the pq-devnet-5 signature size with
the draft's layouts gives 2,703 bytes for a 2,048-validator committee and a
6543-byte type bound; see Constants.lean for the intentional EIP divergence. -/

namespace Libp2pAsm.Woof

/- ## Errors -/

/-- Deserialization and range failures for the WOOF wire layouts. -/
inductive SszError where
  | length
  | offset
  | bits
  | range
  | truncated

deriving instance BEq, DecidableEq, Repr for SszError

/- ## Primitives -/

def uint64LE (value : Nat) : Except SszError (List UInt8) :=
  if value ≥ 2^64 then .error .range
  else .ok (List.range 8 |>.map fun i => ((value / 2^(8*i)) % 256).toUInt8)

def uint64LEAt (bytes : List UInt8) (offset : Nat) : Except SszError Nat :=
  if offset + 8 > bytes.length then .error .truncated
  else
    let value := (List.range 8).foldl
      (fun acc i => acc + (bytes.getD (offset + i) 0).toNat * 2^(8*i)) 0
    .ok value

/-- SSZ offsets: uint32 little-endian. -/
def uint32LE (value : Nat) : Except SszError (List UInt8) :=
  if value ≥ 2^32 then .error .range
  else .ok (List.range 4 |>.map fun i => ((value / 2^(8*i)) % 256).toUInt8)

def uint32LEAt (bytes : List UInt8) (offset : Nat) : Except SszError Nat :=
  if offset + 4 > bytes.length then .error .truncated
  else
    let value := (List.range 4).foldl
      (fun acc i => acc + (bytes.getD (offset + i) 0).toNat * 2^(8*i)) 0
    .ok value

/-- `Root`: exactly 32 bytes. -/
def root32 (root : Root) : Except SszError (List UInt8) :=
  if root.length != 32 then .error .length else .ok root

/-- uint8 (chunk index). -/
def uint8Field (value : Nat) : Except SszError UInt8 :=
  if value ≥ 2^8 then .error .range else .ok value.toUInt8

/-- Packed bits, least-significant bit first within each byte (SSZ
`pack_bits`). -/
def packBits (bits : List Bool) : List UInt8 :=
  let byteCount := (bits.length + 7) / 8
  (List.range byteCount |>.map fun byteIndex =>
    ((List.range 8).foldl (fun acc j =>
      if bits.getD (byteIndex * 8 + j) false then acc + 2^j else acc) 0).toUInt8)

def unpackBits (bytes : List UInt8) : List Bool :=
  bytes.flatMap (fun byte => List.range 8 |>.map fun j => (byte.toNat >>> j) % 2 == 1)

/-- `Bitvector[N]`: exactly width bits, packed LSB-first, no length prefix. -/
def packBitvector (width : Nat) (bits : List Bool) : Except SszError (List UInt8) :=
  if bits.length != width then .error .length else .ok (packBits bits)

def unpackBitvector (width : Nat) (bytes : List UInt8) : Except SszError (List Bool) :=
  if bytes.length != (width + 7) / 8 then .error .length
  else .ok ((unpackBits bytes).take width)

/-- A bit list (and hence a progressive bit list, whose serialization is
identical per EIP-7916): packed LSB-first with a single terminator bit at the
end. -/
def packBitlistTerminated (bits : List Bool) : List UInt8 :=
  packBits (bits ++ [true])

/-- The terminator is the highest set bit of the last byte, so the last byte
must be non-zero. Bits after the terminator are zero by construction. -/
def unpackBitlistTerminated (bytes : List UInt8) : Except SszError (List Bool) := do
  if bytes.isEmpty then .error .bits
  let last := (bytes.drop (bytes.length - 1)).head!
  if last.toNat == 0 then .error .bits
  let terminatorIndex := (bytes.length - 1) * 8 + Nat.log2 last.toNat
  return ((unpackBits bytes).take terminatorIndex)

/-- The Merkle branch of a proof chunk: exactly `depth` 32-byte entries. -/
def inclusionProofBytes (depth : Nat) (branch : List Root) :
    Except SszError (List UInt8) := do
  if branch.length != depth then .error .length
  let leaves ← branch.mapM root32
  return leaves.foldr List.append []

def inclusionProofOf (depth : Nat) (bytes : List UInt8) :
    Except SszError (List Root) :=
  if bytes.length != depth * 32 then .error .length
  else .ok (List.range depth |>.map fun i => (bytes.drop (i * 32)).take 32)

/- ## AttestationData (fixed 128 bytes) -/

def encodeAttestationData (data : AttestationData) : Except SszError (List UInt8) := do
  let slot ← uint64LE data.slot
  let index ← uint64LE data.index
  let beaconBlockRoot ← root32 data.beaconBlockRoot
  let sourceEpoch ← uint64LE data.sourceEpoch
  let sourceRoot ← root32 data.sourceRoot
  let targetEpoch ← uint64LE data.targetEpoch
  let targetRoot ← root32 data.targetRoot
  return slot ++ index ++ beaconBlockRoot ++ sourceEpoch ++ sourceRoot ++ targetEpoch ++ targetRoot

/-- Requires exactly 128 bytes. -/
def decodeAttestationData (bytes : List UInt8) : Except SszError AttestationData := do
  if bytes.length != 128 then .error .length
  let slot ← uint64LEAt bytes 0
  let index ← uint64LEAt bytes 8
  let beaconBlockRoot := (bytes.drop 16).take 32
  let sourceEpoch ← uint64LEAt bytes 48
  let sourceRoot ← root32 ((bytes.drop 56).take 32)
  let targetEpoch ← uint64LEAt bytes 88
  let targetRoot ← root32 ((bytes.drop 96).take 32)
  return ⟨slot, index, beaconBlockRoot, sourceEpoch, sourceRoot, targetEpoch, targetRoot⟩

/- ## Attestation: [offset][data: 128][committee bits: 2][aggregation bits] -/

def encodeAttestation (attestation : Attestation) : Except SszError (List UInt8) := do
  let data ← encodeAttestationData attestation.data
  let committeeBits ← packBitvector MAX_COMMITTEES_PER_SLOT_PQ attestation.committeeBits
  if attestation.aggregationBits.length > MAX_AGGREGATION_BITS then .error .bits
  let aggregationBits := packBitlistTerminated attestation.aggregationBits
  let offset := 4 + data.length + committeeBits.length
  let offsetBytes ← uint32LE offset
  return offsetBytes ++ data ++ committeeBits ++ aggregationBits

def decodeAttestation (bytes : List UInt8) : Except SszError Attestation := do
  let fixedRegion := 4 + 128 + 2
  if bytes.length < fixedRegion + 1 then .error .truncated
  let offset ← uint32LEAt bytes 0
  if offset != fixedRegion then .error .offset
  let data ← decodeAttestationData ((bytes.drop 4).take 128)
  let committeeBits ← unpackBitvector MAX_COMMITTEES_PER_SLOT_PQ
    ((bytes.drop (4 + 128)).take 2)
  let aggregationBits ← unpackBitlistTerminated (bytes.drop fixedRegion)
  if aggregationBits.length > MAX_AGGREGATION_BITS then .error .bits
  return ⟨aggregationBits, data, committeeBits⟩

/- ## AggregateID (fixed 48 bytes) -/

def encodeAggregateID (id : AggregateID) : Except SszError (List UInt8) := do
  let slot ← uint64LE id.slot
  let aggregatorIndex ← uint64LE id.aggregatorIndex
  let headerRoot ← root32 id.headerRoot
  return slot ++ aggregatorIndex ++ headerRoot

def decodeAggregateID (bytes : List UInt8) : Except SszError AggregateID := do
  if bytes.length != 48 then .error .length
  let slot ← uint64LEAt bytes 0
  let aggregatorIndex ← uint64LEAt bytes 8
  let headerRoot ← root32 ((bytes.drop 16).take 32)
  return ⟨slot, aggregatorIndex, headerRoot⟩

/- ## AggregateHeader: [aggregatorIndex: 8][offset: 4][proofChunksRoot: 32]
   [attestation] -/

def encodeAggregateHeader (header : AggregateHeader) : Except SszError (List UInt8) := do
  let aggregatorIndex ← uint64LE header.aggregatorIndex
  let proofChunksRoot ← root32 header.proofChunksRoot
  let attestation ← encodeAttestation header.aggregate
  let offsetBytes ← uint32LE (8 + 4 + 32)
  return aggregatorIndex ++ offsetBytes ++ proofChunksRoot ++ attestation

def decodeAggregateHeader (bytes : List UInt8) : Except SszError AggregateHeader := do
  if bytes.length < 8 + 4 + 32 then .error .truncated
  let aggregatorIndex ← uint64LEAt bytes 0
  let offset ← uint32LEAt bytes 8
  if offset != 8 + 4 + 32 then .error .offset
  let proofChunksRoot ← root32 ((bytes.drop 12).take 32)
  let aggregate ← decodeAttestation (bytes.drop (8 + 4 + 32))
  return ⟨aggregatorIndex, aggregate, proofChunksRoot⟩

/- ## SignedAggregateHeader: [offset: 4][signature: 2264][message] -/

def encodeSignedAggregateHeader (signed : SignedAggregateHeader) :
    Except SszError (List UInt8) := do
  if signed.signature.length != XMSS_SIGNATURE_SIZE then .error .length
  let message ← encodeAggregateHeader signed.message
  let total := 4 + XMSS_SIGNATURE_SIZE + message.length
  if total > MAX_SIGNED_AGGREGATE_HEADER_SIZE then .error .length
  let offsetBytes ← uint32LE (4 + XMSS_SIGNATURE_SIZE)
  return offsetBytes ++ signed.signature ++ message

def decodeSignedAggregateHeader (bytes : List UInt8) :
    Except SszError SignedAggregateHeader := do
  if bytes.length > MAX_SIGNED_AGGREGATE_HEADER_SIZE then .error .length
  if bytes.length < 4 + XMSS_SIGNATURE_SIZE then .error .truncated
  let offset ← uint32LEAt bytes 0
  if offset != 4 + XMSS_SIGNATURE_SIZE then .error .offset
  let signature := (bytes.drop 4).take XMSS_SIGNATURE_SIZE
  let message ← decodeAggregateHeader (bytes.drop (4 + XMSS_SIGNATURE_SIZE))
  return ⟨message, signature⟩

/- ## ProofChunkMetadata (fixed 16 bytes) -/

def encodeProofChunkMetadata (metadata : ProofChunkMetadata) :
    Except SszError (List UInt8) := do
  let haveBits ← packBitvector TOTAL_PROOF_CHUNKS metadata.haveBits
  let requestBits ← packBitvector TOTAL_PROOF_CHUNKS metadata.requestBits
  return haveBits ++ requestBits

def decodeProofChunkMetadata (bytes : List UInt8) :
    Except SszError ProofChunkMetadata := do
  if bytes.length != 2 * ((TOTAL_PROOF_CHUNKS + 7) / 8) then .error .length
  let haveBits ← unpackBitvector TOTAL_PROOF_CHUNKS (bytes.take 8)
  let requestBits ← unpackBitvector TOTAL_PROOF_CHUNKS ((bytes.drop 8).take 8)
  return ⟨haveBits, requestBits⟩

/- ## ProofChunk: [index: 1][offset: 4][inclusion proof: 192][chunk ≤ 16384] -/

def encodeProofChunk (proofChunk : ChunkWithProof) : Except SszError (List UInt8) := do
  if proofChunk.index ≥ TOTAL_PROOF_CHUNKS then .error .range
  let index ← uint8Field proofChunk.index
  if proofChunk.chunk.length > MAX_PROOF_CHUNK_SIZE then .error .length
  let branch ← inclusionProofBytes PROOF_CHUNK_INCLUSION_PROOF_DEPTH proofChunk.branch
  let offsetBytes ← uint32LE (1 + 4 + branch.length)
  return [index] ++ offsetBytes ++ branch ++ proofChunk.chunk

def decodeProofChunk (bytes : List UInt8) : Except SszError ChunkWithProof := do
  let fixedRegion := 1 + 4 + PROOF_CHUNK_INCLUSION_PROOF_DEPTH * 32
  if bytes.length < fixedRegion then .error .truncated
  let offset ← uint32LEAt bytes 1
  if offset != fixedRegion then .error .offset
  let index := bytes.head!.toNat
  if index ≥ TOTAL_PROOF_CHUNKS then .error .range
  let chunkInclusionProof ← inclusionProofOf PROOF_CHUNK_INCLUSION_PROOF_DEPTH
    ((bytes.drop 5).take (PROOF_CHUNK_INCLUSION_PROOF_DEPTH * 32))
  let chunk := bytes.drop fixedRegion
  if chunk.length > MAX_PROOF_CHUNK_SIZE then .error .length
  return ⟨index, chunk, chunkInclusionProof⟩

/- ## AggregatePiece: [offset: 4][offset: 4][signed header list?][chunk]. The
`signed_header` list holds one variable-size element, so its own bytes are a
list encoding: the element's 4-byte offset (value 4) followed by the header.
An empty list contributes no bytes. -/

/-- The `signed_header` list bytes: one variable-size element needs its own
4-byte offset (the element data starts right after that slot), followed by
the header; an empty list contributes no bytes. -/
def encodeAggregatePieceHeaderList :
    AggregatePiece → Except SszError (List UInt8) :=
  fun piece =>
    match piece.signedHeader with
    | .none => .ok []
    | .some header =>
      match encodeSignedAggregateHeader header with
      | .error error => .error error
      | .ok headerBytes =>
        match uint32LE 4 with
        | .error error => .error error
        | .ok elementOffsetBytes => .ok (elementOffsetBytes ++ headerBytes)

def encodeAggregatePiece (piece : AggregatePiece) : Except SszError (List UInt8) := do
  let signedHeaderListBytes ← encodeAggregatePieceHeaderList piece
  let chunkBytes ← encodeProofChunk piece.chunk
  let firstOffsetBytes ← uint32LE 8
  let secondOffsetBytes ← uint32LE (8 + signedHeaderListBytes.length)
  let encoded := firstOffsetBytes ++ secondOffsetBytes ++ signedHeaderListBytes ++ chunkBytes
  if encoded.length > MAX_PIECE_LENGTH then .error .length
  return encoded

def decodeAggregatePiece (bytes : List UInt8) : Except SszError AggregatePiece := do
  if bytes.length > MAX_PIECE_LENGTH then .error .length
  if bytes.length < 8 then .error .truncated
  let firstOffset ← uint32LEAt bytes 0
  let secondOffset ← uint32LEAt bytes 4
  if firstOffset != 8 then .error .offset
  if secondOffset < firstOffset || secondOffset > bytes.length then .error .offset
  let signedHeaderListBytes := (bytes.drop 8).take (secondOffset - 8)
  let signedHeader ←
    if signedHeaderListBytes.isEmpty then .ok .none
    else
      let elementOffset ← uint32LEAt signedHeaderListBytes 0
      if elementOffset != 4 then .error .offset
      let headerBytes := signedHeaderListBytes.drop 4
      match decodeSignedAggregateHeader headerBytes with
      | .ok header => .ok (.some header)
      | .error error => .error error
  let chunk ← decodeProofChunk (bytes.drop secondOffset)
  return ⟨signedHeader, chunk⟩

end Libp2pAsm.Woof
