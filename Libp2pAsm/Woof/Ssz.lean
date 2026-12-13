import Std
import Libp2pAsm.Woof.Types
import Libp2pAsm.Woof.Constants

/-! Lean SSZ serialization for the WOOF containers (EIP-8529).

Layout per the EIP: `AggregateID` is 48 fixed bytes; `ProofChunkMetadata`
is 16 fixed bytes; `ChunkWithProof` and `AggregatePiece` are classic
containers with uint32 little-endian absolute offsets; `SignedAggregateHeader`
sees the progressive `Attestation` of the PQ fork inside the classic
container (uint32 offset in field position, variable section appended in
field order). uint values are little-endian; bitvectors pack
least-significant bit first.

`headerRoot` names the `hash_tree_root` slot of an `AggregateHeader`. The
in-repo commitment convention is SHA-256 over the SSZ serialization
(`headerRootOf`); the proof phase swaps in the full progressive
merkleization there without touching the wire types. -/

namespace Libp2pAsm.Woof

-- Little-endian helpers ---------------------------------------------------

/-- `n` as a little-endian byte string of width `w`. -/
def leBytes (n w : Nat) : List UInt8 :=
  (List.range w).map (fun i => UInt8.ofNat (n / 2 ^ (8 * i) % 256))

/-- uint32 little-endian. -/
def word (n : Nat) : List UInt8 := leBytes n 4

/-- uint64 little-endian. -/
def le64 (n : Nat) : List UInt8 := leBytes n 8

/-- Little-endian value of width `w` at `off`. -/
def readLE (w : Nat) (bytes : List UInt8) (off : Nat) : Nat :=
  (List.range w).foldl (fun acc i =>
    match bytes[off + i]? with | some b => acc + b.toNat * 2 ^ (8 * i) | none => acc) 0

def packBits (bits : List Bool) : List UInt8 :=
  (List.range ((bits.length + 7) / 8)).map (fun b =>
    UInt8.ofNat ((List.range 8).foldl (fun acc i =>
      match bits[b * 8 + i]? with | some true => acc + 2 ^ i | _ => acc) 0))

def unpackBits (bytes : List UInt8) (n : Nat) : List Bool :=
  (List.range n).map (fun i =>
    match bytes[i / 8]? with
    | some b => (b.toNat / 2 ^ (i % 8)) % 2 == 1
    | none => false)

private def splitEveryAux (n : Nat) (xs : List UInt8) (fuel : Nat) : List (List UInt8) :=
  match fuel with
  | 0 => []
  | fuel + 1 => if xs.isEmpty then [] else xs.take n :: splitEveryAux n (xs.drop n) fuel
termination_by fuel
decreasing_by omega

/-- Split into consecutive slices of exactly `n` bytes (a short tail last). -/
def splitEvery (n : Nat) (bytes : List UInt8) : List (List UInt8) :=
  splitEveryAux n bytes (bytes.length + 1)

-- AggregateID: uint64 slot, uint64 aggregator, Bytes32 root --------------

def sszAggregateID (id : AggregateID) : List UInt8 :=
  le64 id.slot ++ le64 id.aggregatorIndex ++ id.headerRoot

def desAggregateID (bytes : List UInt8) : Option AggregateID := do
  if bytes.length != 48 then none else
  some { slot := readLE 8 bytes 0, aggregatorIndex := readLE 8 bytes 8, headerRoot := (bytes.drop 16).take 32 }

-- ProofChunkMetadata: two Bitvector[64] ----------------------------------

def sszMetadata (m : ProofChunkMetadata) : List UInt8 :=
  packBits m.haveBits ++ packBits m.requestBits

def desMetadata (bytes : List UInt8) : Option ProofChunkMetadata := do
  if bytes.length != 16 then none else
  some { haveBits := unpackBits (bytes.take 8) 64, requestBits := unpackBits (bytes.drop 8) 64 }

-- Attestation: progressive container --------------------------------------

/-- Progressive container: field 0 (`aggregationBits`) is variable and holds
a uint32 offset at its position; `data` and `committeeBits` are fixed. The
variable section leads with the bit count (uint32) — packed bitvectors do
not carry their own length, and the classic offset layout gives the count
nowhere else to live. -/
def attestationBitsOffset : Nat := 38

def sszAttestation (a : Attestation) : List UInt8 :=
  word attestationBitsOffset ++ a.data ++ packBits a.committeeBits ++
    word a.aggregationBits.length ++ packBits a.aggregationBits

def desAttestation (bytes : List UInt8) : Option Attestation := do
  if bytes.length < attestationBitsOffset + 4 then none else
  if readLE 4 bytes 0 != attestationBitsOffset then none else
  let tail := bytes.drop attestationBitsOffset
  let count := readLE 4 tail 0
  if (count + 7) / 8 > tail.length - 4 then none else
  some { aggregationBits := unpackBits (tail.drop 4 |>.take ((count + 7) / 8)) count
       , data := (bytes.drop 4).take 32
       , committeeBits := unpackBits (bytes.drop 36 |>.take 2) 16 }

-- AggregateHeader: classic container --------------------------------------

/-- Fixed section: uint64 index (8), uint32 offset (4), Bytes32 root (32). -/
def attestationOffset : Nat := 44

def sszAggregateHeader (h : AggregateHeader) : List UInt8 :=
  let inner := sszAttestation h.aggregate
  le64 h.aggregatorIndex ++ word attestationOffset ++ h.proofChunksRoot ++ inner

def desAggregateHeader (bytes : List UInt8) : Option AggregateHeader := do
  if bytes.length < 44 then none else
  if readLE 4 bytes 8 != attestationOffset then none else
  some { aggregatorIndex := readLE 8 bytes 0
       , aggregate := ← desAttestation (bytes.drop attestationOffset)
       , proofChunksRoot := (bytes.drop 12).take 32 }

-- SignedAggregateHeader ----------------------------------------------------

def headerOffset : Nat := 4 + XMSS_SIGNATURE_SIZE

def sszSignedHeader (s : SignedAggregateHeader) : List UInt8 :=
  word headerOffset ++ (s.signature.take XMSS_SIGNATURE_SIZE) ++ sszAggregateHeader s.message

def desSignedHeader (bytes : List UInt8) : Option SignedAggregateHeader := do
  if bytes.length <= headerOffset then none else
  if readLE 4 bytes 0 != headerOffset then none else
  some { message := ← desAggregateHeader (bytes.drop headerOffset)
       , signature := (bytes.drop 4).take XMSS_SIGNATURE_SIZE }

/-- Fixed section of `ProofChunk`: uint8 index (1), uint32 offset (4),
Vector[Bytes32, 6] (192); the `ByteList` chunk is appended. -/
def chunkDataOffset : Nat := 197

def sszChunk (c : ChunkWithProof) : List UInt8 :=
  [UInt8.ofNat c.index] ++ word chunkDataOffset ++ (c.branch.take 6 |>.flatMap id) ++ c.chunk

def desChunk (bytes : List UInt8) : Option ChunkWithProof := do
  if bytes.length < chunkDataOffset then none else
  if readLE 4 bytes 1 != chunkDataOffset then none else
  if bytes[0]!.toNat ≥ TOTAL_PROOF_CHUNKS then none else
  let chunk := bytes.drop chunkDataOffset
  if chunk.length > MAX_PROOF_CHUNK_SIZE then none else
  some { index := bytes[0]!.toNat, chunk := chunk, branch := splitEvery 32 ((bytes.drop 5).take 192) }

/-- Variable field order: the header list section, then the chunk section. -/
def sszPiece (p : AggregatePiece) : List UInt8 :=
  let header := (p.signedHeader |>.map sszSignedHeader).getD []
  let chunk := sszChunk p.chunk
  word 8 ++ word (8 + header.length) ++ header ++ chunk

def desPiece (bytes : List UInt8) : Option AggregatePiece := do
  if bytes.length < 8 then none else
  let headerOff := readLE 4 bytes 0
  let chunkOff := readLE 4 bytes 4
  if headerOff != 8 || chunkOff < headerOff || chunkOff > bytes.length then none else
  let chunk := ← desChunk (bytes.drop chunkOff)
  if chunkOff == headerOff then
    some { signedHeader := none, chunk := chunk }
  else
    let signed := ← desSignedHeader (bytes.drop headerOff |>.take (chunkOff - headerOff))
    some { signedHeader := some signed, chunk := chunk }

-- Commitments --------------------------------------------------------------

/-- In-repo `hash_tree_root` slot for an `AggregateHeader`: SHA-256 over the
SSZ serialization. The proof phase swaps this for the progressive
merkleization without touching the wire types. -/
def headerRootOf (sha256 : List UInt8 → List UInt8) (h : AggregateHeader) : Root :=
  sha256 (sszAggregateHeader h)

/-- AggregateID of an aggregate whose header is already committed. -/
def aggregateIDOf (sha256 : List UInt8 → List UInt8) (slot aggregator : Nat)
    (h : AggregateHeader) : AggregateID :=
  { slot := slot, aggregatorIndex := aggregator, headerRoot := headerRootOf sha256 h }

/-- AggregateID width checks: uint64 fields, 32-byte root. -/
def wellFormedID (id : AggregateID) : Bool :=
  id.slot < 2 ^ 64 && id.aggregatorIndex < 2 ^ 64 && id.headerRoot.length == 32

/-- Signed header width checks: 2404-byte signature, 32-byte root,
bounded bits. -/
def wellFormedHeader (s : SignedAggregateHeader) : Bool :=
  s.signature.length == XMSS_SIGNATURE_SIZE &&
  s.message.proofChunksRoot.length == 32 &&
  s.message.aggregate.data.length == 32 &&
  s.message.aggregate.aggregationBits.length ≤ MAX_AGGREGATION_BITS &&
  s.message.aggregate.committeeBits.length == MAX_COMMITTEES_PER_SLOT_PQ

end Libp2pAsm.Woof
