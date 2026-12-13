import Std
import Libp2pAsm.Woof.Constants
import Libp2pAsm.Woof.Types
import Libp2pAsm.Woof.Snappy
import Libp2pAsm.Woof.Codec

/-! Piece framing for EIP-8529 over waggle: the `pieces` field carries one
`AggregatePiece`, SSZ-serialized and compressed with snappy block format.
The framing helpers implement the checks of the draft that need no consensus
data: the header-declared uncompressed length is verified against
`maxPieceLength` before decompressing, the stream must be consumed exactly,
and the optional strict mode applies the draft's `chunk.index` rule that the
plain wire codec defers to the application layer (Phase 3 validation). -/

namespace Libp2pAsm.Woof

/-- `max_piece_length` of the EIP-8529 draft: the largest SSZ-serialized
`AggregatePiece`, a maximal header (with its list offset) plus a maximal
chunk. 8 + 4 + 6,683 + 197 + 16,384 = 23,276. -/
def maxPieceLength : Nat :=
  8 + 4 + maxSignedAggregateHeaderSize
    + (1 + 4 + proofChunkInclusionProofDepth * 32 + maxProofChunkSize)

/-- Strict-frame failures: snappy or SSZ decode failures passed through,
oversize framing, and (strict mode) an out-of-range chunk index. -/
inductive FramingError where
  | snappy (error : SnappyError)
  | ssz (error : SszError)
  | oversize
  | chunkIndex

deriving instance BEq, DecidableEq, Repr for FramingError

/-- Wire check `chunk.index < TOTAL_PROOF_CHUNKS` (the codec leaves the
reject to the application layer; this is the Phase 3 shim). -/
def proofChunkIndexInRange (chunk : ProofChunk) : Bool :=
  chunk.index < totalProofChunks

/-- Encodes a piece and compresses it (the waggle `pieces` content). -/
def encodeAggregatePieceSnappy (piece : AggregatePiece) :
    Except SszError (List UInt8) :=
  (encodeAggregatePiece piece).map snappyEncode

/-- Decodes a waggle `pieces` value: the snappy header length is checked
against `maxPieceLength` before decompressing, then the piece is SSZ-decoded.
With `strict = true` the draft's chunk-index check is applied. -/
def decodeAggregatePieceSnappy (bytes : List UInt8) (strict : Bool) :
    Except FramingError AggregatePiece := do
  match snappyLengthPreamble bytes with
  | .error error => .error (.snappy error)
  | .ok (declared, _) =>
    if declared > maxPieceLength then .error .oversize
    else
      match snappyDecode bytes with
      | .error error => .error (.snappy error)
      | .ok plain =>
        match decodeAggregatePiece plain with
        | .error error => .error (.ssz error)
        | .ok piece =>
          if strict && !proofChunkIndexInRange piece.chunk then .error .chunkIndex
          else .ok piece

end Libp2pAsm.Woof
