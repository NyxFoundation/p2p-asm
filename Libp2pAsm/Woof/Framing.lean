import Libp2pAsm.Woof.Snappy
import Libp2pAsm.Woof.Ssz
import Libp2pAsm.Waggle.Wire

namespace Libp2pAsm.Woof
open Libp2pAsm.Waggle

inductive FramingError where
  | malformed | size | snappy | ssz
  deriving BEq, DecidableEq, Repr

structure Message where
  id : AggregateID
  metadata : Option ProofChunkMetadata := none
  piece : Option AggregatePiece := none
  deriving BEq, DecidableEq

def maxMessageLength : Nat := maxCompressedLen MAX_PIECE_LENGTH + 1024

/-- Both Snappy bounds are checked before decompression allocates output. -/
def decodePieceSnappy (bytes : List UInt8) : Except FramingError AggregatePiece := do
  let .ok (declared, _) := snappyLengthPreamble bytes | throw .snappy
  if declared > MAX_PIECE_LENGTH || bytes.length > maxCompressedLen declared then throw .size
  let .ok plain := snappyDecode MAX_PIECE_LENGTH bytes | throw .snappy
  let .ok piece := decodeAggregatePiece plain | throw .ssz
  return piece

def decodeFrame (bytes : List UInt8) : Except FramingError Message := do
  if bytes.length > maxMessageLength then throw .size
  let .ok preamble := CodecAsm.Spec.Codec.UnsignedVarint.decode bytes | throw .malformed
  if preamble.consumed + preamble.value != bytes.length then throw .malformed
  let some wire := decodeObjectPieces (bytes.drop preamble.consumed) | throw .malformed
  let .ok id := decodeAggregateID wire.objectID | throw .ssz
  let metadata ← wire.piecesMetadata.mapM fun value =>
    (decodeProofChunkMetadata value).mapError (fun _ => FramingError.ssz)
  let piece ← wire.pieces.mapM decodePieceSnappy
  return ⟨id, metadata, piece⟩

def encodeFrame (message : Message) : Except FramingError (List UInt8) := do
  let objectID ← (encodeAggregateID message.id).mapError (fun _ => FramingError.ssz)
  let metadata ← message.metadata.mapM fun value =>
    (encodeProofChunkMetadata value).mapError (fun _ => FramingError.ssz)
  let pieces ← message.piece.mapM fun value => do
    let plain ← (encodeAggregatePiece value).mapError (fun _ => FramingError.ssz)
    (snappyEncode plain).mapError (fun _ => FramingError.snappy)
  let body := encodeObjectPieces ⟨objectID, metadata, pieces⟩
  let .ok preamble := CodecAsm.Spec.Codec.UnsignedVarint.encode body.length | throw .size
  let frame := preamble ++ body
  if frame.length > maxMessageLength then throw .size
  return frame

end Libp2pAsm.Woof
