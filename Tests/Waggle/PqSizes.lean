import Tests.Waggle.Fixtures

namespace Tests.Waggle.PqSizes
open Libp2pAsm.Waggle Libp2pAsm.Woof Tests.Waggle.Fixtures

private def largestHeader : SignedAggregateHeader :=
  { header with message := { header.message with aggregate :=
      { header.message.aggregate with aggregationBits := List.replicate 32768 true } } }

private def largestPiece : AggregatePiece :=
  { signedHeader := some largestHeader
    chunk := { (piece 0).chunk with chunk := List.replicate 16384 42 } }

private def sizeError : Except FramingError α → Bool
  | .error .size => true
  | _ => false

private def maximumRoundtrip : Bool := Id.run do
  let .ok signed := encodeSignedAggregateHeader largestHeader | return false
  let .ok piece := encodeAggregatePiece largestPiece | return false
  let .ok frame := encodeFrame ⟨aggregateId, none, some largestPiece⟩ | return false
  return XMSS_SIGNATURE_SIZE == 2264 && MAX_SIGNED_AGGREGATE_HEADER_SIZE == 6543 &&
    MAX_PIECE_LENGTH == 23136 && maxMessageLength == 28048 &&
    signed.length == 6543 && piece.length == 23136 && frame.length ≤ 28048 &&
    (decodeSignedAggregateHeader signed).toOption == some largestHeader &&
    (decodeAggregatePiece piece).toOption == some largestPiece &&
    (decodeFrame frame).toOption == some ⟨aggregateId, none, some largestPiece⟩

private def rejectsOversized : Bool :=
  let overBits := { largestHeader with message := { largestHeader.message with aggregate :=
    { largestHeader.message.aggregate with aggregationBits := List.replicate 32769 true } } }
  let overChunk := { largestPiece with chunk :=
    { largestPiece.chunk with chunk := List.replicate 16385 42 } }
  (encodeSignedAggregateHeader overBits).toOption.isNone &&
  (encodeAggregatePiece overChunk).toOption.isNone &&
  (decodeSignedAggregateHeader (List.replicate 6544 0)).toOption.isNone &&
  (decodeAggregatePiece (List.replicate 23137 0)).toOption.isNone &&
  sizeError (decodePieceSnappy (putVarint 23137 [])) &&
  sizeError (decodeFrame (List.replicate 28049 0))

private def rejectsLegacy : Bool := Id.run do
  let .ok message := encodeAggregateHeader header.message | return false
  let .ok offset := uint32LE 2408 | return false
  let oldWire := offset ++ List.replicate 2404 42 ++ message
  return (encodeSignedAggregateHeader {header with signature := List.replicate 2404 42}).toOption.isNone &&
    (decodeSignedAggregateHeader oldWire).toOption.isNone

def run : IO Unit := do
  check "should roundtrip the largest header, piece and frame for pq-devnet-5" maximumRoundtrip
  check "should reject sizes above the pq-devnet-5 limits before decompression" rejectsOversized
  check "should reject the legacy 2404-byte signature and SSZ offset" rejectsLegacy

end Tests.Waggle.PqSizes
