import Tests.Waggle.Fixtures

namespace Tests.Waggle.Framing
open Libp2pAsm.Waggle Libp2pAsm.Woof Tests.Waggle.Fixtures

private def rawFrame (object metadata pieces : List UInt8) : List UInt8 :=
  let body := encodeObjectPieces ⟨object, some metadata, some pieces⟩
  putVarint body.length [] ++ body

private def malformed : Bool := Id.run do
  let .ok object := encodeAggregateID aggregateId | return false
  let .ok wireMetadata := encodeProofChunkMetadata ⟨mask [], mask []⟩ | return false
  let .ok frame := encodeFrame (pieceMessage 0) | return false
  let tooLong := List.replicate (maxMessageLength+1) (0 : UInt8)
  let wrongObject := rawFrame (object.drop 1) wireMetadata [0]
  let wrongMetadata := rawFrame object (wireMetadata.drop 1) [0]
  let excessiveLength := rawFrame object wireMetadata (putVarint (MAX_PIECE_LENGTH+1) [])
  let compressedBound := rawFrame object wireMetadata (0 :: List.replicate 33 0)
  return [tooLong, wrongObject, wrongMetadata, excessiveLength, compressedBound,
    frame ++ [0], frame.take (frame.length-1)].all (fun bytes => (decodeFrame bytes).toOption.isNone)

private def snappyVectors : Bool :=
  let a : UInt8 := 97
  (snappyDecode 10 [1,240,0,a]).toOption == some [a] &&
  (snappyDecode 10 [5,0,a,1,1]).toOption == some (List.replicate 5 a) &&
  (snappyDecode 10 [4,0,a,10,1,0]).toOption == some (List.replicate 4 a) &&
  (snappyDecode 10 [4,0,a,11,1,0,0,0]).toOption == some (List.replicate 4 a) &&
  (snappyDecode 10 [4,0,a,10,0,0]).toOption.isNone &&
  (snappyDecode 10 [1,0,a,10,1,0]).toOption.isNone &&
  (snappyDecode 10 [128,128,128,128,16]).toOption.isNone

private def roundtrips : Bool :=
  [0,1,60,61,255,256,MAX_PIECE_LENGTH].all fun length =>
    let bytes := (List.range length).map (fun i => UInt8.ofNat (i%256))
    ((snappyEncode bytes).bind (snappyDecode MAX_PIECE_LENGTH)).toOption == some bytes

private def receiveAll (c : Consensus) : Option Node := do
  let n ← joined
  (List.range TOTAL_PROOF_CHUNKS).foldlM (fun node i => do
    let wire ← (encodeFrame (pieceMessage i (i == 0))).toOption
    let (next, verdict) := receiveFrame c node 1 4 wire
    if verdict != .accept then none else some next) n

private def completion : Bool :=
  let valid := receiveAll consensus
  let invalid := receiveAll {consensus with proofValid := fun _ _ => false}
  valid.any (fun n => n.tracked.head?.any (fun a => a.processed && !a.invalid && a.held.length == 64)) &&
  invalid.any (fun n => n.pending.isEmpty && n.tracked.head?.any
    (fun a => !a.processed && a.invalid && a.requests.isEmpty))

private def caps : Bool := Id.run do
  let cfg : Config := {maxPeers := 1, maxStreams := 1, maxTracked := 1}
  let some n := joined [1] cfg | return false
  let some (tracked, .accept) := send n 1 ⟨aggregateId, none, none⟩ | return false
  let another := {aggregateId with slot := 1}
  let current := {tracked with nowUs := 12000000}
  let some (unchanged, ignored) := send current 1 ⟨another, none, none⟩ | return false
  return (connectPeer n 2).toOption.isNone &&
    (subscribeStream n 1 8 [1]).toOption.isNone &&
    ignored == .ignore && unchanged == current &&
    (initNode {slotUs := 0}).toOption.isNone

def run : IO Unit := do
  check "should reject malformed framing and both compressed-size bounds" malformed
  check "should decode all Snappy copy forms and reject invalid windows" snappyVectors
  check "should roundtrip literal-length boundaries within the piece cap" roundtrips
  check "should mark complete proofs processed and stop invalid proofs without blaming senders" completion
  check "should apply peer, stream, tracked-aggregate and configuration limits" caps
  check "should construct the fork topic and reject a digest of the wrong width"
    (forkTopic [0,0,0,0] == some topic && (forkTopic [0]).isNone)

end Tests.Waggle.Framing
