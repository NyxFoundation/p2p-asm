import Libp2pAsm.Waggle.Dissemination
import Libp2pAsm.Woof.Accepts

namespace Libp2pAsm.Waggle
open Libp2pAsm.Woof

private def addPiece (now : Nat) (a : AggregateState) (peer : PeerId)
    (header : SignedAggregateHeader) (piece : AggregatePiece) : AggregateState :=
  let view := a.view peer
  let view := {view with
    received := (view.received ++ [piece.chunk.index]).eraseDups
    headerKnown := true}
  let fresh := !a.held.contains piece.chunk.index
  let dirty := a.peers.any (fun p => p.lastTold != a.held)
  {a.putView view with
    header := some header
    chunks := if fresh then a.chunks ++ [piece.chunk] else a.chunks
    firstChunkAt := a.firstChunkAt.or (some now)
    changedAt := if fresh && !dirty then now else a.changedAt
    requests := a.requests.filter (·.index != piece.chunk.index)
    retryPeer := a.retryPeer.filter (·.1 != piece.chunk.index)}

private def addMetadata (a : AggregateState) (peer : PeerId) (m : ProofChunkMetadata) : AggregateState :=
  let view := a.view peer
  let advertised := indices m.haveBits
  a.putView {view with announced := advertised, headerKnown := view.headerKnown || !advertised.isEmpty}

/-- Keep only the latest uncommitted root per peer and producer, without evicting
another peer's candidate. A validated header wins the producer's whole slot. -/
private def retainCandidate (n : Node) (a : AggregateState) (peer : PeerId) : Node :=
  let tracked := n.tracked.filterMap fun old =>
    if old.id == a.id then none
    else if !sameProducer old.id a.id then some old
    else if a.header.isSome then none
    else
      let old := {old with
        peers := old.peers.filter (·.peer != peer)
        requests := old.requests.filter (·.peer != peer)}
      if old.header.isNone && old.peers.isEmpty then none else some old
  {n with tracked := a :: tracked}

def pruneOutbox (n : Node) : Node :=
  {n with pending := n.pending.filter fun out =>
    (n.find out.message.id).any fun a =>
      !a.invalid && a.peers.any (·.peer == out.peer) &&
      topicStream n.membership out.peer a.topic == some out.stream &&
      (out.kind != .request || !out.index.any a.held.contains)}

def complete (consensus : Consensus) (a : AggregateState) : AggregateState := Id.run do
  if a.processed || a.invalid || a.chunks.length != TOTAL_PROOF_CHUNKS then return a
  let some header := a.header | return a
  let chunks := (List.range TOTAL_PROOF_CHUNKS).map fun i =>
    (a.chunks.find? (·.index == i)).map (·.chunk) |>.getD []
  let valid := reconstructedProofValid chunks header.message.proofChunksRoot &&
    consensus.proofValid header chunks.flatten
  return {a with processed := valid, invalid := !valid, requests := []}

private def acceptMessage (consensus : Consensus) (n : Node) (peer : PeerId)
    (topic : TopicID) (message : Message) : Except Verdict Node := do
  validateID consensus n topic message.id
  let a := (n.find message.id).getD
    {id := message.id, topic, startedAt := n.nowUs, changedAt := n.nowUs}
  let a := a.putView (a.view peer)
  let a ← match message.piece with
    | none => pure a
    | some piece => do
      let header ← validatePiece consensus n.config a peer piece
      pure (addPiece n.nowUs a peer header piece)
  let a ← match message.metadata with
    | none => pure a
    | some m => do
      validateMetadata (a.view peer) m
      pure (addMetadata a peer m)
  let a := complete consensus a
  let n := retainCandidate n a peer
  if n.tracked.length > n.config.maxTracked then throw .ignore
  let n := pruneOutbox n
  let requested := message.metadata.map (fun m => indices m.requestBits) |>.getD []
  return schedule (serveRequests n a peer requested)

/-- Failure is transactional: even a valid attached chunk is discarded when its
metadata is rejected. The EIP permits this stricter choice. -/
def receiveFrame (consensus : Consensus) (n : Node) (peer : PeerId)
    (stream : StreamId) (bytes : List UInt8) : Node × Verdict :=
  match streamTopic n.membership peer stream with
  | none => (n, .ignore)
  | some topic =>
    match decodeFrame bytes with
    | .error _ => (n, .reject)
    | .ok message => match acceptMessage consensus n peer topic message with
      | .error verdict => (n, verdict)
      | .ok next => (next, .accept)

end Libp2pAsm.Waggle
