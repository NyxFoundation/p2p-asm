import Libp2pAsm.Waggle.Receive

namespace Libp2pAsm.Waggle
open Libp2pAsm.Woof

def initNode (config : Config := {}) : Except Error Node := do
  if !config.valid then throw .malformed
  return {config}

def connectPeer (n : Node) (peer : PeerId) : Except Error Node := do
  return {n with membership := ← connect n.config n.membership peer}

def subscribeStream (n : Node) (peer : PeerId) (stream : StreamId)
    (topic : TopicID) : Except Error Node := do
  let membership ← subscribe n.config n.membership peer stream topic
  return schedule {n with membership}

def closeTopicStream (n : Node) (peer : PeerId) (stream : StreamId) : Node :=
  let topic := streamTopic n.membership peer stream
  let membership := closeStream n.membership peer stream
  let tracked := n.tracked.map fun a => if some a.topic != topic then a else
    {a with
      peers := a.peers.filter (·.peer != peer)
      requests := a.requests.filter (·.peer != peer)}
  pruneOutbox {n with membership, tracked}

def disconnectPeer (n : Node) (peer : PeerId) : Node :=
  let membership := disconnect n.membership peer
  let tracked := n.tracked.map fun a =>
    {a with
      peers := a.peers.filter (·.peer != peer)
      requests := a.requests.filter (·.peer != peer)}
  pruneOutbox {n with membership, tracked}

private def proofPieces (proof : List UInt8) : List ChunkWithProof :=
  let chunks := computeProofChunks proof
  let levels := merkleLevels (chunks.map sha256)
  (List.range TOTAL_PROOF_CHUNKS).map fun i =>
    let branch := (List.range PROOF_CHUNK_INCLUSION_PROOF_DEPTH).map fun d =>
      (levels[d]?.getD []).toArray.getD ((i / 2^d) ^^^ 1) []
    ⟨i, chunks[i]?.getD [], branch⟩

def publish (consensus : Consensus) (n : Node) (signed : SignedAggregateHeader)
    (proof : List UInt8) : Except Verdict Node := do
  if proof.length > MAX_STARK_PROOF_SIZE then throw .reject
  let .ok id := aggregateIDOf signed.message | throw .reject
  let topic := consensus.topicOfSlot id.slot
  validateID consensus n topic id
  validateHeader consensus n.config id signed
  if (n.find id).any (·.header.isSome) then throw .ignore
  if computeProofChunksRoot proof != signed.message.proofChunksRoot ||
      !consensus.proofValid signed proof then throw .reject
  let old := (n.find id).getD {id, topic, startedAt := n.nowUs}
  let a := {old with
    header := some signed
    chunks := proofPieces proof
    firstChunkAt := some n.nowUs
    changedAt := n.nowUs
    requests := []
    retryPeer := []
    originator := true
    processed := true}
  let tracked := a :: n.tracked.filter (fun other => !sameProducer other.id id)
  if tracked.length > n.config.maxTracked then throw .ignore
  return schedule (pruneOutbox {n with tracked})

end Libp2pAsm.Waggle
