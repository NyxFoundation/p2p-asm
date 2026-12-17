import Libp2pAsm.Waggle.Outbox

namespace Libp2pAsm.Waggle
open Libp2pAsm.Woof

private def pushChunk (n : Node) (id : AggregateID) (index : Nat) : Node := Id.run do
  let some a := n.find id | return n
  let sent := a.peers.filter fun p => p.sent.contains index
  let queued := n.pending.filter fun o => o.message.id == id && o.kind == .push && o.index == some index
  let budget := n.config.pushPeers - (sent.length + queued.length)
  let peers := (peersSubscribedTo n.membership a.topic).filter fun peer =>
    !(a.view peer).known.contains index && !queuedChunk n peer id index &&
    (a.view peer).sent.length + ((pendingFor n peer id).filter (·.message.piece.isSome)).length <
      n.config.maxPushChunksPerPeer
  let peers := peers.mergeSort fun p q => (pendingFor n p id).length ≤ (pendingFor n q id).length
  return (peers.take budget).foldl (fun node peer =>
    match node.find id with | some state => queue node state peer .push (some index) | none => node) n

private def requestIndex (n : Node) (id : AggregateID) (index : Nat) : Node := Id.run do
  let some a := n.find id | return n
  if a.held.contains index || a.requests.any (·.index == index) then return n
  let peers := (peersSubscribedTo n.membership a.topic).filter fun peer =>
    (a.view peer).announced.contains index &&
      (a.requests.filter (·.peer == peer)).length < n.config.maxRequestsPerPeer
  let previous := (a.retryPeer.find? (·.1 == index)).map (·.2)
  let preferred := peers.filter fun p => some p != previous
  let some peer := (if preferred.isEmpty then peers else preferred).head? | return n
  return queue n a peer .request (some index)

private def requestMissing (n : Node) (a : AggregateState) : Node :=
  let rarity := fun index => (a.peers.filter (fun p => p.announced.contains index)).length
  let candidates := (List.range TOTAL_PROOF_CHUNKS).filter fun i =>
    !a.held.contains i && rarity i > 0
  let candidates := candidates.mergeSort fun i j => rarity i ≤ rarity j
  candidates.foldl (fun node i => requestIndex node a.id i) n

def scheduleAggregate (n : Node) (id : AggregateID) : Node := Id.run do
  let some a := n.find id | return n
  if a.invalid then return n
  let push := a.originator || (a.firstChunkAt.any fun first => n.nowUs < first+n.config.pushPhaseUs)
  let n := if push then a.held.foldl (fun node i => pushChunk node id i) n else n
  let some a := n.find id | return n
  let n := if !a.held.isEmpty && n.nowUs ≥ a.changedAt+n.config.announceIntervalUs then
    (peersSubscribedTo n.membership a.topic).foldl (fun node peer =>
      if (a.view peer).lastTold == a.held ||
          (pendingFor node peer id).any (fun out => out.message.metadata.isSome) then node
      else queue node a peer .announce) n else n
  let some a := n.find id | return n
  if a.processed || n.nowUs < a.startedAt+n.config.requestDelayUs then return n
  return requestMissing n a

def serveRequests (n : Node) (a : AggregateState) (peer : PeerId) (indices : List Nat) : Node :=
  indices.foldl (fun node index =>
    let pending := (pendingFor node peer a.id).filter (·.kind == .serve)
    if pending.length ≥ n.config.maxRequestsPerPeer || a.invalid ||
        !a.held.contains index || (a.view peer).sent.contains index ||
        queuedChunk node peer a.id index then node
    else match node.find a.id with
      | some state => queue node state peer .serve (some index)
      | none => node) n

def schedule (n : Node) : Node :=
  n.tracked.foldl (fun node a => scheduleAggregate node a.id) n

private def expireRequests (now : Nat) (a : AggregateState) : AggregateState :=
  let expired := a.requests.filter fun r => r.deadline.any (now ≥ ·)
  let retry := expired.foldl (fun rows r =>
    (r.index, r.peer) :: rows.filter (·.1 != r.index)) a.retryPeer
  {a with requests := a.requests.filter (fun r => !r.deadline.any (now ≥ ·)), retryPeer := retry}

def advance (n : Node) (nowUs : Nat) : Except Error Node := do
  if nowUs < n.nowUs || nowUs ≥ 2^64 then throw .clock
  let tracked := (n.tracked.filter (fun a => nowUs ≤ expiresAt n.config a.id)).map (expireRequests nowUs)
  let n := {n with nowUs, tracked}
  let pending := n.pending.filter fun out =>
    (n.find out.message.id).any fun a => !a.invalid &&
      (out.kind != .request || !out.index.any a.held.contains)
  return schedule {n with pending}

end Libp2pAsm.Waggle
