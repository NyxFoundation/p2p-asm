import Libp2pAsm.Waggle.State

namespace Libp2pAsm.Waggle
open Libp2pAsm.Woof

def pendingFor (n : Node) (peer : PeerId) (id : AggregateID) : List Outgoing :=
  n.pending.filter fun out => out.peer == peer && out.message.id == id

def queuedChunk (n : Node) (peer : PeerId) (id : AggregateID) (index : Nat) : Bool :=
  (pendingFor n peer id).any fun out => out.message.piece.isSome && out.index == some index

/-- A full outbox applies backpressure; scheduling retries after an acknowledgement. -/
def queue (n : Node) (a : AggregateState) (peer : PeerId) (kind : SendKind)
    (index : Option Nat := none) : Node := Id.run do
  let some a := n.find a.id | return n
  if n.pending.length ≥ n.config.maxPending || n.nextToken ≥ 2^64 then return n
  let some stream := topicStream n.membership peer a.topic | return n
  if (pendingFor n peer a.id).any (fun out => out.kind == kind && out.index == index) then return n
  let piece := if kind == .push || kind == .serve then
    index.bind fun i => (a.chunks.find? (·.index == i)).map fun c => ⟨a.header, c⟩ else none
  if (kind == .push || kind == .serve) && piece.isNone then return n
  let request := if kind == .request then index.toList else []
  let message : Message := ⟨a.id, some (metadata a request), piece⟩
  let out : Outgoing := ⟨n.nextToken, peer, stream, a.topic, message, kind, index, false⟩
  let n := {n with pending := n.pending ++ [out], nextToken := n.nextToken + 1}
  let a := a.putView (a.view peer)
  let a := if kind == .request then
    {a with requests := a.requests ++ index.toList.map (fun i => ⟨peer, i, none⟩)} else a
  return n.put a

/-- Reserve one immutable emission. Repeated calls require settle before more output. -/
def emit (n : Node) : Except Error (Node × Outgoing × List UInt8) := do
  let some out := n.pending.head? | throw .stale
  if out.reserved then throw .stale
  let some a := n.find out.message.id | throw .stale
  let view := a.view out.peer
  let piece := out.message.piece.map fun p =>
    {p with signedHeader := if view.headerKnown then none else a.header}
  let request := if out.kind == .request then out.index.toList else []
  let message : Message := ⟨a.id, some (metadata a request), piece⟩
  let .ok bytes := encodeFrame message | throw .malformed
  let out := {out with message, reserved := true}
  return ({n with pending := out :: n.pending.tail}, out, bytes)

private def commitSent (n : Node) (a : AggregateState) (out : Outgoing) : AggregateState :=
  let view := a.view out.peer
  let sent := if out.message.piece.isSome then (view.sent ++ out.index.toList).eraseDups else view.sent
  let view := {view with
    sent
    lastTold := indices (out.message.metadata.getD (metadata a)).haveBits
    headerKnown := view.headerKnown || (out.message.piece.bind (·.signedHeader)).isSome}
  let requests := a.requests.map fun r =>
    if out.kind == .request && r.peer == out.peer && some r.index == out.index then
      {r with deadline := some (n.nowUs + requestWaitUs n.config a.expectedChunkBytes)} else r
  {a.putView view with requests}

/-- The adapter confirms acceptance by the reliable stream, not a peer application ACK.
Failed acceptance releases the reservation without advancing peer knowledge or timers. -/
def settle (n : Node) (token : Nat) (success : Bool) : Except Error Node := do
  let some out := n.pending.head? | throw .stale
  if out.token != token || !out.reserved then throw .stale
  if !success then return {n with pending := {out with reserved := false} :: n.pending.tail}
  let some a := n.find out.message.id | throw .stale
  if out.kind == .request && n.nowUs + requestWaitUs n.config a.expectedChunkBytes ≥ 2^64 then throw .clock
  return ({n with pending := n.pending.tail}).put (commitSent n a out)

end Libp2pAsm.Waggle
