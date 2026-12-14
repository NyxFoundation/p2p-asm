import Lean
import Tests.Waggle.Transport

namespace Tests.Waggle.Loopback
open Libp2pAsm.Waggle Libp2pAsm.Woof Tests.Waggle.Fixtures

structure Trace where
  client : Bool
  nowUs : Nat
  kind : SendKind
  index : Option Nat
  frame : List UInt8

structure World where
  transport : QuicAsm.Tests.Connection.World
  client : Node
  server : Node
  trace : List Trace := []
  delivered : Nat := 0
  dropped : Nat := 0
  dropUntil : Option Nat := none
  nowUs : Nat := 0
  lossy : Bool := false

private def joinedNode (peer : PeerId) : IO Node := do
  let n ← Tests.Waggle.Transport.lift (initNode {maxPushChunksPerPeer := 1, requestDelayUs := 60000})
  let n ← Tests.Waggle.Transport.lift (connectPeer n peer)
  Tests.Waggle.Transport.lift (subscribeStream n peer Tests.Waggle.Transport.streamId topic)

private def sendOne (w : World) (client : Bool) : IO World := do
  let n := if client then w.client else w.server
  if n.pending.isEmpty then return w
  let (n, out, bytes) ← Tests.Waggle.Transport.lift (emit n)
  let transport ← Tests.Waggle.Transport.write w.transport client bytes
  let n ← Tests.Waggle.Transport.lift (settle n out.token true)
  let firstLoss := w.lossy && w.dropUntil.isNone && !client && out.kind == .request
  return {w with
    transport
    client := if client then n else w.client
    server := if client then w.server else n
    trace := w.trace ++ [⟨client, w.nowUs, out.kind, out.index, bytes⟩]
    dropUntil := if firstLoss then some (w.nowUs+650000) else w.dropUntil}

private def deliver (w : World) (client : Bool) : IO World := do
  let (transport, frames) ← Tests.Waggle.Transport.read w.transport client
  let mut n := if client then w.client else w.server
  for bytes in frames do
    let (next, verdict) := receiveFrame consensus n (if client then 2 else 1) Tests.Waggle.Transport.streamId bytes
    unless verdict == .accept do throw (IO.userError "application rejected loopback frame")
    n := next
  return {w with
    transport
    client := if client then n else w.client
    server := if client then w.server else n
    delivered := w.delivered+frames.length}

private def tick (w : World) : IO World := do
  let nowUs := w.nowUs+8000
  let client ← Tests.Waggle.Transport.lift (advance w.client nowUs)
  let server ← Tests.Waggle.Transport.lift (advance w.server nowUs)
  let w ← sendOne {w with nowUs, client, server} true
  let w ← sendOne w false
  let discard := w.dropUntil.any (nowUs < ·)
  let dropped := if discard then w.transport.toClient.length else 0
  let transport := if discard then {w.transport with toClient := []} else w.transport
  let transport ← Tests.Waggle.Transport.tick transport
  let w ← deliver {w with transport, dropped := w.dropped+dropped} true
  deliver w false

private def quiet (w : World) : Bool :=
  w.client.pending.isEmpty && w.server.pending.isEmpty &&
    w.transport.toClient.isEmpty && w.transport.toServer.isEmpty &&
    (w.client.find aggregateId).all (·.requests.isEmpty) &&
    (w.server.find aggregateId).all (·.requests.isEmpty) &&
    [w.transport.client, w.transport.server].all (fun c =>
      (c.streams.find? (·.id == Tests.Waggle.Transport.streamId)).any
        (fun e => e.send.base == e.send.queued))

private def checkResult (w : World) : IO Unit := do
  check "should process all 64 chunks through authenticated QUIC streams"
    ((w.server.find aggregateId).any fun a => a.processed && a.chunks.length == 64 && !a.invalid)
  check "should push once then announce and request the remaining chunks"
    ((w.trace.filter (·.kind == .push)).length == 1 && w.trace.any (·.kind == .announce) &&
      (w.trace.filter (·.kind == .serve)).length == 63)
  check "should deliver every emitted frame exactly once and drain application work"
    (quiet w && w.delivered == w.trace.length)
  let headers := w.trace.filter fun row =>
    ((decodeFrame row.frame).toOption.bind (·.piece) |>.bind (·.signedHeader)).isSome
  check "should attach exactly one header to the receiver's first chunk" (headers.length == 1)
  let requests := w.trace.filter (fun row => row.kind == .request && row.index == some 1)
  check "should retry the first request only when a loss window exceeds its deadline"
    (if w.lossy then w.dropped > 0 && requests.length ≥ 2 &&
        (requests.map (·.nowUs))[1]! ≥ (requests.map (·.nowUs))[0]!+500016
      else w.dropped == 0 && requests.length == 1)

def runScenario (lossy : Bool) : IO World := do
  let transport ← Tests.Waggle.Transport.subscribe (← Tests.Waggle.Transport.start)
  let client ← Tests.Waggle.Transport.lift (publish consensus (← joinedNode 2) header proof)
  let server ← joinedNode 1
  let mut world : World := {transport, client, server, lossy}
  for _ in List.range 1000 do
    world ← tick world
    if (world.server.find aggregateId).any (·.processed) && quiet world then
      checkResult world
      return world
  throw (IO.userError s!"loopback did not converge: frames={world.trace.length}, delivered={world.delivered}")

private def hex (bytes : List UInt8) : String :=
  let digits := "0123456789abcdef".toList.toArray
  String.ofList (bytes.flatMap fun b => [digits[b.toNat/16]!, digits[b.toNat%16]!])

private def traceJson (row : Trace) : Lean.Json := Lean.Json.mkObj [
  ("client", Lean.toJson row.client), ("now_us", Lean.toJson row.nowUs),
  ("kind", Lean.toJson (match row.kind with
    | .push => "push" | .announce => "announce" | .request => "request" | .serve => "serve")),
  ("index", Lean.toJson row.index), ("frame", Lean.toJson (hex row.frame))]

private def worldJson (w : World) : Lean.Json := Lean.Json.mkObj [
  ("lossy", Lean.toJson w.lossy), ("elapsed_us", Lean.toJson w.nowUs),
  ("dropped_datagrams", Lean.toJson w.dropped), ("delivered_frames", Lean.toJson w.delivered),
  ("frames", Lean.toJson (w.trace.map traceJson))]

def run (output : System.FilePath) : IO Unit := do
  let clean ← runScenario false
  let lossy ← runScenario true
  let root := Lean.Json.mkObj [
    ("proof", Lean.toJson (hex proof)), ("root", Lean.toJson (hex header.message.proofChunksRoot)),
    ("subscription", Lean.toJson (hex (← Tests.Waggle.Transport.subscription))),
    ("scenarios", Lean.toJson [worldJson clean, worldJson lossy])]
  IO.FS.writeFile output root.compress
  IO.println s!"PASS: loopback clean={clean.delivered}, lossy={lossy.delivered}, dropped={lossy.dropped}"

end Tests.Waggle.Loopback

def main (args : List String) : IO Unit := do
  match args with
  | [output] => Tests.Waggle.Loopback.run output
  | _ => throw (IO.userError "usage: waggle-loopback-tests trace.json")
