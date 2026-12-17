import Tests.Waggle.Fixtures

namespace Tests.Waggle.Scheduling
open Libp2pAsm.Waggle Libp2pAsm.Woof Tests.Waggle.Fixtures

private def reservations : Bool := Id.run do
  let some n := joined | return false
  let .ok n := publish consensus n header proof | return false
  let .ok (reserved, out, bytes) := emit n | return false
  let .ok failed := settle reserved out.token false | return false
  let .ok (again, out2, bytes2) := emit failed | return false
  let .ok sent := settle again out2.token true | return false
  return n.pending.length == 128 && out.message.piece.any (·.signedHeader.isSome) &&
    (emit reserved).toOption.isNone && (settle reserved (out.token+1) true).toOption.isNone &&
    failed.tracked == n.tracked && out.token == out2.token && bytes == bytes2 &&
    sent.tracked.head?.any (fun a => (a.view out.peer).headerKnown &&
      out.index.any (a.view out.peer).sent.contains) &&
    (settle sent out.token true).toOption.isNone

private def headerOnce : Bool := Id.run do
  let some n := joined | return false
  let .ok n := publish consensus n header proof | return false
  let rec run : Nat → Node → List PeerId → Bool
    | 0, node, seen => node.pending.isEmpty && seen.length == 3
    | fuel+1, node, seen =>
      if node.pending.isEmpty then seen.length == 3 else
      match emit node with
      | .error _ => false
      | .ok (reserved, out, _) =>
        let attached := out.message.piece.any (·.signedHeader.isSome)
        if attached == seen.contains out.peer then false else
        match settle reserved out.token true with
        | .error _ => false
        | .ok next => run fuel next (if attached then out.peer :: seen else seen)
  return run 128 n []

private def announcements : Bool := Id.run do
  let some n := joined | return false
  let some (a, .accept) := send n 1 (pieceMessage 3) | return false
  let some (b, .accept) := send a 1 (pieceMessage 1 false) | return false
  let .ok early := advance b 49999 | return false
  let .ok due := advance b 50000 | return false
  let some sent := drain 3 due | return false
  return a.pending.isEmpty && early.pending.isEmpty && due.pending.length == 3 &&
    due.pending.all (·.kind == .announce) && (schedule sent).pending.isEmpty &&
    sent.tracked.head?.any (fun state => state.held == [1, 3])

private def rarestAndRetry : Bool := Id.run do
  let some n := joined | return false
  let some (a, .accept) := send n 1 ⟨aggregateId, some ⟨mask [0,1], mask []⟩, none⟩ | return false
  let some (b, .accept) := send a 2 ⟨aggregateId, some ⟨mask [0], mask []⟩, none⟩ | return false
  let .ok (reserved, first, _) := emit b | return false
  let .ok sent := settle reserved first.token true | return false
  let .ok early := advance sent 762143 | return false
  let .ok expired := advance sent 762144 | return false
  return first.index == some 0 && first.peer == 1 &&
    early.tracked.head?.any (fun state => state.requests.any (fun r => r.peer == 1 && r.index == 0)) &&
    expired.pending.any (fun out => out.kind == .request && out.index == some 0 && out.peer == 2) &&
    expired.tracked.all (fun state => (state.requests.filter (·.peer == 2)).length ≤ 1)

private def rarestFirst : Bool := Id.run do
  let some n := joined [1, 2] {requestDelayUs := 100} | return false
  let some (a, .accept) := send n 1 ⟨aggregateId, some ⟨mask [0,1], mask []⟩, none⟩ | return false
  let some (b, .accept) := send a 2 ⟨aggregateId, some ⟨mask [0], mask []⟩, none⟩ | return false
  let .ok due := advance b 100 | return false
  return b.pending.isEmpty && due.pending.head?.any (fun out => out.index == some 1 && out.peer == 1) &&
    due.pending.length == 2

private def exactDeadline : Bool := Id.run do
  let some n := joined | return false
  let message : Message := ⟨aggregateId, some ⟨mask [0,1], mask []⟩, some (piece 0)⟩
  let some (n, .accept) := send n 1 message | return false
  let .ok (n, out, _) := emit n | return false
  let .ok n := settle n out.token true | return false
  return out.kind == .request && n.tracked.head?.any (fun a =>
    a.requests.any (fun request => request.index == 1 && request.deadline == some 500016))

private def serving : Bool := Id.run do
  let some n := joined | return false
  let some (a, .accept) := send n 1 (pieceMessage 0) | return false
  let some (b, .accept) := send a 1 (pieceMessage 1 false) | return false
  let request : Message := ⟨aggregateId, some ⟨mask [], mask [0,1]⟩, none⟩
  let some (c, .accept) := send b 2 request | return false
  let some (d, .accept) := send c 2 request | return false
  let some e := drain 1 d | return false
  let some (f, .accept) := send e 2 request | return false
  return c.pending.length == 1 && d.pending.length == 1 &&
    c.pending.head?.any (·.index == some 0) && f.pending.length == 1 &&
    f.pending.head?.any (·.index == some 1)

private def backpressureAndClose : Bool := Id.run do
  let some n := joined [1] {maxPending := 1, maxPushChunksPerPeer := 1} | return false
  let .ok n := publish consensus n header proof | return false
  let .ok (reserved, out, _) := emit n | return false
  let closed := closeTopicStream reserved 1 4
  let .ok sent := settle reserved out.token true | return false
  let scheduled := schedule sent
  return n.pending.length == 1 && scheduled.pending.isEmpty &&
    closed.pending.isEmpty && closed.membership.subscriptions.isEmpty &&
    (settle closed out.token true).toOption.isNone

def run : IO Unit := do
  check "should reserve output and commit peer knowledge only after successful stream acceptance" reservations
  check "should attach the header exactly once per peer after acknowledged sends" headerOnce
  check "should coalesce announcements without resetting the first dirty deadline" announcements
  check "should retry timed-out requests through another advertising peer" rarestAndRetry
  check "should request rare chunks first after the configured request delay" rarestFirst
  check "should derive the request timeout from the known chunk size" exactDeadline
  check "should cap concurrent serves and never resend an acknowledged chunk" serving
  check "should enforce outbox limits and cancel closed-stream reservations" backpressureAndClose

end Tests.Waggle.Scheduling
