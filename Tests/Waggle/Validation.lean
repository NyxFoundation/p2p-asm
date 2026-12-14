import Tests.Waggle.Fixtures

namespace Tests.Waggle.Validation
open Libp2pAsm.Waggle Libp2pAsm.Woof Tests.Waggle.Fixtures

private def firstHeader : Bool := Id.run do
  let some n := joined | return false
  let some (empty, missing) := send n 1 (pieceMessage 0 false) | return false
  let bad := {piece 0 with chunk := { (piece 0).chunk with branch := List.replicate 6 zeroRoot }}
  let some (rejected, verdict) := send n 1 ⟨aggregateId, none, some bad⟩ | return false
  let some (a, accepted) := send n 1 (pieceMessage 0) | return false
  let some (duplicate, repeated) := send a 1 (pieceMessage 0) | return false
  let some (_, otherPeer) := send a 2 (pieceMessage 0 false) | return false
  return missing == .ignore && empty.tracked.isEmpty && verdict == .reject &&
    rejected.tracked.isEmpty && accepted == .accept && repeated == .reject &&
    duplicate == a && otherPeer == .accept && a.tracked.length == 1

private def winner : Bool := Id.run do
  let some n := joined | return false
  let alternative := {aggregateId with headerRoot := zeroRoot}
  let some (a, _) := send n 1 ⟨alternative, none, none⟩ | return false
  let some (b, _) := send a 1 ⟨aggregateId, none, none⟩ | return false
  let some (c, _) := send b 2 ⟨alternative, none, none⟩ | return false
  let some (d, accepted) := send c 1 (pieceMessage 0) | return false
  let some (e, ignored) := send d 2 ⟨alternative, none, none⟩ | return false
  return a.tracked.length == 1 && b.tracked.length == 1 && c.tracked.length == 2 &&
    d.tracked.length == 1 && accepted == .accept && ignored == .ignore && e == d

private def metadataChecks : Bool := Id.run do
  let some n := joined | return false
  let some (a, ok) := send n 1 ⟨aggregateId, some ⟨mask [0,1], mask []⟩, none⟩ | return false
  let some (b, backwards) := send a 1 ⟨aggregateId, some ⟨mask [1], mask []⟩, none⟩ | return false
  let some (c, contradiction) := send a 1 ⟨aggregateId, some ⟨mask [0,1], mask [0]⟩, none⟩ | return false
  let some (d, valid) := send n 1 (pieceMessage 0) | return false
  let some (e, requestOwn) := send d 1 ⟨aggregateId, some ⟨mask [], mask [0]⟩, none⟩ | return false
  return ok == .accept && backwards == .reject && contradiction == .reject &&
    b == a && c == a && valid == .accept && requestOwn == .reject && e == d

private def limitsAndWindow : Bool := Id.run do
  let some n := joined [1] {maxTracked := 1} | return false
  let some (a, _) := send n 1 ⟨aggregateId, none, none⟩ | return false
  let other := {aggregateId with aggregatorIndex := 8}
  let some (same, ineligible) := send a 1 ⟨other, none, none⟩ | return false
  let future := {aggregateId with slot := 1}
  return ineligible == .reject && same == a &&
    !idInWindow {} 11499999 future && idInWindow {} 11500000 future &&
    idInWindow {} 36500000 aggregateId && !idInWindow {} 36500001 aggregateId &&
    (advance a 36500001).toOption.any (fun node => node.tracked.isEmpty) &&
    (advance {a with nowUs := 1} 0).toOption.isNone

private def headerChecks : Bool := Id.run do
  let base := header.message
  let changed := [
    {header with signature := List.replicate XMSS_SIGNATURE_SIZE 0},
    {header with message := {base with aggregate := {base.aggregate with
      aggregationBits := [false, false]}}},
    {header with message := {base with aggregate := {base.aggregate with
      committeeBits := List.replicate 16 false}}},
    {header with message := {base with aggregate := {base.aggregate with
      aggregationBits := [true]}}},
    {header with message := {base with aggregate := {base.aggregate with
      data := {base.aggregate.data with index := 2}}}},
    {header with message := {base with aggregate := {base.aggregate with
      data := {base.aggregate.data with targetEpoch := 1}}}}]
  return changed.all fun h =>
    match aggregateIDOf h.message with
    | .error _ => true
    | .ok id => (validateHeader consensus {} id h).toOption.isNone

def run : IO Unit := do
  check "should keep a header only with a valid chunk and reject per-sender duplicates" firstHeader
  check "should bound each sender's competing roots and retain the first validated header" winner
  check "should reject shrinking have and contradictory requests transactionally" metadataChecks
  check "should apply clock slack at the end of the inclusion slot" limitsAndWindow
  check "should enforce consensus header predicates before keeping its chunk" headerChecks

end Tests.Waggle.Validation
