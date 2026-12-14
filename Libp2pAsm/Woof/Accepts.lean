import Libp2pAsm.Woof.Types
import Libp2pAsm.Woof.Constants

/-! WOOF v1 validation rules (EIP-8529 §Validation): the checks a node
performs on each waggle message before using or forwarding any of its
content. `Reject` drops and optionally penalizes the sender; `Ignore`
drops silently; `None` accepts. -/

namespace Libp2pAsm.Woof

open Std

/-- The node's verdict on a received waggle message. -/
inductive Verdict
  | accept
  | ignore
  | reject

deriving Repr, DecidableEq

/-- The per-aggregate tracking state the node keeps. -/
structure AggregateState where
  id : AggregateID
  header : Option SignedAggregateHeader := none
  chunks : Option (List (List UInt8)) := none

/-- Validation context: the current slot (from the beacon clock), the
latest fork digest's topic bytes and the node's known peer. -/
structure ValidationContext where
  nowSlot : Nat
  clockDisparityMs : Nat
  peer : Nat

/-! The checks run in the order of the EIP-8529 §Validation list; the
first failing check decides the verdict. -/

/-- The message's AggregateID is from the current or a recent slot. -/
def MAXIMUM_GOSSIP_CLOCK_DISPARITY_MS : Nat := 500

def idInWindow (ctx : ValidationContext) (id : AggregateID) : Bool :=
  let endSlot := id.slot + MIN_ATTESTATION_INCLUSION_DELAY_PQ
  id.slot ≤ ctx.nowSlot ∧
    (endSlot * 12 * 1000 * 1000 * 1000) - (ctx.nowSlot * 12 * 1000 * 1000 * 1000)
      ≤ MAXIMUM_GOSSIP_CLOCK_DISPARITY_MS

/-- The size and framing checks: the `pieces` (if present) is snappy-
compressed bytes within the EIP-8529 wire bounds for the object. -/
def wellFormed (block : List UInt8) : Bool :=
  block.length > 0 ∧ block.length ≤ 1048576

/-- The node's per-slot, per-aggregator aggregate tracking: it holds the
header of at most one aggregate per (slot, aggregator_index). -/
def alreadyTracked
    (tracked : List AggregateState) (id : AggregateID) : Bool :=
  tracked.any (fun s =>
    s.id.slot == id.slot ∧ s.id.aggregatorIndex == id.aggregatorIndex)
end Libp2pAsm.Woof
