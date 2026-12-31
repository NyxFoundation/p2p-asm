import Libp2pAsm.X64.Woof.TopicSubscription.Program
import Libp2pAsm.Waggle.SubscriptionSpec
import Libp2pAsm.X64.Common.Machine.Qwords

namespace Libp2pAsm.X64.Woof.TopicSubscription

open Libp2pAsm.Waggle.Subscription (Span Cursor)

def headerWord (context : List UInt8) : BitVec 64 :=
  zeroSlots.foldl (fun acc j => acc ||| qwordAt context j) (qwordAt context 0 ^^^ 1#64)

def separated (a size b length : Nat) : Bool :=
  decide (size = 0 ∨ length = 0 ∨ a + size ≤ b ∨ b + length ≤ a)

def geometryValid (context : List UInt8) : Bool :=
  let input := (qwordAt context 10).toNat
  let length := (qwordAt context 11).toNat
  let output := (qwordAt context 12).toNat
  let scratch := (qwordAt context 2).toNat
  decide (input + length < 2 ^ 64) &&
    (qwordAt context 12 &&& 7#64 == 0#64) && decide (output + 16 < 2 ^ 64) &&
    (qwordAt context 2 &&& 7#64 == 0#64) && decide (scratch + 816 < 2 ^ 64) &&
    separated input length output 16 && separated input length scratch 816 &&
    separated output 16 scratch 816

def guardStatus (context : List UInt8) : Nat :=
  if headerWord context != 0#64 then 2
  else if 2147483647 < (qwordAt context 11).toNat then 1
  else if (qwordAt context 13).toNat < 16 then 5
  else if (qwordAt context 3).toNat < 816 then 5
  else if !geometryValid context then 4
  else 0

/-- ABI validation precedes all input and scratch accesses. -/
def compute (context input : List UInt8) : Except Nat Span :=
  if guardStatus context ≠ 0 then .error (guardStatus context)
  else (Libp2pAsm.Waggle.Subscription.decode input).mapError (·.status)

def code : Except Nat Span → Nat
  | .error status => status
  | .ok _ => 0

def resultContext (context : List UInt8) (result : Except Nat Span) : List UInt8 :=
  let (offset, length) := match result with
    | .error _ => (0, 0)
    | .ok span => (span.offset, span.length)
  setQword (setQword (setQword context 10 (.ofNat 64 (code result))) 11
    (.ofNat 64 offset)) 12 (.ofNat 64 length)

def outputSpan (output : List UInt8) (span : Span) : List UInt8 :=
  setQword (setQword output 0 (.ofNat 64 span.offset)) 1 (.ofNat 64 span.length)

/-- Active group numbers occupy a stack; popped slots are unconstrained. -/
def StackMatches (scratch : List UInt8) (groups : List Nat) : Prop :=
  groups.length ≤ 100 ∧ ∀ (index : Nat) (hi : index < groups.length),
    qwordAt scratch index = BitVec.ofNat 64 (groups.reverse[index]'(by simpa using hi))

def TopicMatches (scratch : List UInt8) (topic : Option Span) : Prop :=
  match topic with
  | none => qwordAt scratch 100 = BitVec.ofInt 64 (-1)
  | some span => qwordAt scratch 100 = BitVec.ofNat 64 span.offset ∧
    qwordAt scratch 101 = BitVec.ofNat 64 span.length

theorem outputSpan_length {output : List UInt8} (ho : output.length = 16) (span : Span) :
    (outputSpan output span).length = 16 := by
  unfold outputSpan
  rw [length_setQword _ (by rw [length_setQword _ (by omega)]; omega),
    length_setQword _ (by omega), ho]

theorem outputSpan_values {output : List UInt8} (ho : output.length = 16) (span : Span) :
    qwordAt (outputSpan output span) 0 = BitVec.ofNat 64 span.offset ∧
    qwordAt (outputSpan output span) 1 = BitVec.ofNat 64 span.length := by
  have hf : (setQword output 0 (BitVec.ofNat 64 span.offset)).length = 16 := by
    rw [length_setQword _ (by omega), ho]
  constructor
  · rw [outputSpan, qwordAt_setQword_ne _ (by omega) (by omega),
      qwordAt_setQword_self _ (by omega)]
  · rw [outputSpan, qwordAt_setQword_self _ (by omega)]

end Libp2pAsm.X64.Woof.TopicSubscription
