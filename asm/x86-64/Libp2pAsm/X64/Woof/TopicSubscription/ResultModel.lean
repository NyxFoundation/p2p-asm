import Libp2pAsm.X64.Woof.TopicSubscription.Return
import Libp2pAsm.X64.Woof.TopicSubscription.Model

namespace Libp2pAsm.X64.Woof.TopicSubscription

open Libp2pAsm.Waggle.Subscription (Span)

def resultOffset : Except Nat Span → Nat
  | .error _ => 0
  | .ok span => span.offset

def resultLength : Except Nat Span → Nat
  | .error _ => 0
  | .ok span => span.length

def ResultRegisters (result : Except Nat Span) (s : MachineData) : Prop :=
  s.regs.rax.toBitVec = BitVec.ofNat 64 (code result) ∧
    s.regs.r10.toBitVec = BitVec.ofNat 64 (resultOffset result) ∧
    s.regs.r11.toBitVec = BitVec.ofNat 64 (resultLength result)

theorem results_write (C : List UInt8) (result : Except Nat Span) (s : MachineData)
    (hr : ResultRegisters result s) :
    writeResults C s.regs.rax.toBitVec s.regs.r10.toBitVec s.regs.r11.toBitVec =
      resultContext C result := by
  unfold writeResults
  rw [hr.1, hr.2.1, hr.2.2]
  cases result <;> rfl

end Libp2pAsm.X64.Woof.TopicSubscription
