import Libp2pAsm.X64.Woof.ObjectDecoding.Return
import Libp2pAsm.X64.Woof.ObjectDecoding.Model

namespace Libp2pAsm.X64.Woof.ObjectDecoding
open Libp2pAsm.Waggle.Objects (Projection)

def resultMask : Except Nat Projection → Nat
  | .error _ => 0
  | .ok p => presence p

def resultConsumed (C : List UInt8) : Except Nat Projection → BitVec 64
  | .error _ => 0#64
  | .ok _ => qwordAt C 11

def ResultRegisters (C : List UInt8) (result : Except Nat Projection) (s : MachineData) : Prop :=
  s.regs.rax.toBitVec = BitVec.ofNat 64 (code result) ∧
    s.regs.r10.toBitVec = BitVec.ofNat 64 (resultMask result) ∧
    s.regs.r11.toBitVec = resultConsumed C result

theorem results_write (C : List UInt8) (result : Except Nat Projection) (s : MachineData)
    (hr : ResultRegisters C result s) :
    writeResults C s.regs.rax.toBitVec s.regs.r10.toBitVec s.regs.r11.toBitVec =
      resultContext C result := by
  unfold writeResults
  rw [hr.1, hr.2.1, hr.2.2]
  cases result <;> rfl

end Libp2pAsm.X64.Woof.ObjectDecoding
