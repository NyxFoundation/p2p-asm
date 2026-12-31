import Libp2pAsm.X64.Woof.ObjectDecoding.FieldSelect
import Libp2pAsm.X64.Woof.ObjectDecoding.Scratch

namespace Libp2pAsm.X64.Woof.ObjectDecoding
open Kraken (WellFormedLayout)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def fieldStored (s : MachineData) (base : BitVec 64) (f : StatusFlags) (m : Mem 64) : MachineData :=
  { s with
    regs := { s.regs with rcx := ⟨base⟩, r11 := ⟨s.regs.rsi.toBitVec - base⟩ }
    status := f
    dmem := m }

theorem field_address (base : BitVec 64) (index displacement : Nat) :
    base + BitVec.ofNat 64 (2 * index) * 8#64 + BitVec.ofNat 64 (8 * displacement) =
      base + BitVec.ofNat 64 (8 * (displacement + 2 * index)) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_mul, ← BitVec.ofNat_add]
  congr 1
  congr 1
  omega

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

theorem field_store (s : MachineData) (C S : List UInt8) (p q : BitVec 64) (R : Mem 64 → Prop)
    (index : Nat) (hi : index < 3) (hC : C.length = 256) (hS : S.length = 848)
    (hdi : s.regs.rdi.toBitVec = p) (h8 : s.regs.r8.toBitVec = q)
    (h10 : s.regs.r10.toBitVec = BitVec.ofNat 64 (2 * index))
    (hm : s.dmem =⋆ Eq (C.At p) ⋆ (Eq (S.At q) ⋆ R)) :
    Eventually (step1 exe)
      (fun st => ∃ f m, st = ⟨fieldStored s (qwordAt C 10) f m, (exe).addrOf 177⟩ ∧
        (m =⋆ Eq (C.At p) ⋆
          (Eq ((setQword (setQword S (100 + 2 * index) (s.regs.rsi.toBitVec - qwordAt C 10))
            (101 + 2 * index) s.regs.rax.toBitVec).At q) ⋆ R)))
      ⟨s, (exe).addrOf 172⟩ := by
  refine load_step 10 rfl hm (by omega) (by omega) ?_ ?_
  · change s.regs.rdi.toBitVec + 80#64 = p + 80#64; rw [hdi]
  refine move_step rfl rfl ?_
  refine sub_step rfl rfl ?_
  intro f
  refine store_index_step (100 + 2 * index) rfl (swap hm) (by omega) (by omega) ?_ rfl ?_
  · simp only [Reg64s.get64, Reg64s.set64, h8, h10]
    exact field_address q index 100
  intro m1 hm1
  dsimp only [Reg64s.get64, Reg64s.set64] at hm1
  have hS1 : (setQword S (100 + 2 * index) (s.regs.rsi.toBitVec - qwordAt C 10)).length = 848 := by
    rw [length_setQword _ (by omega), hS]
  refine store_index_step (101 + 2 * index) rfl hm1 (by rw [hS1]; omega)
    (by rw [hS1]; omega) ?_ rfl ?_
  · simp only [Reg64s.get64, Reg64s.set64, h8, h10]
    exact field_address q index 101
  intro m2 hm2
  exact Eventually.done _ ⟨f, m2, rfl, swap hm2⟩

end
end Libp2pAsm.X64.Woof.ObjectDecoding
