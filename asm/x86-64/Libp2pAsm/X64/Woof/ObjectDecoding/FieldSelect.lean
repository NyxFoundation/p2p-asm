import Libp2pAsm.X64.Woof.ObjectDecoding.Payload

namespace Libp2pAsm.X64.Woof.ObjectDecoding
open Kraken (WellFormedLayout)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

theorem field_select_depth (s : MachineData) (hl : 18 ≤ s.regs.r10.toNat)
    (hu : s.regs.r10.toNat ≤ 34) :
    Eventually (step1 exe)
      (fun st => ∃ f, st.data = { s with status := f } ∧ st.pc = (exe).addrOf
        (if 18 ≤ s.regs.r10.toNat ∧ s.regs.r10.toNat ≤ 34 ∧ s.regs.r9.toBitVec = 0#64
          then 169 else 177))
      ⟨s, (exe).addrOf 167⟩ := by
  refine test_step rfl rfl ?_
  intro f hz
  refine jnz_step 177 rfl rfl hz ?_ ?_
  · intro h
    change s.regs.r9.toBitVec ≠ 0#64 at h
    exact Eventually.done _ ⟨f, rfl, by simp only [h, and_false, ↓reduceIte]⟩
  · intro h
    change s.regs.r9.toBitVec = 0#64 at h
    exact Eventually.done _ ⟨f, rfl, by simp only [hl, hu, h, and_self, ↓reduceIte]⟩

theorem field_select_upper (s : MachineData) (hl : 18 ≤ s.regs.r10.toNat) :
    Eventually (step1 exe)
      (fun st => ∃ f, st.data = { s with status := f } ∧ st.pc = (exe).addrOf
        (if 18 ≤ s.regs.r10.toNat ∧ s.regs.r10.toNat ≤ 34 ∧ s.regs.r9.toBitVec = 0#64
          then 169 else 177))
      ⟨s, (exe).addrOf 165⟩ := by
  refine cmp_const_step rfl rfl rfl ?_
  intro f hz hc
  refine ja_step 177 rfl rfl hz hc ?_ ?_
  · intro h
    change 34 < s.regs.r10.toNat at h
    exact Eventually.done _ ⟨f, rfl, by simp only [Nat.not_le.mpr h, false_and, and_false, ↓reduceIte]⟩
  · intro h
    change ¬ 34 < s.regs.r10.toNat at h
    exact field_select_depth { s with status := f } hl (by change s.regs.r10.toNat ≤ 34; omega)

theorem field_select (s : MachineData) :
    Eventually (step1 exe)
      (fun st => ∃ f, st.data = { s with status := f } ∧ st.pc = (exe).addrOf
        (if 18 ≤ s.regs.r10.toNat ∧ s.regs.r10.toNat ≤ 34 ∧ s.regs.r9.toBitVec = 0#64
          then 169 else 177))
      ⟨s, (exe).addrOf 163⟩ := by
  refine cmp_const_step rfl rfl rfl ?_
  intro f _ hc
  refine jb_step 177 rfl rfl hc ?_ ?_
  · intro h
    change s.regs.r10.toNat < 18 at h
    exact Eventually.done _ ⟨f, rfl, by simp only [Nat.not_le.mpr h, false_and, ↓reduceIte]⟩
  · intro h
    change ¬ s.regs.r10.toNat < 18 at h
    exact field_select_upper { s with status := f } (by change 18 ≤ s.regs.r10.toNat; omega)

def fieldIndexed (s : MachineData) (index : Nat) (f : StatusFlags) : MachineData :=
  { s with regs := { s.regs with r10 := ⟨.ofNat 64 (2 * index)⟩ }, status := f }

theorem field_index (s : MachineData) (number : Nat) (hl : 2 ≤ number) (hu : number ≤ 4)
    (ht : s.regs.r10.toBitVec = BitVec.ofNat 64 (8 * number + 2)) :
    Eventually (step1 exe)
      (fun st => ∃ f, st = ⟨fieldIndexed s (number - 2) f, (exe).addrOf 172⟩)
      ⟨s, (exe).addrOf 169⟩ := by
  refine sub_const_step rfl ?_
  intro f1
  refine shr3_step rfl ?_
  intro f2
  refine add_step rfl rfl ?_
  intro f3
  refine Eventually.done _ ⟨f3, ?_⟩
  have hn : number = 2 ∨ number = 3 ∨ number = 4 := by omega
  rcases hn with rfl | rfl | rfl <;>
    simp only [stateOf, Reg64s.get64, Reg64s.set64, ht, fieldIndexed] <;> rfl

end
end Libp2pAsm.X64.Woof.ObjectDecoding
