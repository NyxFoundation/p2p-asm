import Libp2pAsm.X64.Woof.ObjectDecoding.Frame

namespace Libp2pAsm.X64.Woof.ObjectDecoding

open Kraken (WellFormedLayout)
open ProofChunks (Unwritten)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def wireTarget (wire : Nat) : Nat :=
  if wire = 0 then 137 else if wire = 1 then 134 else if wire = 2 then 84
  else if wire = 3 then 140 else if wire = 4 then 147 else if wire = 5 then 132 else 231

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

theorem varint_dispatch (s : MachineData) :
    Eventually (step1 exe)
      (fun st => ∃ f, st.data = { s with status := f } ∧ st.pc = (exe).addrOf
        (if s.regs.r10.toBitVec = 0#64 then 112 else if s.regs.r10.toBitVec = 1#64 then 79 else 156))
      ⟨s, (exe).addrOf 107⟩ := by
  refine test_step rfl rfl ?_
  intro f hz
  refine jz_step 112 rfl rfl hz ?_ ?_
  · intro h
    change s.regs.r10.toBitVec = 0#64 at h
    exact Eventually.done _ ⟨f, rfl, by rw [ite_eq_left h]⟩
  · intro h
    change ¬ s.regs.r10.toBitVec = 0#64 at h
    refine cmp_const_step rfl rfl rfl ?_
    intro f' hz' _
    refine jz_step 79 rfl rfl hz' ?_ ?_
    · intro h'
      change s.regs.r10.toBitVec = 1#64 at h'
      exact Eventually.done _ ⟨f', rfl, by rw [ite_eq_right h, ite_eq_left h']⟩
    · intro h'
      change ¬ s.regs.r10.toBitVec = 1#64 at h'
      refine jump_step 156 rfl rfl ?_
      exact Eventually.done _ ⟨f', rfl, by rw [ite_eq_right h, ite_eq_right h']⟩

theorem wire_dispatch_tail (s : MachineData) (h0 : s.regs.rax.toNat ≠ 0)
    (h1 : s.regs.rax.toNat ≠ 1) (h2 : s.regs.rax.toNat ≠ 2) :
    Eventually (step1 exe)
      (fun st => ∃ f, st.data = { s with status := f } ∧
        st.pc = (exe).addrOf (wireTarget s.regs.rax.toNat))
      ⟨s, (exe).addrOf 126⟩ := by
  refine cmp_const_step rfl rfl rfl ?_
  intro f hz _
  refine jz_step 140 rfl rfl hz ?_ ?_
  · intro h
    have hn : s.regs.rax.toNat = 3 := congrArg BitVec.toNat h
    exact Eventually.done _ ⟨f, rfl, by simp [wireTarget, hn]⟩
  · intro h
    have h3 : s.regs.rax.toNat ≠ 3 := by
      intro he; apply h; exact BitVec.eq_of_toNat_eq he
    refine cmp_const_step rfl rfl rfl ?_
    intro f' hz' _
    refine jz_step 147 rfl rfl hz' ?_ ?_
    · intro h
      have hn : s.regs.rax.toNat = 4 := congrArg BitVec.toNat h
      exact Eventually.done _ ⟨f', rfl, by simp [wireTarget, hn]⟩
    · intro h
      have h4 : s.regs.rax.toNat ≠ 4 := by
        intro he; apply h; exact BitVec.eq_of_toNat_eq he
      refine cmp_const_step rfl rfl rfl ?_
      intro f'' hz'' _
      refine jnz_step 231 rfl rfl hz'' ?_ ?_
      · intro h
        have h5 : s.regs.rax.toNat ≠ 5 := by
          intro he; apply h; exact BitVec.eq_of_toNat_eq he
        exact Eventually.done _ ⟨f'', rfl, by simp [wireTarget, h0, h1, h2, h3, h4, h5]⟩
      · intro h
        have hn : s.regs.rax.toNat = 5 := congrArg BitVec.toNat h
        exact Eventually.done _ ⟨f'', rfl, by simp [wireTarget, hn]⟩

theorem wire_dispatch (s : MachineData) :
    Eventually (step1 exe)
      (fun st => ∃ f, st.data = { s with status := f } ∧
        st.pc = (exe).addrOf (wireTarget s.regs.rax.toNat))
      ⟨s, (exe).addrOf 120⟩ := by
  refine cmp_const_step rfl rfl rfl ?_
  intro f hz _
  refine jz_step 137 rfl rfl hz ?_ ?_
  · intro h
    have hn : s.regs.rax.toNat = 0 := congrArg BitVec.toNat h
    exact Eventually.done _ ⟨f, rfl, by simp [wireTarget, hn]⟩
  · intro h
    have h0 : s.regs.rax.toNat ≠ 0 := by
      intro he; apply h; exact BitVec.eq_of_toNat_eq he
    refine cmp_const_step rfl rfl rfl ?_
    intro f' hz' _
    refine jz_step 134 rfl rfl hz' ?_ ?_
    · intro h
      have hn : s.regs.rax.toNat = 1 := congrArg BitVec.toNat h
      exact Eventually.done _ ⟨f', rfl, by simp [wireTarget, hn]⟩
    · intro h
      have h1 : s.regs.rax.toNat ≠ 1 := by
        intro he; apply h; exact BitVec.eq_of_toNat_eq he
      refine cmp_const_step rfl rfl rfl ?_
      intro f'' hz'' _
      refine jz_step 84 rfl rfl hz'' ?_ ?_
      · intro h
        have hn : s.regs.rax.toNat = 2 := congrArg BitVec.toNat h
        exact Eventually.done _ ⟨f'', rfl, by simp [wireTarget, hn]⟩
      · intro h
        have h2 : s.regs.rax.toNat ≠ 2 := by
          intro he; apply h; exact BitVec.eq_of_toNat_eq he
        exact wire_dispatch_tail { s with status := f'' } h0 h1 h2

end
end Libp2pAsm.X64.Woof.ObjectDecoding
