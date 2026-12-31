import Libp2pAsm.X64.Woof.TopicSubscription.Frame

namespace Libp2pAsm.X64.Woof.TopicSubscription

open Kraken (WellFormedLayout)
open ProofChunks (Unwritten)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def wireTarget (wire : Nat) : Nat :=
  if wire = 0 then 133 else if wire = 1 then 130 else if wire = 2 then 80
  else if wire = 3 then 136 else if wire = 4 then 143 else if wire = 5 then 128 else 201

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

theorem varint_dispatch (s : MachineData) :
    Eventually (step1 exe)
      (fun st => ∃ f, st.data = { s with status := f } ∧ st.pc = (exe).addrOf
        (if s.regs.r10.toBitVec = 0#64 then 108 else if s.regs.r10.toBitVec = 1#64 then 75 else 152))
      ⟨s, (exe).addrOf 103⟩ := by
  refine test_step rfl rfl ?_
  intro f hz
  refine jz_step 108 rfl rfl hz ?_ ?_
  · intro h
    change s.regs.r10.toBitVec = 0#64 at h
    exact Eventually.done _ ⟨f, rfl, by rw [ite_eq_left h]⟩
  · intro h
    change ¬ s.regs.r10.toBitVec = 0#64 at h
    refine cmp_const_step rfl rfl rfl ?_
    intro f' hz' _
    refine jz_step 75 rfl rfl hz' ?_ ?_
    · intro h'
      change s.regs.r10.toBitVec = 1#64 at h'
      exact Eventually.done _ ⟨f', rfl, by rw [ite_eq_right h, ite_eq_left h']⟩
    · intro h'
      change ¬ s.regs.r10.toBitVec = 1#64 at h'
      refine jump_step 152 rfl rfl ?_
      exact Eventually.done _ ⟨f', rfl, by rw [ite_eq_right h, ite_eq_right h']⟩

theorem wire_dispatch_tail (s : MachineData) (h0 : s.regs.rax.toNat ≠ 0)
    (h1 : s.regs.rax.toNat ≠ 1) (h2 : s.regs.rax.toNat ≠ 2) :
    Eventually (step1 exe)
      (fun st => ∃ f, st.data = { s with status := f } ∧
        st.pc = (exe).addrOf (wireTarget s.regs.rax.toNat))
      ⟨s, (exe).addrOf 122⟩ := by
  refine cmp_const_step rfl rfl rfl ?_
  intro f hz _
  refine jz_step 136 rfl rfl hz ?_ ?_
  · intro h
    have hn : s.regs.rax.toNat = 3 := congrArg BitVec.toNat h
    exact Eventually.done _ ⟨f, rfl, by simp [wireTarget, hn]⟩
  · intro h
    have h3 : s.regs.rax.toNat ≠ 3 := by
      intro he; apply h; exact BitVec.eq_of_toNat_eq he
    refine cmp_const_step rfl rfl rfl ?_
    intro f' hz' _
    refine jz_step 143 rfl rfl hz' ?_ ?_
    · intro h
      have hn : s.regs.rax.toNat = 4 := congrArg BitVec.toNat h
      exact Eventually.done _ ⟨f', rfl, by simp [wireTarget, hn]⟩
    · intro h
      have h4 : s.regs.rax.toNat ≠ 4 := by
        intro he; apply h; exact BitVec.eq_of_toNat_eq he
      refine cmp_const_step rfl rfl rfl ?_
      intro f'' hz'' _
      refine jnz_step 201 rfl rfl hz'' ?_ ?_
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
      ⟨s, (exe).addrOf 116⟩ := by
  refine cmp_const_step rfl rfl rfl ?_
  intro f hz _
  refine jz_step 133 rfl rfl hz ?_ ?_
  · intro h
    have hn : s.regs.rax.toNat = 0 := congrArg BitVec.toNat h
    exact Eventually.done _ ⟨f, rfl, by simp [wireTarget, hn]⟩
  · intro h
    have h0 : s.regs.rax.toNat ≠ 0 := by
      intro he; apply h; exact BitVec.eq_of_toNat_eq he
    refine cmp_const_step rfl rfl rfl ?_
    intro f' hz' _
    refine jz_step 130 rfl rfl hz' ?_ ?_
    · intro h
      have hn : s.regs.rax.toNat = 1 := congrArg BitVec.toNat h
      exact Eventually.done _ ⟨f', rfl, by simp [wireTarget, hn]⟩
    · intro h
      have h1 : s.regs.rax.toNat ≠ 1 := by
        intro he; apply h; exact BitVec.eq_of_toNat_eq he
      refine cmp_const_step rfl rfl rfl ?_
      intro f'' hz'' _
      refine jz_step 80 rfl rfl hz'' ?_ ?_
      · intro h
        have hn : s.regs.rax.toNat = 2 := congrArg BitVec.toNat h
        exact Eventually.done _ ⟨f'', rfl, by simp [wireTarget, hn]⟩
      · intro h
        have h2 : s.regs.rax.toNat ≠ 2 := by
          intro he; apply h; exact BitVec.eq_of_toNat_eq he
        exact wire_dispatch_tail { s with status := f'' } h0 h1 h2

end
end Libp2pAsm.X64.Woof.TopicSubscription
