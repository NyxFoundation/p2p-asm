import Libp2pAsm.X64.Woof.TopicSubscription.Separation

namespace Libp2pAsm.X64.Woof.TopicSubscription

open Kraken (WellFormedLayout)
open ProofChunks (Unwritten)

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

def outputGuard (C : List UInt8) : Bool :=
  (qwordAt C 12 &&& 7#64 == 0#64) && decide ((qwordAt C 12).toNat + 16 < 2 ^ 64)

def scratchGuard (C : List UInt8) : Bool :=
  (qwordAt C 2 &&& 7#64 == 0#64) && decide ((qwordAt C 2).toNat + 816 < 2 ^ 64)

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

def ScratchRangePost (s : MachineData) (C : List UInt8) (st : MachineState) : Prop :=
  Unwritten s st.data ∧ st.data.regs.rsi = s.regs.rsi ∧ st.data.regs.rdx = s.regs.rdx ∧
    st.data.regs.r10 = s.regs.r10 ∧ st.data.regs.r11 = s.regs.r11 ∧
    ((scratchGuard C = false ∧ st.pc = (exe).addrOf 198) ∨
      (scratchGuard C = true ∧ st.pc = (exe).addrOf 55 ∧
        st.data.regs.r8.toBitVec = qwordAt C 2 ∧
        st.data.regs.r9.toBitVec = qwordAt C 2 + 816#64))

theorem scratch_range_exec (s : MachineData) (C : List UInt8) (p : BitVec 64)
    (R : Mem 64 → Prop) (hC : C.length = 256) (hdi : s.regs.rdi.toBitVec = p)
    (hm : s.dmem =⋆ Eq (C.At p) ⋆ R) :
    Eventually (step1 exe) (ScratchRangePost s C) ⟨s, (exe).addrOf 49⟩ := by
  refine load_step 2 rfl hm (by omega) (by omega)
    (by change s.regs.rdi.toBitVec + 16#64 = p + 16#64; rw [hdi]) ?_
  refine test_const_step rfl rfl ?_
  intro f hz
  refine jnz_step 198 rfl rfl hz ?_ ?_
  · intro h
    change ¬ qwordAt C 2 &&& 7#64 = 0#64 at h
    refine Eventually.done _ ⟨Unwritten.refl s, rfl, rfl, rfl, rfl, .inl ⟨?_, rfl⟩⟩
    simp only [scratchGuard, beq_eq_false_iff_ne.mpr h, Bool.false_and]
  · intro halign
    change qwordAt C 2 &&& 7#64 = 0#64 at halign
    refine move_step rfl rfl ?_
    refine add_const_carry_step rfl ?_
    intro f' hc
    refine jb_step 198 rfl rfl hc ?_ ?_
    · intro h
      change 2 ^ 64 ≤ (qwordAt C 2).toNat + 816 at h
      refine Eventually.done _ ⟨Unwritten.refl s, rfl, rfl, rfl, rfl, .inl ⟨?_, rfl⟩⟩
      simp only [scratchGuard, halign, beq_self_eq_true, Bool.true_and, decide_eq_false_iff_not]
      omega
    · intro h
      change ¬ 2 ^ 64 ≤ (qwordAt C 2).toNat + 816 at h
      refine Eventually.done _ ⟨Unwritten.refl s, rfl, rfl, rfl, rfl, .inr ⟨?_, rfl, rfl, rfl⟩⟩
      simp only [scratchGuard, halign, beq_self_eq_true, Bool.true_and, decide_eq_true_eq]
      omega

def OutputRangePost (s : MachineData) (C : List UInt8) (st : MachineState) : Prop :=
  Unwritten s st.data ∧ st.data.regs.rsi = s.regs.rsi ∧ st.data.regs.rdx = s.regs.rdx ∧
    ((outputGuard C = false ∧ st.pc = (exe).addrOf 198) ∨
      (outputGuard C = true ∧ st.pc = (exe).addrOf 49 ∧
        st.data.regs.r10.toBitVec = qwordAt C 12 ∧
        st.data.regs.r11.toBitVec = qwordAt C 12 + 16#64))

theorem output_range_exec (s : MachineData) (C : List UInt8) (p : BitVec 64)
    (R : Mem 64 → Prop) (hC : C.length = 256) (hdi : s.regs.rdi.toBitVec = p)
    (hm : s.dmem =⋆ Eq (C.At p) ⋆ R) :
    Eventually (step1 exe) (OutputRangePost s C) ⟨s, (exe).addrOf 43⟩ := by
  refine load_step 12 rfl hm (by omega) (by omega)
    (by change s.regs.rdi.toBitVec + 96#64 = p + 96#64; rw [hdi]) ?_
  refine test_const_step rfl rfl ?_
  intro f hz
  refine jnz_step 198 rfl rfl hz ?_ ?_
  · intro h
    change ¬ qwordAt C 12 &&& 7#64 = 0#64 at h
    refine Eventually.done _ ⟨Unwritten.refl s, rfl, rfl, .inl ⟨?_, rfl⟩⟩
    simp only [outputGuard, beq_eq_false_iff_ne.mpr h, Bool.false_and]
  · intro halign
    change qwordAt C 12 &&& 7#64 = 0#64 at halign
    refine move_step rfl rfl ?_
    refine add_const_carry_step rfl ?_
    intro f' hc
    refine jb_step 198 rfl rfl hc ?_ ?_
    · intro h
      change 2 ^ 64 ≤ (qwordAt C 12).toNat + 16 at h
      refine Eventually.done _ ⟨Unwritten.refl s, rfl, rfl, .inl ⟨?_, rfl⟩⟩
      simp only [outputGuard, halign, beq_self_eq_true, Bool.true_and, decide_eq_false_iff_not]
      omega
    · intro h
      change ¬ 2 ^ 64 ≤ (qwordAt C 12).toNat + 16 at h
      refine Eventually.done _ ⟨Unwritten.refl s, rfl, rfl, .inr ⟨?_, rfl, rfl, rfl⟩⟩
      simp only [outputGuard, halign, beq_self_eq_true, Bool.true_and, decide_eq_true_eq]
      omega

end
end Libp2pAsm.X64.Woof.TopicSubscription
