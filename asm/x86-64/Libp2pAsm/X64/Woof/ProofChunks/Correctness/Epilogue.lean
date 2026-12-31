import Libp2pAsm.X64.Woof.ProofChunks.Correctness.Guards

namespace Libp2pAsm.X64.Woof.ProofChunks

open Kraken (WellFormedLayout)

theorem status_cases (C : List UInt8) :
    status C = 0 ∨ status C = 1 ∨ status C = 2 ∨ status C = 4 ∨ status C = 5 := by
  unfold status
  split
  · exact .inr (.inr (.inl rfl))
  · split
    · exact .inr (.inl rfl)
    · split
      · exact .inr (.inr (.inr (.inr rfl)))
      · split
        · exact .inr (.inr (.inr (.inl rfl)))
        · exact .inl rfl

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

def ReadyPost (s : MachineData) (a c w : BitVec 64) (st : MachineState) : Prop :=
  Unwritten s st.data ∧ st.pc = (exe).addrOf 89 ∧
    st.data.regs.rax.toBitVec = a ∧ st.data.regs.rcx.toBitVec = c ∧
    st.data.regs.r8.toBitVec = w

theorem success_epilogue (s : MachineData) :
    Eventually (step1 exe) (ReadyPost s 0#64 64#64 s.regs.r8.toBitVec)
      ⟨s, (exe).addrOf 72⟩ := by
  refine const_step rfl rfl ?_
  refine const_step rfl rfl ?_
  refine jump_step 89 rfl rfl ?_
  exact Eventually.done _ ⟨Unwritten.refl s, rfl, rfl, rfl, rfl⟩

theorem reject_epilogue (s : MachineData) :
    Eventually (step1 exe) (ReadyPost s s.regs.rax.toBitVec 0#64 0#64)
      ⟨s, (exe).addrOf 86⟩ := by
  refine label_step rfl ?_
  refine const_step rfl rfl ?_
  refine const_step rfl rfl ?_
  exact Eventually.done _ ⟨Unwritten.refl s, rfl, rfl, rfl, rfl⟩

theorem reject_exec (s : MachineData) (code : Nat)
    (hc : code = 1 ∨ code = 2 ∨ code = 4 ∨ code = 5) :
    Eventually (step1 exe) (ReadyPost s (.ofNat 64 code) 0#64 0#64)
      ⟨s, (exe).addrOf (rejectIndex code)⟩ := by
  rcases hc with rfl | rfl | rfl | rfl
  all_goals
    refine label_step rfl ?_
    refine const_step rfl rfl ?_
  case inl | inr.inl | inr.inr.inl =>
    refine jump_step 86 rfl rfl ?_
    refine eventually_weaken _ _ _ _ ?_ (reject_epilogue _)
    rintro st ⟨hk, hp, ha, hc, hw⟩
    exact ⟨hk, hp, ha, hc, hw⟩
  case inr.inr.inr =>
    refine eventually_weaken _ _ _ _ ?_ (reject_epilogue _)
    rintro st ⟨hk, hp, ha, hc, hw⟩
    exact ⟨hk, hp, ha, hc, hw⟩

end
end Libp2pAsm.X64.Woof.ProofChunks
