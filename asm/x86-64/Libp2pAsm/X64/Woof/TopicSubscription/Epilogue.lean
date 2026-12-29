import Libp2pAsm.X64.Woof.TopicSubscription.Guards
import Libp2pAsm.X64.Woof.TopicSubscription.PayloadCore

namespace Libp2pAsm.X64.Woof.TopicSubscription

open Kraken (WellFormedLayout)
open ProofChunks (Unwritten)

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

def rejectIndex (code : Nat) : Nat :=
  if code = 2 then 189 else if code = 1 then 192 else if code = 5 then 195
  else if code = 4 then 198 else if code = 6 then 201 else if code = 7 then 204 else 207

theorem guard_status_cases (C : List UInt8) :
    guardStatus C = 0 ∨ guardStatus C = 1 ∨ guardStatus C = 2 ∨
      guardStatus C = 4 ∨ guardStatus C = 5 := by
  unfold guardStatus
  split
  · exact .inr (.inr (.inl rfl))
  · split
    · exact .inr (.inl rfl)
    · split
      · exact .inr (.inr (.inr (.inr rfl)))
      · split
        · exact .inr (.inr (.inr (.inr rfl)))
        · split
          · exact .inr (.inr (.inr (.inl rfl)))
          · exact .inl rfl

theorem guard_reject_index (C : List UInt8) (hz : guardStatus C ≠ 0) :
    guardRejectIndex (guardStatus C) = rejectIndex (guardStatus C) := by
  rcases (guard_status_cases C).resolve_left hz with h | h | h | h <;> rw [h] <;> rfl

theorem parse_reject_index (error : Libp2pAsm.Waggle.Subscription.Error) :
    parseErrorTarget error = rejectIndex error.status := by cases error <;> rfl

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

def ReadyPost (s : MachineData) (a offset length : BitVec 64) (st : MachineState) : Prop :=
  Unwritten s st.data ∧ st.pc = (exe).addrOf 213 ∧ st.data.regs.rax.toBitVec = a ∧
    st.data.regs.r10.toBitVec = offset ∧ st.data.regs.r11.toBitVec = length

theorem reject_epilogue (s : MachineData) :
    Eventually (step1 exe) (ReadyPost s s.regs.rax.toBitVec 0#64 0#64)
      ⟨s, (exe).addrOf 210⟩ := by
  refine label_step rfl ?_
  refine const_step rfl rfl ?_
  refine const_step rfl rfl ?_
  exact Eventually.done _ ⟨Unwritten.refl s, rfl, rfl, rfl, rfl⟩

theorem reject_exec (s : MachineData) (code : Nat)
    (hc : code = 1 ∨ code = 2 ∨ code = 4 ∨ code = 5 ∨ code = 6 ∨ code = 7 ∨ code = 8) :
    Eventually (step1 exe) (ReadyPost s (.ofNat 64 code) 0#64 0#64)
      ⟨s, (exe).addrOf (rejectIndex code)⟩ := by
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    refine label_step rfl ?_
    refine const_step rfl rfl ?_
    refine jump_step 210 rfl rfl ?_
    refine eventually_weaken _ _ _ _ ?_ (reject_epilogue _)
    rintro st ⟨hk, hp, ha, ho, hl⟩
    exact ⟨hk, hp, ha, ho, hl⟩

end
end Libp2pAsm.X64.Woof.TopicSubscription
