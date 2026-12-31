import Libp2pAsm.X64.Woof.TopicEncoding.Guards
import Libp2pAsm.X64.Woof.TopicEncoding.Return

namespace Libp2pAsm.X64.Woof.TopicEncoding
open Kraken (WellFormedLayout)
open Std.ExtHashMap
open ProofChunks (Unwritten)
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem status_success_length {C : List UInt8} (h : status C = 0) :
    (qwordAt C 11).toNat ≤ 2147483641 := by
  unfold status at h
  split at h
  · contradiction
  · split at h
    · contradiction
    · omega

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

def ReadyPost (s : MachineData) (a c w : BitVec 64) (st : MachineState) : Prop :=
  Unwritten s st.data ∧ st.pc = (exe).addrOf 107 ∧
    st.data.regs.rax.toBitVec = a ∧ st.data.regs.rcx.toBitVec = c ∧ st.data.regs.r8.toBitVec = w

theorem success_epilogue (s : MachineData) (C : List UInt8) (p : BitVec 64)
    (R : Mem 64 → Prop) (hC : C.length = 256) (hdi : s.regs.rdi.toBitVec = p)
    (hm : s.dmem =⋆ Eq (C.At p) ⋆ R) :
    Eventually (step1 exe) (ReadyPost s 0#64 s.regs.r8.toBitVec (qwordAt C 11))
      ⟨s, (exe).addrOf 87⟩ := by
  refine label_step rfl ?_
  refine const_step rfl rfl ?_
  refine move_step rfl rfl ?_
  refine load_step 11 rfl hm (by omega) (by omega)
    (by change s.regs.rdi.toBitVec+88#64 = p+88#64; rw [hdi]) ?_
  refine jump_step 107 rfl rfl ?_
  exact Eventually.done _ ⟨Unwritten.refl s, rfl, rfl, rfl, rfl⟩

theorem reject_epilogue (s : MachineData) :
    Eventually (step1 exe) (ReadyPost s s.regs.rax.toBitVec 0#64 0#64)
      ⟨s, (exe).addrOf 104⟩ := by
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
    refine jump_step 104 rfl rfl ?_
    refine eventually_weaken _ _ _ _ ?_ (reject_epilogue _)
    rintro st ⟨hk, hp, ha, hc, hw⟩
    exact ⟨hk, hp, ha, hc, hw⟩

end
end Libp2pAsm.X64.Woof.TopicEncoding
