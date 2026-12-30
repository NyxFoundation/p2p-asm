import Libp2pAsm.X64.Woof.TopicEncoding.Body
import Libp2pAsm.X64.Woof.TopicEncoding.Epilogue

namespace Libp2pAsm.X64.Woof.TopicEncoding
open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.Stack Kraken.X64.SysV
open Std.ExtHashMap
open ProofChunks (Kept call_unwritten ret_kept)
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem call_updated {s t : MachineData} {R R' : Mem 64 → Prop} {ra : Int64}
    (hk : Kept s t) (hcall : SysV.Call 0 R ra s)
    (hm : t.dmem =⋆ RetCell ra s.regs.rsp.toBitVec ⋆ R') : SysV.Call 0 R' ra t := by
  refine ⟨?_, hk.2.2.1.trans hcall.2.1, ?_⟩
  · simpa only [EntryAligned, hk.2.1] using hcall.1
  · simpa only [Reserve, Owned.zero, emp_sep, hk.2.1] using hm

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

def Returned (s : MachineData) (C : List UInt8) (p : BitVec 64)
    (ra : Int64) (R : Mem 64 → Prop) (st : MachineState) : Prop :=
  st.pc = ra ∧ SysV.Ret 0 (Eq ((resultContext C).At p) ⋆ R) ra s st.data ∧
    st.data.regs.rax.toBitVec = BitVec.ofNat 64 (status C)

theorem finish_reject (s : MachineData) (C : List UInt8) (p : BitVec 64)
    (ra : Int64) (R : Mem 64 → Prop) (hC : C.length = 256)
    (hdi : s.regs.rdi.toBitVec = p) (hcall : SysV.Call 0 (Eq (C.At p) ⋆ R) ra s)
    (hz : status C ≠ 0) :
    Eventually (step1 exe) (Returned s C p ra R)
      ⟨s, (exe).addrOf (rejectIndex (status C))⟩ := by
  refine eventually_trans _ _ _ _ (reject_exec s (status C) ((status_cases C).resolve_left hz)) ?_
  rintro ⟨t, pc⟩ ⟨hk, rfl, ha, hc, hw⟩
  dsimp only at hk ha hc hw
  have hdi' : t.regs.rdi.toBitVec = p := by rw [hk.1.2.2.2]; exact hdi
  refine eventually_weaken _ _ _ _ ?_ (return_exec t C p ra R hC hdi' (call_unwritten hk hcall))
  rintro st ⟨hpc, hret, hax⟩
  have hr : writeResults C t.regs.rax.toBitVec t.regs.rcx.toBitVec t.regs.r8.toBitVec =
      resultContext C := by simp [writeResults, resultContext, ProofChunks.writeResults, ha, hc, hw, hz]
  rw [hr] at hret
  exact ⟨hpc, ret_kept hk.1 hret, by rw [hax, ha]⟩

theorem finish_ready (s : MachineData) (C : List UInt8) (p : BitVec 64)
    (ra : Int64) (R : Mem 64 → Prop) (hC : C.length = 256)
    (hdi : s.regs.rdi.toBitVec = p) (hcall : SysV.Call 0 (Eq (C.At p) ⋆ R) ra s)
    (hz : status C = 0)
    (h8 : s.regs.r8.toBitVec = BitVec.ofNat 64 (encodedSize (qwordAt C 11).toNat)) :
    Eventually (step1 exe) (Returned s C p ra R) ⟨s, (exe).addrOf 87⟩ := by
  have hm := hcall.2.2
  simp only [Reserve, Owned.zero, emp_sep] at hm
  refine eventually_trans _ _ _ _ (success_epilogue s C p _ hC hdi (swap hm)) ?_
  rintro ⟨t, pc⟩ ⟨hk, rfl, ha, hc, hw⟩
  dsimp only at hk ha hc hw
  have hdi' : t.regs.rdi.toBitVec = p := by rw [hk.1.2.2.2]; exact hdi
  refine eventually_weaken _ _ _ _ ?_ (return_exec t C p ra R hC hdi' (call_unwritten hk hcall))
  rintro st ⟨hpc, hret, hax⟩
  have hr : writeResults C t.regs.rax.toBitVec t.regs.rcx.toBitVec t.regs.r8.toBitVec =
      resultContext C := by simp [writeResults, resultContext, ProofChunks.writeResults, ha, hc, hw, h8, hz]
  rw [hr] at hret
  exact ⟨hpc, ret_kept hk.1 hret, by rw [hax, ha, hz]⟩

theorem finish_success (s : MachineData) (C B W : List UInt8) (p : BitVec 64)
    (ra : Int64) (R : Mem 64 → Prop) (hC : C.length = 256)
    (hB : B.length = (qwordAt C 11).toNat) (hW : W.length = encodedSize B.length)
    (hdi : s.regs.rdi.toBitVec = p)
    (hcall : SysV.Call 0 (Eq (C.At p) ⋆
      (Eq (B.At (qwordAt C 10)) ⋆ (Eq (W.At (qwordAt C 12)) ⋆ R))) ra s)
    (hz : status C = 0) (hsi : s.regs.rsi.toBitVec = qwordAt C 11)
    (h8 : s.regs.r8.toBitVec = BitVec.ofNat 64 (encodedSize (qwordAt C 11).toNat))
    (h9 : s.regs.r9.toBitVec = qwordAt C 10) (hdx : s.regs.rdx.toBitVec = qwordAt C 12) :
    Eventually (step1 exe) (Returned s C p ra
      (Eq (B.At (qwordAt C 10)) ⋆ (Eq ((Libp2pAsm.Waggle.encodeTopicSubscription ⟨B⟩).At (qwordAt C 12)) ⋆ R)))
      ⟨s, (exe).addrOf 61⟩ := by
  have hm := hcall.2.2
  simp only [Reserve, Owned.zero, emp_sep] at hm
  have hmBody : s.dmem =⋆ Eq (B.At (qwordAt C 10)) ⋆ (Eq (W.At (qwordAt C 12)) ⋆
      (RetCell ra s.regs.rsp.toBitVec ⋆ (Eq (C.At p) ⋆ R))) := by
    simpa only [sep_assoc, sep_comm_l] using hm
  refine eventually_trans _ _ _ _ (body_exec s B W (qwordAt C 10) (qwordAt C 12) _
    (by rw [hB]; exact status_success_length hz) hW (by simpa [hB] using hsi) h9 hdx hmBody) ?_
  rintro ⟨t, pc⟩ ⟨hk, hp, h8', hm'⟩
  dsimp only at hp; subst pc
  have hdi' : t.regs.rdi.toBitVec = p := by rw [hk.2.2.2]; exact hdi
  have hmCall : t.dmem =⋆ RetCell ra s.regs.rsp.toBitVec ⋆ (Eq (C.At p) ⋆
      (Eq (B.At (qwordAt C 10)) ⋆ (Eq ((Libp2pAsm.Waggle.encodeTopicSubscription ⟨B⟩).At (qwordAt C 12)) ⋆ R))) := by
    simpa only [sep_assoc, sep_comm_l] using hm'
  refine eventually_weaken _ _ _ _ ?_ (finish_ready t C p ra _ hC hdi'
    (call_updated hk hcall hmCall) hz (by rw [h8']; exact h8))
  rintro st ⟨hpc, hret, hax⟩
  exact ⟨hpc, ret_kept hk hret, hax⟩

end
end Libp2pAsm.X64.Woof.TopicEncoding
