import Libp2pAsm.X64.Woof.ProofChunks.Correctness.ABI

namespace Libp2pAsm.X64.Woof.ProofChunks

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.Stack Kraken.X64.SysV
open Std.ExtHashMap

set_option maxHeartbeats 2000000

/-- Rejected calls need no ownership of the rejected output address. -/
def outputFrame (C W : List UInt8) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  if status C = 0 then Eq (W.At (qwordAt C 12)) ⋆ R else R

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
  have hc := (status_cases C).resolve_left hz
  refine eventually_trans _ _ _ _ (reject_exec s (status C) hc) ?_
  rintro ⟨t, pc⟩ ⟨hk, rfl, ha, hcount, hw⟩
  dsimp only at hk ha hcount hw
  have hcall' := call_unwritten hk hcall
  have hdi' : t.regs.rdi.toBitVec = p := by rw [hk.1.2.2.2]; exact hdi
  refine eventually_weaken _ _ _ _ ?_ (return_exec t C p ra R hC hdi' hcall')
  rintro st ⟨hpc, hret, hax⟩
  have hr : writeResults C t.regs.rax.toBitVec t.regs.rcx.toBitVec t.regs.r8.toBitVec =
      resultContext C := by simp only [writeResults, resultContext, ha, hcount, hw, hz, ↓reduceIte]
  rw [hr] at hret
  refine ⟨hpc, ret_kept hk.1 hret, ?_⟩
  rw [hax, ha]

theorem finish_success (s : MachineData) (C W : List UInt8) (p : BitVec 64)
    (ra : Int64) (R : Mem 64 → Prop) (hC : C.length = 256) (hW : W.length = 1024)
    (hdi : s.regs.rdi.toBitVec = p)
    (hcall : SysV.Call 0 (Eq (C.At p) ⋆ (Eq (W.At (qwordAt C 12)) ⋆ R)) ra s)
    (hz : status C = 0) (hsi : s.regs.rsi.toBitVec = qwordAt C 11)
    (hdx : s.regs.rdx.toBitVec = qwordAt C 12) :
    Eventually (step1 exe)
      (Returned s C p ra (Eq ((outputPrefix W (qwordAt C 11).toNat 64).At (qwordAt C 12)) ⋆ R))
      ⟨s, (exe).addrOf 54⟩ := by
  have hm := hcall.2.2
  simp only [Reserve, Owned.zero, emp_sep] at hm
  rw [sep_comm_l _ (Eq (C.At p)), sep_comm_l _ (Eq (W.At (qwordAt C 12))),
    sep_comm_l _ (Eq (W.At (qwordAt C 12)))] at hm
  refine eventually_trans _ _ _ _
    (body_exec s W (qwordAt C 12) _ (qwordAt C 11).toNat (status_success_length hz)
      hW (by simpa using hsi) hdx hm) ?_
  rintro ⟨t, pc⟩ ⟨hk, hm', rfl, ha, hc, hw⟩
  dsimp only at hk hm' ha hc hw
  have hdi' : t.regs.rdi.toBitVec = p := by rw [hk.2.2.2]; exact hdi
  have hmem : t.dmem =⋆ RetCell ra s.regs.rsp.toBitVec ⋆
      (Eq (C.At p) ⋆ (Eq ((outputPrefix W (qwordAt C 11).toNat 64).At (qwordAt C 12)) ⋆ R)) := by
    simpa only [sep_comm_l] using hm'
  have hcall' : SysV.Call 0 (Eq (C.At p) ⋆
      (Eq ((outputPrefix W (qwordAt C 11).toNat 64).At (qwordAt C 12)) ⋆ R)) ra t := by
    refine ⟨?_, hk.2.2.1.trans hcall.2.1, ?_⟩
    · simpa only [EntryAligned, hk.2.1] using hcall.1
    · simpa only [Reserve, Owned.zero, emp_sep, hk.2.1] using hmem
  refine eventually_weaken _ _ _ _ ?_ (return_exec t C p ra _ hC hdi' hcall')
  rintro st ⟨hpc, hret, hax⟩
  have hr : writeResults C t.regs.rax.toBitVec t.regs.rcx.toBitVec t.regs.r8.toBitVec =
      resultContext C := by simp only [writeResults, resultContext, hz, ha, hc, hw, ↓reduceIte]
  rw [hr] at hret
  refine ⟨hpc, ret_kept hk hret, ?_⟩
  rw [hax, ha, hz]

/-- Every modeled execution returns with the exact result and preserved caller frame. -/
theorem computeProofChunks_spec (C W : List UInt8) (p : BitVec 64) (ra : Int64)
    (R : Mem 64 → Prop) (hC : C.length = 256) (hW : W.length = 1024) :
    (exe).ProcSpec ((exe).addrOf 0) ra
      (fun s => SysV.Call 0 (Eq (C.At p) ⋆ outputFrame C W R) ra s ∧
        s.regs.rdi.toBitVec = p)
      (fun s t => SysV.Ret 0 (Eq ((resultContext C).At p) ⋆
        outputFrame C (outputPrefix W (qwordAt C 11).toNat 64) R) ra s t ∧
        t.regs.rax.toBitVec = BitVec.ofNat 64 (status C)) := by
  rintro s ⟨hcall, hdi⟩
  have hm := hcall.2.2
  simp only [Reserve, Owned.zero, emp_sep] at hm
  refine eventually_trans _ _ _ _ (guards_exec s C p _ hC hdi (swap hm)) ?_
  rintro ⟨t, pc⟩ ⟨hk, hpc, hargs⟩
  dsimp only at hk hpc hargs
  have hdi' : t.regs.rdi.toBitVec = p := by rw [hk.1.2.2.2]; exact hdi
  have hcall' := call_unwritten hk hcall
  by_cases hz : status C = 0
  · simp only [hz, ↓reduceIte] at hpc
    subst pc
    simp only [outputFrame, hz, ↓reduceIte] at hcall' ⊢
    refine eventually_weaken _ _ _ _ ?_
      (finish_success t C W p ra R hC hW hdi' hcall' hz (hargs hz).1 (hargs hz).2)
    rintro st ⟨hretpc, hret, hax⟩
    exact ⟨hretpc, ret_kept hk.1 hret, by simpa only [hz] using hax⟩
  · simp only [hz, ↓reduceIte] at hpc
    subst pc
    simp only [outputFrame, hz, ↓reduceIte] at hcall' ⊢
    refine eventually_weaken _ _ _ _ ?_ (finish_reject t C p ra R hC hdi' hcall' hz)
    rintro st ⟨hretpc, hret, hax⟩
    exact ⟨hretpc, ret_kept hk.1 hret, hax⟩

end
end Libp2pAsm.X64.Woof.ProofChunks
