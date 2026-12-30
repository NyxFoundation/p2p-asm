import Libp2pAsm.X64.Woof.ObjectEncoding.WriteAll
import Libp2pAsm.X64.Woof.ObjectEncoding.Epilogue

namespace Libp2pAsm.X64.Woof.ObjectEncoding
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
    (hdx : s.regs.rdx.toBitVec = qwordAt C 17+BitVec.ofNat 64 (bodySize C)) :
    Eventually (step1 exe) (Returned s C p ra R) ⟨s, (exe).addrOf 170⟩ := by
  have hm := hcall.2.2
  simp only [Reserve, Owned.zero, emp_sep] at hm
  refine eventually_trans _ _ _ _ (success_epilogue s C p _ hC hdi (swap hm)) ?_
  rintro ⟨t, pc⟩ ⟨hk, rfl, ha, hc, hw⟩
  dsimp only at hk ha hc hw
  have hdi' : t.regs.rdi.toBitVec = p := by rw [hk.1.2.2.2]; exact hdi
  have hc' : t.regs.rcx.toBitVec = BitVec.ofNat 64 (bodySize C) := by
    rw [hc, hdx, BitVec.add_comm, BitVec.add_sub_cancel]
  refine eventually_weaken _ _ _ _ ?_ (return_exec t C p ra R hC hdi' (call_unwritten hk hcall))
  rintro st ⟨hpc, hret, hax⟩
  have hr : writeResults C t.regs.rax.toBitVec t.regs.rcx.toBitVec t.regs.r8.toBitVec =
      resultContext C := by simp [writeResults, resultContext, ProofChunks.writeResults, ha, hc', hw, hz]
  rw [hr] at hret
  exact ⟨hpc, ret_kept hk.1 hret, by rw [hax, ha, hz]⟩

theorem finish_success (s : MachineData) (C W : List UInt8) (p : BitVec 64)
    (M : Mem 64) (value : Libp2pAsm.Waggle.ObjectPieces) (ra : Int64) (R : Mem 64 → Prop)
    (hC : C.length = 256) (hmatch : valueMatch C value) (hview : valueViews C M value)
    (hW : W.length = encodedSize value) (hdi : s.regs.rdi.toBitVec = p)
    (hcall : SysV.Call 0 (Eq (C.At p) ⋆ (Eq M ⋆ (Eq (W.At (qwordAt C 17)) ⋆ R))) ra s)
    (hz : status C = 0) (hdx : s.regs.rdx.toBitVec = qwordAt C 17) :
    Eventually (step1 exe) (Returned s C p ra
      (Eq M ⋆ (Eq ((Libp2pAsm.Waggle.encodeObjectPieces value).At (qwordAt C 17)) ⋆ R)))
      ⟨s, (exe).addrOf 114⟩ := by
  have hm := hcall.2.2
  simp only [Reserve, Owned.zero, emp_sep] at hm
  have hmBody : s.dmem =⋆ Eq (C.At p) ⋆ (Eq M ⋆ (Eq (W.At (qwordAt C 17)) ⋆
      (RetCell ra s.regs.rsp.toBitVec ⋆ R))) := by
    simpa only [sep_assoc, sep_comm_l] using hm
  have hsize : encodedSize value < 2^31 := by rw [value_size hmatch]; exact status_size hz
  refine eventually_trans _ _ _ _
    (writes_all C p M value hC hmatch hview hsize s W (qwordAt C 17) _ hdi hdx
      (by simpa [wire_length] using hW) hmBody) ?_
  rintro ⟨t, pc⟩ ⟨hk, hp, hd, hm'⟩
  dsimp only at hk hp hd hm'
  subst pc
  have hdi' : t.regs.rdi.toBitVec = p := by rw [hk.2.2.2]; exact hdi
  have hmCall : t.dmem =⋆ RetCell ra s.regs.rsp.toBitVec ⋆ (Eq (C.At p) ⋆
      (Eq M ⋆ (Eq ((Libp2pAsm.Waggle.encodeObjectPieces value).At (qwordAt C 17)) ⋆ R))) := by
    simpa only [sep_assoc, sep_comm_l] using hm'
  refine eventually_weaken _ _ _ _ ?_ (finish_ready t C p ra _ hC hdi'
    (call_updated hk hcall hmCall) hz (by simpa [wire_length, value_size hmatch] using hd))
  rintro st ⟨hpc, hret, hax⟩
  exact ⟨hpc, ret_kept hk hret, hax⟩

end
end Libp2pAsm.X64.Woof.ObjectEncoding
