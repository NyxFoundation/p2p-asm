import Libp2pAsm.X64.Woof.TopicEncoding.Finish

namespace Libp2pAsm.X64.Woof.TopicEncoding
open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.Stack Kraken.X64.SysV
open Std.ExtHashMap
open ProofChunks (call_unwritten ret_kept)
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- Rejected arguments need no memory ownership at either rejected data pointer. -/
def dataFrame (C B W : List UInt8) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  if status C = 0 then Eq (B.At (qwordAt C 10)) ⋆ (Eq (W.At (qwordAt C 12)) ⋆ R) else R

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

/-- Total correctness, exact wire bytes, rejection preservation, and the SysV frame. -/
theorem encodeTopicSubscription_spec (C B W : List UInt8) (p : BitVec 64) (ra : Int64)
    (R : Mem 64 → Prop) (hC : C.length = 256)
    (hvalid : status C = 0 → B.length = (qwordAt C 11).toNat ∧ W.length = encodedSize B.length) :
    (exe).ProcSpec ((exe).addrOf 0) ra
      (fun s => SysV.Call 0 (Eq (C.At p) ⋆ dataFrame C B W R) ra s ∧ s.regs.rdi.toBitVec = p)
      (fun s t => SysV.Ret 0 (Eq ((resultContext C).At p) ⋆
        dataFrame C B (Libp2pAsm.Waggle.encodeTopicSubscription ⟨B⟩) R) ra s t ∧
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
    simp only [dataFrame, hz, ↓reduceIte] at hcall' ⊢
    obtain ⟨hB, hW⟩ := hvalid hz
    obtain ⟨hsi, h8, h9, hdx⟩ := hargs hz
    refine eventually_weaken _ _ _ _ ?_
      (finish_success t C B W p ra R hC hB hW hdi' hcall' hz hsi h8 h9 hdx)
    rintro st ⟨hretpc, hret, hax⟩
    exact ⟨hretpc, ret_kept hk.1 hret, by simpa only [hz] using hax⟩
  · simp only [hz, ↓reduceIte] at hpc
    subst pc
    simp only [dataFrame, hz, ↓reduceIte] at hcall' ⊢
    refine eventually_weaken _ _ _ _ ?_ (finish_reject t C p ra R hC hdi' hcall' hz)
    rintro st ⟨hretpc, hret, hax⟩
    exact ⟨hretpc, ret_kept hk.1 hret, hax⟩

end
end Libp2pAsm.X64.Woof.TopicEncoding
