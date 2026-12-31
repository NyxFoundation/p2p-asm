import Libp2pAsm.X64.Woof.ObjectEncoding.Finish

namespace Libp2pAsm.X64.Woof.ObjectEncoding
open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.Stack Kraken.X64.SysV
open Std.ExtHashMap
open ProofChunks (call_unwritten ret_kept)
set_option maxRecDepth 100000
set_option maxHeartbeats 400000

/-- Rejected contexts require no ownership or access at their data pointers. -/
def dataFrame (C : List UInt8) (M : Mem 64) (W : List UInt8) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  if status C = 0 then Eq M ⋆ (Eq (W.At (qwordAt C 17)) ⋆ R) else R

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

/-- Total correctness for every valid or rejected ABI context, including aliased inputs. -/
theorem encodeObjectPieces_spec (C W : List UInt8) (p : BitVec 64) (M : Mem 64)
    (value : Libp2pAsm.Waggle.ObjectPieces) (ra : Int64) (R : Mem 64 → Prop)
    (hC : C.length = 256)
    (hvalid : status C = 0 → valueMatch C value ∧ valueViews C M value ∧ W.length = encodedSize value) :
    (exe).ProcSpec ((exe).addrOf 0) ra
      (fun s => Call 0 (Eq (C.At p) ⋆ dataFrame C M W R) ra s ∧ s.regs.rdi.toBitVec = p)
      (fun s t => Ret 0 (Eq ((resultContext C).At p) ⋆
        dataFrame C M (Libp2pAsm.Waggle.encodeObjectPieces value) R) ra s t ∧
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
    obtain ⟨hmatch, hview, hW⟩ := hvalid hz
    refine eventually_weaken _ _ _ _ ?_
      (finish_success t C W p M value ra R hC hmatch hview hW hdi' hcall' hz (hargs hz))
    rintro st ⟨hretpc, hret, hax⟩
    exact ⟨hretpc, ret_kept hk.1 hret, by simpa only [hz] using hax⟩
  · simp only [hz, ↓reduceIte] at hpc
    subst pc
    simp only [dataFrame, hz, ↓reduceIte] at hcall' ⊢
    refine eventually_weaken _ _ _ _ ?_ (finish_reject t C p ra R hC hdi' hcall' hz)
    rintro st ⟨hretpc, hret, hax⟩
    exact ⟨hretpc, ret_kept hk.1 hret, hax⟩

end
end Libp2pAsm.X64.Woof.ObjectEncoding
