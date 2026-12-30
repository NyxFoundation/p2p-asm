import Libp2pAsm.X64.Varint.Body

namespace Libp2pAsm.X64.Varint

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.Stack Kraken.X64.SysV
open Std.ExtHashMap

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

theorem finish_exec (s : MachineData) (C B : List UInt8) (p : BitVec 64)
    (ra : Int64) (R : Mem 64 → Prop) (hC : C.length = 256)
    (hdi : s.regs.rdi.toBitVec = p) (hc : SysV.Call 0 (Eq (C.At p) ⋆ R) ra s)
    (hr : Results (.ofNat 64 (result B).1) (.ofNat 64 (result B).2.1)
      (.ofNat 64 (result B).2.2) s) :
    Eventually (step1 exe)
      (fun st => st.pc = ra ∧
        SysV.Ret 0 (Eq ((resultContext C B).At p) ⋆ R) ra s st.data ∧
        st.data.regs.rax.toBitVec = .ofNat 64 (result B).1)
      ⟨s, (exe).addrOf 38⟩ := by
  refine eventually_weaken _ _ _ _ ?_ (return_exec s C p ra R hC hdi hc)
  rintro st ⟨hpc, hret, hax⟩
  refine ⟨hpc, ?_, by rw [hax]; exact hr.1⟩
  simpa only [hr.1, hr.2.1, hr.2.2, resultContext] using hret

/-- Total machine refinement to the pinned codec specification, including rejected inputs,
the exact result bytes, input/frame preservation and the System V return convention. -/
theorem decodeVarint_spec (C B : List UInt8) (p : BitVec 64) (ra : Int64)
    (R : Mem 64 → Prop) (hC : C.length = 256)
    (hB : B.length = (qwordAt C 11).toNat) :
    (exe).ProcSpec ((exe).addrOf 0) ra
      (fun s => SysV.Call 0 (Eq (C.At p) ⋆ (Eq (B.At (qwordAt C 10)) ⋆ R)) ra s ∧
        s.regs.rdi.toBitVec = p)
      (fun s t => SysV.Ret 0
        (Eq ((resultContext C B).At p) ⋆ (Eq (B.At (qwordAt C 10)) ⋆ R)) ra s t ∧
        t.regs.rax.toBitVec = .ofNat 64 (result B).1) := by
  rintro s ⟨hc, hdi⟩
  have hm := hc.2.2
  simp only [Reserve, Owned.zero, emp_sep] at hm
  refine eventually_trans _ _ _ _ (initialize_exec s C p _ hC hdi (swap hm)) ?_
  rintro ⟨t, pc⟩ ⟨hk, rfl, hsi, hdx, h8⟩
  have hc' := call_saved hk hc
  have hbmem := hc'.2.2
  simp only [Reserve, Owned.zero, emp_sep] at hbmem
  rw [sep_comm_l (Eq (C.At p)), sep_comm_l (RetCell ra t.regs.rsp.toBitVec)] at hbmem
  have hl : B.length < 2 ^ 64 := by rw [hB]; exact BitVec.isLt _
  have hend : t.regs.rdx.toBitVec = qwordAt C 10 + .ofNat 64 B.length := by
    simpa only [hB, BitVec.ofNat_toNat, BitVec.setWidth_eq] using hdx
  refine eventually_trans _ _ _ _ (body_exec t B (qwordAt C 10) _ hl hsi hend h8 hbmem) ?_
  rintro ⟨u, pc⟩ ⟨hu, rfl, hout⟩
  have hkeep := hu.trans hk
  have hdi' : u.regs.rdi.toBitVec = p :=
    (congrArg (fun t => t.regs.rdi.toBitVec) hkeep).trans hdi
  refine eventually_weaken _ _ _ _ ?_
    (finish_exec u C B p ra _ hC hdi' (call_saved hkeep hc) hout)
  rintro st ⟨hpc, hret, hax⟩
  exact ⟨hpc, ret_saved hkeep hret, hax⟩

end
end Libp2pAsm.X64.Varint
