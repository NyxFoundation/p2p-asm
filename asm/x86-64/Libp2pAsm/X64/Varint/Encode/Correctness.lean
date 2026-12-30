import Libp2pAsm.X64.Varint.Encode.Initialize

namespace Libp2pAsm.X64.Varint.Encode

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.Stack Kraken.X64.SysV
open Std.ExtHashMap

theorem call_after {s t : MachineData} {P Q : Mem 64 → Prop} {ra : Int64}
    (h : saved t = saved s) (hc : SysV.Call 0 P ra s)
    (hm : t.dmem =⋆ RetCell ra s.regs.rsp.toBitVec ⋆ Q) : SysV.Call 0 Q ra t := by
  have hsp : t.regs.rsp = s.regs.rsp := congrArg (fun v => v.regs.rsp) h
  have hdf := congrArg MachineData.df h
  change t.df = s.df at hdf
  refine ⟨?_, hdf.trans hc.2.1, ?_⟩
  · simpa only [EntryAligned, hsp] using hc.1
  · simpa only [Reserve, Owned.zero, emp_sep, hsp] using hm

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

theorem finish_exec (initial s : MachineData) (C : List UInt8) (p : BitVec 64)
    (ra : Int64) (R : Mem 64 → Prop) (count : Nat) (hC : C.length = 256)
    (hdi : s.regs.rdi.toBitVec = p) (hc : SysV.Call 0 (Eq (C.At p) ⋆ R) ra s)
    (hk : saved s = saved initial) (ha : s.regs.rax = 0) (hb : s.regs.r11 = 0)
    (hn : s.regs.r10.toBitVec = .ofNat 64 count) :
    Eventually (step1 exe)
      (fun st => st.pc = ra ∧
        SysV.Ret 0 (Eq ((resultContext C count).At p) ⋆ R) ra initial st.data ∧
        st.data.regs.rax = 0) ⟨s, (exe).addrOf 20⟩ := by
  refine eventually_weaken _ _ _ _ ?_ (return_exec s C p ra R hC hdi hc)
  rintro st ⟨hpc, hret, hax⟩
  refine ⟨hpc, ?_, hax.trans ha⟩
  have hr := ret_saved hk hret
  simpa only [ha, hb, hn, resultContext, show (0 : UInt64).toBitVec = 0#64 from rfl] using hr

theorem encodeVarint_of_encoding (C B bytes : List UInt8) (p : BitVec 64)
    (ra : Int64) (R : Mem 64 → Prop) (hC : C.length = 256) (hB : B.length = 10)
    (he : encode (qwordAt C 10) = .ok bytes) :
    (exe).ProcSpec ((exe).addrOf 0) ra
      (fun s => SysV.Call 0 (Eq (C.At p) ⋆ (Eq (B.At (qwordAt C 11)) ⋆ R)) ra s ∧
        s.regs.rdi.toBitVec = p)
      (fun s t => SysV.Ret 0 (Eq ((resultContext C bytes.length).At p) ⋆
        (Eq ((bytes ++ B.drop bytes.length).At (qwordAt C 11)) ⋆ R)) ra s t ∧
        t.regs.rax = 0) := by
  rintro s ⟨hc, hdi⟩
  have hm := hc.2.2
  simp only [Reserve, Owned.zero, emp_sep] at hm
  refine eventually_trans _ _ _ _ (initialize_exec s C p _ hC hdi (swap hm)) ?_
  rintro ⟨t, pc⟩ ⟨ht, htmem, rfl, hsi, hdx, hcount⟩
  have hmloop := hm
  rw [sep_comm_l (Eq (C.At p)), sep_comm_l (RetCell ra s.regs.rsp.toBitVec)] at hmloop
  rw [← htmem] at hmloop
  have hb := (encode_minimal _ _ he).2.1
  refine eventually_trans _ _ _ _
    (encode_loop 10 (qwordAt C 10) bytes B (qwordAt C 11) _ t he
      (by omega) (by omega) hsi hdx hmloop) ?_
  rintro ⟨u, pc⟩ ⟨hu, rfl, hout, ha, hz, hn⟩
  have hk := hu.trans ht
  have hmret := swap hout
  rw [sep_comm_l (Eq ((bytes ++ B.drop bytes.length).At (qwordAt C 11)))] at hmret
  have hcall := call_after hk hc hmret
  have hdi' : u.regs.rdi.toBitVec = p :=
    (congrArg (fun v => v.regs.rdi.toBitVec) hk).trans hdi
  have hn' : u.regs.r10.toBitVec = .ofNat 64 bytes.length := by
    rw [hn, hcount]
    exact BitVec.zero_add _
  exact finish_exec s u C p ra _ bytes.length hC hdi' hcall hk ha hz hn'

/-- Total machine refinement for every u64 input, exact output and length,
unchanged unused bytes/context/frame, and a System V return with status zero. -/
theorem encodeVarint_spec (C B : List UInt8) (p : BitVec 64) (ra : Int64)
    (R : Mem 64 → Prop) (hC : C.length = 256) (hB : B.length = 10) :
    (exe).ProcSpec ((exe).addrOf 0) ra
      (fun s => SysV.Call 0 (Eq (C.At p) ⋆ (Eq (B.At (qwordAt C 11)) ⋆ R)) ra s ∧
        s.regs.rdi.toBitVec = p)
      (fun s t => ∃ bytes, encode (qwordAt C 10) = .ok bytes ∧
        0 < bytes.length ∧ bytes.length ≤ 10 ∧
        SysV.Ret 0 (Eq ((resultContext C bytes.length).At p) ⋆
          (Eq ((bytes ++ B.drop bytes.length).At (qwordAt C 11)) ⋆ R)) ra s t ∧
        t.regs.rax = 0) := by
  obtain ⟨bytes, he, hp, hl⟩ := encode_total (qwordAt C 10)
  rintro s hs
  refine eventually_weaken _ _ _ _ ?_
    (encodeVarint_of_encoding C B bytes p ra R hC hB he s hs)
  rintro st ⟨hpc, hr, ha⟩
  exact ⟨hpc, bytes, he, hp, hl, hr, ha⟩

end
end Libp2pAsm.X64.Varint.Encode
