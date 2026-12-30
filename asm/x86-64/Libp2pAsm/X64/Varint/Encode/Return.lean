import Libp2pAsm.X64.Varint.Encode.Program
import Libp2pAsm.X64.Varint.Return

namespace Libp2pAsm.X64.Varint.Encode

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.Stack Kraken.X64.SysV
open Std.ExtHashMap

def resultContext (C : List UInt8) (count : Nat) : List UInt8 :=
  Varint.writeResults C 0#64 (.ofNat 64 count) 0#64

theorem context_preserved (C : List UInt8) (count j : Nat) (hC : C.length = 256)
    (h10 : j ≠ 10) (h11 : j ≠ 11) (h12 : j ≠ 12) :
    qwordAt (resultContext C count) j = qwordAt C j := by
  have l1 := length_setQword (B := C) (j := 10) 0#64 (by omega)
  have l2 := length_setQword (B := setQword C 10 0#64) (j := 11)
    (.ofNat 64 count) (by omega)
  unfold resultContext Varint.writeResults
  rw [qwordAt_setQword_ne _ (by rw [l2, l1, hC]; decide) (by omega),
    qwordAt_setQword_ne _ (by rw [l1, hC]; decide) (by omega),
    qwordAt_setQword_ne _ (by omega) (by omega)]

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

theorem return_exec (s : MachineData) (C : List UInt8) (p : BitVec 64)
    (ra : Int64) (R : Mem 64 → Prop) (hC : C.length = 256)
    (hdi : s.regs.rdi.toBitVec = p) (hcall : SysV.Call 0 (Eq (C.At p) ⋆ R) ra s) :
    Eventually (step1 exe)
      (fun st => st.pc = ra ∧ SysV.Ret 0
        (Eq ((Varint.writeResults C s.regs.rax.toBitVec s.regs.r10.toBitVec
          s.regs.r11.toBitVec).At p) ⋆ R) ra s st.data ∧ st.data.regs.rax = s.regs.rax)
      ⟨s, (exe).addrOf 20⟩ := by
  obtain ⟨_, hdf, hm⟩ := hcall
  simp only [Owned.zero, emp_sep] at hm
  have hmC := swap hm
  have l1 := length_setQword (B := C) (j := 10) s.regs.rax.toBitVec (by omega)
  have l2 := length_setQword (B := setQword C 10 s.regs.rax.toBitVec) (j := 11)
    s.regs.r10.toBitVec (by omega)
  refine label_step rfl ?_
  refine store_step (v := s.regs.rax.toBitVec) 10 rfl hmC (by omega) (by omega)
    (by change s.regs.rdi.toBitVec + 80#64 = p + 80#64; rw [hdi]) rfl ?_
  intro m1 hm1
  refine store_step (v := s.regs.r10.toBitVec) 11 rfl hm1 (by omega) (by omega)
    (by change s.regs.rdi.toBitVec + 88#64 = p + 88#64; rw [hdi]) rfl ?_
  intro m2 hm2
  refine store_step (v := s.regs.r11.toBitVec) 12 rfl hm2 (by omega) (by omega)
    (by change s.regs.rdi.toBitVec + 96#64 = p + 96#64; rw [hdi]) rfl ?_
  intro m3 hm3
  refine ret_step rfl (swap hm3) ?_
  refine ⟨rfl, ⟨rfl, hdf, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩, rfl⟩
  simp only [Owned.zero, emp_sep]
  exact Owned.intro (swap hm3) (Int.toBytes_length _ _)

end
end Libp2pAsm.X64.Varint.Encode
