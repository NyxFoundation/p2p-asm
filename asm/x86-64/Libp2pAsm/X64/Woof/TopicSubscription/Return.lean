module

public import Libp2pAsm.X64.Woof.TopicSubscription.Program
public import Libp2pAsm.X64.Common.Machine.Steps
public import Kraken.X64.SysV

@[expose] public section

namespace Libp2pAsm.X64.Woof.TopicSubscription

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.Stack Kraken.X64.SysV
open Std.ExtHashMap

def writeResults (C : List UInt8) (a c w : BitVec 64) : List UInt8 :=
  setQword (setQword (setQword C 10 a) 11 c) 12 w

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

/-- Publish the three result words, return, and preserve the SysV caller's frame. -/
theorem return_exec (s : MachineData) (C : List UInt8) (p : BitVec 64)
    (ra : Int64) (R : Mem 64 → Prop) (hC : C.length = 256)
    (hdi : s.regs.rdi.toBitVec = p) (hcall : SysV.Call 0 (Eq (C.At p) ⋆ R) ra s) :
    Eventually (step1 exe)
      (fun st => st.pc = ra ∧
        SysV.Ret 0 (Eq ((writeResults C s.regs.rax.toBitVec s.regs.r10.toBitVec
          s.regs.r11.toBitVec).At p) ⋆ R) ra s st.data ∧
        st.data.regs.rax = s.regs.rax)
      ⟨s, (exe).addrOf 213⟩ := by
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
  refine ⟨rfl, ⟨?_, hdf, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩, rfl⟩
  · rfl
  · simp only [Owned.zero, emp_sep]
    exact Owned.intro (swap hm3) (Int.toBytes_length _ _)

end
end Libp2pAsm.X64.Woof.TopicSubscription
