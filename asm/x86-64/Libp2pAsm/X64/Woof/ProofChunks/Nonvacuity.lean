import Libp2pAsm.X64.Woof.ProofChunks.Refinement
open Libp2pAsm.X64 Libp2pAsm.X64.Woof Libp2pAsm.X64.Woof.ProofChunks
open Kraken.X64 Kraken.X64.Stack Kraken.X64.SysV Std.ExtHashMap
namespace Libp2pAsm.X64.Woof.ProofChunks.Nonvacuity

set_option maxRecDepth 100000
local instance : Kraken.WellFormedLayout program where
  start := 0
  instrSize _ := 4
  instrSize_pos _ := by decide
  no_overflow := by decide +kernel
  unique_labels := by decide +kernel
def le8 (n : Nat) : List UInt8 := (List.range 8).map fun i => UInt8.ofNat (n / 256^i % 256)
def ctx (a : List (Nat × Nat)) : List UInt8 := (List.range 32).flatMap fun i => le8 ((a.lookup i).getD 0)
-- A 65-byte proof exercises a remainder and an exactly sized descriptor buffer.
def C0 := ctx [(0,1),(11,65),(12,0x1110),(13,1024)]
def proof : List UInt8 := List.replicate 65 9
def W0 : List UInt8 := List.replicate 1024 0xcc
def ra : Int64 := 0x7777
def raB : List UInt8 := Int.toBytes 8 ra.toBitVec.toInt
def s0 : MachineData :=
  { regs := { rsp := 0x1008, rdi := 0x1010 }, dmem := (raB ++ (C0 ++ (W0 ++ []))).At 0x1008 }
theorem pre0 : Call 0 (Eq (C0.At 0x1010) ⋆ (Eq (W0.At (qwordAt C0 12)) ⋆
     Eq (([]:List UInt8).At (0x1510 : BitVec 64)))) ra s0 := by
  have l1 : raB.length = 8 := by decide +kernel
  have l2 : C0.length = 256 := by decide +kernel
  have l4 : W0.length = 1024 := by decide +kernel
  have q2 : qwordAt C0 12 = 0x1110 := by decide +kernel
  refine ⟨by decide, rfl, ?_⟩
  simp only [Reserve, Owned.zero, emp_sep, q2]
  have h : Eq ((raB ++ (C0 ++ (W0 ++ []))).At (0x1008 : BitVec 64)) s0.dmem := rfl
  rw [Mem.At_append_sep raB _ _ (by simp [l1, l2, l4]),
    Mem.At_append_sep C0 _ _ (by simp [l2, l4]),
    Mem.At_append_sep W0 _ _ (by simp [l4])] at h
  simp only [l1, l2, l4] at h
  exact h
set_option linter.defProp false in
/-- The final theorem executes from a satisfiable concrete caller state. -/
def concrete := end_to_end C0 W0 proof 0x1010 ra (Eq (([]:List UInt8).At (0x1510 : BitVec 64)))
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) s0 ⟨pre0, rfl⟩
#print axioms concrete

end Libp2pAsm.X64.Woof.ProofChunks.Nonvacuity
