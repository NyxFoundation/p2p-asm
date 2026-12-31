import Libp2pAsm.X64.Woof.ObjectEncoding.Refinement
open Libp2pAsm.X64 Libp2pAsm.X64.Woof Libp2pAsm.X64.Woof.ObjectEncoding
open Kraken.X64 Kraken.X64.Stack Kraken.X64.SysV Std.ExtHashMap
namespace Libp2pAsm.X64.Woof.ObjectEncoding.Nonvacuity

set_option maxRecDepth 100000
local instance : Kraken.WellFormedLayout program where
  start := 0
  instrSize _ := 4
  instrSize_pos _ := by decide
  no_overflow := by decide +kernel
  unique_labels := by decide +kernel
def le8 (n : Nat) : List UInt8 := (List.range 8).map fun i => UInt8.ofNat (n / 256^i % 256)
def ctx (a : List (Nat × Nat)) : List UInt8 := (List.range 32).flatMap fun i => le8 ((a.lookup i).getD 0)
-- object and pieces alias the same two bytes; metadata present-empty
def C0 := ctx [(0,1),(10,0x1110),(11,2),(12,0),(13,0),(14,0x1110),(15,2),(16,3),(17,0x1112),(18,10)]
def B0 : List UInt8 := [0x6f,0x6b]
def W0 : List UInt8 := List.replicate 10 0xcc
def v0 : Libp2pAsm.Waggle.ObjectPieces := ⟨B0, some [], some B0⟩
def ra : Int64 := 0x7777
def raB : List UInt8 := Int.toBytes 8 ra.toBitVec.toInt
def M0 : Mem 64 := B0.At (0x1110 : BitVec 64)
def s0 : MachineData :=
  { regs := { rsp := 0x1008, rdi := 0x1010 }, dmem := (raB ++ (C0 ++ (B0 ++ (W0 ++ [])))).At 0x1008 }
theorem rv (p : BitVec 64) (B : List UInt8) (h : B.length < 2^64): ReadView (B.At p) p B := by
  refine ⟨([] : List UInt8).At (p + BitVec.ofNat 64 B.length), ?_⟩
  have := Mem.At_append_sep B [] p (by simp; omega)
  simpa using this
theorem rv0 (M : Mem 64) (p : BitVec 64) : ReadView M p [] := by
  refine ⟨M, ?_⟩
  have hz : (([]:List UInt8).At p : Mem 64) = ∅ := by first | rfl | (unfold List.At; rfl) | simp [List.At]
  have h : (Eq (([]:List UInt8).At p) : Mem 64 → Prop) = emp := by
    funext m; exact propext ⟨fun h => h ▸ hz.symm ▸ rfl, fun h => by rw [h, hz]⟩
  rw [h, emp_sep]
theorem pre0 : Call 0 (Eq (C0.At 0x1010) ⋆ (Eq M0 ⋆ (Eq (W0.At (qwordAt C0 17)) ⋆
     Eq (([]:List UInt8).At (0x111c : BitVec 64))))) ra s0 := by
  have l1 : raB.length = 8 := by decide +kernel
  have l2 : C0.length = 256 := by decide +kernel
  have l4 : W0.length = 10 := by decide +kernel
  have q2 : qwordAt C0 17 = 0x1112 := by decide +kernel
  refine ⟨by decide, rfl, ?_⟩
  simp only [Reserve, Owned.zero, emp_sep, q2]
  have h : Eq ((raB ++ (C0 ++ (B0 ++ (W0 ++ [])))).At (0x1008 : BitVec 64)) s0.dmem := rfl
  rw [Mem.At_append_sep raB _ _ (by simp [l1, l2, l4, B0]),
    Mem.At_append_sep C0 _ _ (by simp [l2, l4, B0]),
    Mem.At_append_sep B0 _ _ (by simp [l4, B0]),
    Mem.At_append_sep W0 _ _ (by simp [l4])] at h
  simp only [l1, l2, l4] at h
  exact h
set_option linter.defProp false in
/-- The final theorem executes from a satisfiable concrete caller state. -/
def concrete := end_to_end C0 W0 0x1010 M0 v0 ra (Eq (([]:List UInt8).At (0x111c : BitVec 64)))
  (by decide +kernel) ⟨by decide +kernel, ⟨by decide +kernel, by decide +kernel⟩, ⟨by decide +kernel, by decide +kernel⟩⟩
  ⟨by have q : qwordAt C0 10 = 0x1110 := by decide +kernel
      rw [q]; exact rv _ _ (by decide),
   rv0 _ _, by have q : qwordAt C0 (10+2*2) = 0x1110 := by decide +kernel
               show ReadView M0 (qwordAt C0 (10+2*2)) B0
               rw [q]; exact rv _ _ (by decide)⟩ (by decide +kernel) (by decide +kernel) s0 ⟨pre0, rfl⟩
example : Libp2pAsm.Waggle.encodeObjectPieces v0 = [18,2,0x6f,0x6b,26,0,34,2,0x6f,0x6b] := by decide +kernel
#print axioms concrete

end Libp2pAsm.X64.Woof.ObjectEncoding.Nonvacuity
