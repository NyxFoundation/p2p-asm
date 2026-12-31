import Libp2pAsm.X64.Woof.ObjectDecoding.Refinement
open Libp2pAsm.X64 Libp2pAsm.X64.Woof Libp2pAsm.X64.Woof.ObjectDecoding
open Kraken.X64 Kraken.X64.Stack Kraken.X64.SysV Std.ExtHashMap
namespace Libp2pAsm.X64.Woof.ObjectDecoding.Nonvacuity

set_option maxRecDepth 100000
local instance : Kraken.WellFormedLayout program where
  start := 0
  instrSize _ := 4
  instrSize_pos _ := by decide
  no_overflow := by decide +kernel
  unique_labels := by decide +kernel
def le8 (n : Nat) : List UInt8 := (List.range 8).map fun i => UInt8.ofNat (n / 256^i % 256)
def ctx (a : List (Nat × Nat)) : List UInt8 := (List.range 32).flatMap fun i => le8 ((a.lookup i).getD 0)
def C0 := ctx [(0,1),(2,0x1110),(3,848),(10,0x1460),(11,8),(12,0x1468),(13,48)]
def B0 : List UInt8 := [18,1,9,34,0,34,1,7]
def S0 : List UInt8 := List.replicate 848 0xcc
def W0 : List UInt8 := List.replicate 48 0xcc
def ra : Int64 := 0x7777
def raB : List UInt8 := Int.toBytes 8 ra.toBitVec.toInt
def I0 : Input := ⟨C0, B0, 0x1010⟩
example : guardStatus C0 = 0 := by decide +kernel
def s0 : MachineData :=
  { regs := { rsp := 0x1008, rdi := 0x1010 }, dmem := (raB ++ (C0 ++ (S0 ++ (B0 ++ (W0 ++ []))))).At 0x1008 }
theorem dec0 : (Libp2pAsm.Waggle.Objects.decode B0).toOption = some ⟨⟨2,1⟩, none, some ⟨7,1⟩⟩ := by rfl
theorem pre0 : Call 0 (Eq (C0.At 0x1010) ⋆ dataFrame I0 S0 W0 (Eq (([]:List UInt8).At (0x1498 : BitVec 64)))) ra s0 := by
  have l1 : raB.length = 8 := by decide +kernel
  have l2 : C0.length = 256 := by decide +kernel
  have l3 : S0.length = 848 := by decide +kernel
  have l4 : W0.length = 48 := by decide +kernel
  have q0 : qwordAt C0 2 = 0x1110 := by decide +kernel
  have q1 : qwordAt C0 10 = 0x1460 := by decide +kernel
  have q2 : qwordAt C0 12 = 0x1468 := by decide +kernel
  have g : guardStatus I0.context = 0 := by decide +kernel
  have hd : ∃ p, Libp2pAsm.Waggle.Objects.decode I0.bytes = .ok p := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ := hd
  refine ⟨by decide, rfl, ?_⟩
  simp only [Reserve, Owned.zero, emp_sep, dataFrame, g, ↓reduceIte, outputFrame, hp, Input.scratch, Input.base]
  have h : Eq ((raB ++ (C0 ++ (S0 ++ (B0 ++ (W0 ++ []))))).At (0x1008 : BitVec 64)) s0.dmem := rfl
  rw [Mem.At_append_sep raB _ _ (by simp [l1, l2, l3, l4, B0]),
    Mem.At_append_sep C0 _ _ (by simp [l2, l3, l4, B0]),
    Mem.At_append_sep S0 _ _ (by simp [l3, l4, B0]),
    Mem.At_append_sep B0 _ _ (by simp [l4, B0]),
    Mem.At_append_sep W0 _ _ (by simp [l4])] at h
  simp only [l1, l2, l3, l4] at h
  change (_ ⋆ (_ ⋆ (Eq (S0.At (qwordAt C0 2)) ⋆ (Eq (B0.At (qwordAt C0 10)) ⋆ (Eq (W0.At (qwordAt C0 12)) ⋆ _))))) _
  rw [q0, q1, q2]
  exact h
set_option linter.defProp false in
/-- The final theorem executes from a satisfiable concrete caller state. -/
def concrete := end_to_end I0 S0 W0 ra (Eq (([]:List UInt8).At (0x1498 : BitVec 64)))
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (fun _ => by decide +kernel) s0 ⟨pre0, rfl⟩
example : view (updatedOutput I0 W0) B0 = ⟨[9], none, some [7]⟩ := by rfl
#print axioms concrete

end Libp2pAsm.X64.Woof.ObjectDecoding.Nonvacuity
