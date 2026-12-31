import Libp2pAsm.X64.Woof.BulkCopy.Memory
import Libp2pAsm.X64.Woof.BulkCopy.Program

/-! Adapted from snappy-asm e743c977 LiteralPair; its generic vector memory
theorems are imported from the pinned dependency. See its MIT LICENSE. -/

namespace Libp2pAsm.X64.Woof.BulkCopy
open Kraken (WellFormedLayout)
open Std.ExtHashMap
open SnappyAsm.X64.Block (slice_length replaceSlice_append)

def vectorSaved (s : MachineData) : MachineData :=
  {s with zmms := {s.zmms with zmm0 := zmmZero}, dmem := ∅}

section
variable {P : Program} [WellFormedLayout P]
local notation "exe" => Kraken.Program.toExecutable P

theorem vector_pair (index : Nat) (offset : Int64) (s : MachineData)
    (B head tail : List UInt8) (p q : BitVec 64) (R : Mem 64 → Prop) (start : Nat)
    (load : P[index]? = some (vectorLoad offset))
    (store : P[index+1]? = some (vectorStore offset))
    (room : start + 16 ≤ B.length) (outRoom : 16 ≤ tail.length)
    (inBound : B.length ≤ 2^64) (outBound : head.length + tail.length ≤ 2^64)
    (input : s.regs.r9.toBitVec + offset.toBitVec = p + .ofNat 64 start)
    (output : s.regs.rdx.toBitVec + offset.toBitVec = q + .ofNat 64 head.length)
    (hm : s.dmem =⋆ Eq (B.At p) ⋆ (Eq ((head ++ tail).At q) ⋆ R)) :
    Eventually (step1 exe) (fun st => vectorSaved st.data = vectorSaved s ∧
      st.pc = (exe).addrOf (index+2) ∧
      st.data.dmem =⋆ Eq (B.At p) ⋆
        (Eq ((head ++ (B.drop start).take 16 ++ tail.drop 16).At q) ⋆ R))
      ⟨s, (exe).addrOf index⟩ := by
  refine SnappyAsm.X64.Block.load_vector_step start load hm room inBound input ?_
  refine SnappyAsm.X64.Block.store_vector_step head.length ((B.drop start).take 16)
    store (swap hm) (by simp only [List.length_append]; omega)
    (by simpa only [List.length_append] using outBound) (slice_length B start 16 room)
    output (SnappyAsm.X64.Block.loaded_vector _ _) ?_
  intro m stored
  rw [replaceSlice_append head tail _ (by rw [slice_length B start 16 room]; exact outRoom),
    slice_length B start 16 room] at stored
  exact Eventually.done _ ⟨rfl, rfl, swap stored⟩

end
end Libp2pAsm.X64.Woof.BulkCopy
