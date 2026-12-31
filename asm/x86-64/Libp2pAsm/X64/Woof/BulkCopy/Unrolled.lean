import Libp2pAsm.X64.Woof.BulkCopy.Vector

/-! Adapted from snappy-asm e743c977 LiteralUnrolled (MIT), generalized over
the enclosing Program and its vector-block location. -/

namespace Libp2pAsm.X64.Woof.BulkCopy
open Kraken (WellFormedLayout)
open SnappyAsm.X64.Block (slice_length)
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

theorem next_address (base address : BitVec 64) (index offset : Nat)
    (current : base + .ofNat 64 (16*index) = address + .ofNat 64 offset) :
    base + .ofNat 64 (16*(index+1)) = address + .ofNat 64 (offset+16) := by
  rw [Nat.mul_add, Nat.mul_one, BitVec.ofNat_add, ← BitVec.add_assoc, current,
    BitVec.add_assoc, ← BitVec.ofNat_add]

theorem take_segments (B : List UInt8) (offset first second : Nat) :
    (B.drop offset).take first ++ (B.drop (offset+first)).take second =
      (B.drop offset).take (first+second) := by
  rw [← List.drop_drop, List.take_add]

section
variable {P : Program} [WellFormedLayout P]
local notation "exe" => Kraken.Program.toExecutable P

theorem vectors_exec (base count first : Nat) (indices : first+count ≤ 8)
    (code : ∀ j : Fin 8,
      P[base+2*j.val]? = some (vectorLoad (.ofNat (16*j.val))) ∧
      P[base+2*j.val+1]? = some (vectorStore (.ofNat (16*j.val))))
    (s : MachineData) (B head tail : List UInt8) (p q : BitVec 64)
    (R : Mem 64 → Prop) (offset : Nat)
    (room : offset+16*count ≤ B.length) (outRoom : 16*count ≤ tail.length)
    (inBound : B.length ≤ 2^64) (outBound : head.length+tail.length ≤ 2^64)
    (input : s.regs.r9.toBitVec + .ofNat 64 (16*first) = p + .ofNat 64 offset)
    (output : s.regs.rdx.toBitVec + .ofNat 64 (16*first) = q + .ofNat 64 head.length)
    (hm : s.dmem =⋆ Eq (B.At p) ⋆ (Eq ((head++tail).At q) ⋆ R)) :
    Eventually (step1 exe) (fun st => vectorSaved st.data = vectorSaved s ∧
      st.pc = (exe).addrOf (base+2*(first+count)) ∧
      st.data.dmem =⋆ Eq (B.At p) ⋆
        (Eq ((head++(B.drop offset).take (16*count)++tail.drop (16*count)).At q) ⋆ R))
      ⟨s, (exe).addrOf (base+2*first)⟩ := by
  induction count generalizing first s head tail offset with
  | zero =>
    refine Eventually.done _ ⟨rfl, by rw [Nat.add_zero], ?_⟩
    simpa only [Nat.mul_zero, List.take_zero, List.drop_zero, List.append_nil] using hm
  | succ count ih =>
    refine eventually_trans _ _ _ _
      (vector_pair (base+2*first) (.ofNat (16*first)) s B head tail p q R offset
        (code ⟨first, by omega⟩).1 (code ⟨first, by omega⟩).2 (by omega)
        (by omega) inBound outBound input output hm) ?_
    rintro ⟨u, pc⟩ ⟨saved, target, memory⟩
    have src : u.regs.r9.toBitVec = s.regs.r9.toBitVec :=
      congrArg (fun v => v.regs.r9.toBitVec) saved
    have dst : u.regs.rdx.toBitVec = s.regs.rdx.toBitVec :=
      congrArg (fun v => v.regs.rdx.toBitVec) saved
    have chunk := slice_length B offset 16 (by omega)
    have cursor : u.regs.r9.toBitVec + .ofNat 64 (16*(first+1)) =
        p + .ofNat 64 (offset+16) := by rw [src]; exact next_address _ _ _ _ input
    have dest : u.regs.rdx.toBitVec + .ofNat 64 (16*(first+1)) =
        q + .ofNat 64 (head++(B.drop offset).take 16).length := by
      rw [dst, List.length_append, chunk]; exact next_address _ _ _ _ output
    have position : pc = (exe).addrOf (base+2*(first+1)) := by
      simpa only [Nat.mul_add, Nat.mul_one, Nat.add_assoc] using target
    subst pc
    refine eventually_weaken _ _ _ _ ?_
      (ih (first+1) (by omega) u (head++(B.drop offset).take 16) (tail.drop 16)
        (offset+16) (by omega) (by simp only [List.length_drop]; omega)
        (by simp only [List.length_append, chunk, List.length_drop]; omega)
        cursor dest memory)
    rintro st ⟨keep, pc, memory⟩
    refine ⟨keep.trans saved, ?_, ?_⟩
    · simpa only [Nat.add_assoc, Nat.add_comm 1 count] using pc
    · have total : 16+16*count = 16*(count+1) := by omega
      simpa only [List.append_assoc, ← List.append_assoc ((B.drop offset).take 16),
        take_segments, List.drop_drop, total] using memory

end
end Libp2pAsm.X64.Woof.BulkCopy
