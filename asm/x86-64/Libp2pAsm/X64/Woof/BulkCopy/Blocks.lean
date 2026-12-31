import Libp2pAsm.X64.Woof.BulkCopy.Advance
import Libp2pAsm.X64.Woof.BulkCopy.Guard

namespace Libp2pAsm.X64.Woof.BulkCopy
open Kraken (WellFormedLayout)
set_option maxHeartbeats 2000000

section
variable {P : Program} [WellFormedLayout P] {label : String → String} {done : String}
  {entry bulk finish : Nat} (layout : Layout P label done entry bulk finish)
local notation "exe" => Kraken.Program.toExecutable P

include layout in
theorem block128 (s : MachineData) (B W : List UInt8) (p q : BitVec 64) (R : Mem 64 → Prop)
    (room : 128 ≤ B.length) (bound : B.length < 2^64) (size : W.length = B.length)
    (input : s.regs.r9.toBitVec = p) (output : s.regs.rdx.toBitVec = q)
    (hm : s.dmem =⋆ Eq (B.At p) ⋆ (Eq (W.At q) ⋆ R)) :
    Eventually (step1 exe) (BlockPost (P := P) entry s B W p q R 128)
      ⟨s, (exe).addrOf (bulk+3)⟩ := by
  refine eventually_trans _ _ _ _
    (vectors_exec (bulk+3) 8 0 (by decide) layout.vectorCode s B [] W p q R 0
      (by omega) (by omega) (by omega) (by simp; omega)
      (by simpa only [Nat.mul_zero, BitVec.add_zero] using input)
      (by simpa only [Nat.mul_zero, List.length_nil, BitVec.add_zero] using output)
      hm) ?_
  rintro ⟨u, pc⟩ ⟨saved, target, memory⟩
  change pc = (exe).addrOf (bulk+19) at target
  subst pc
  exact after_vectors s u B W p q R 128 (bulk+19) entry (label "copy") saved input output
    (by simpa only [List.drop_zero, List.nil_append, Nat.zero_add, Nat.mul_zero] using memory)
    (layout.bulkInstr 19 rfl) (layout.bulkInstr 20 rfl) (layout.bulkInstr 21 rfl)
    (layout.bulkInstr 22 rfl) layout.findEntry

include layout in
theorem block16 (s : MachineData) (B W : List UInt8) (p q : BitVec 64) (R : Mem 64 → Prop)
    (room : 16 ≤ B.length) (bound : B.length < 2^64) (size : W.length = B.length)
    (input : s.regs.r9.toBitVec = p) (output : s.regs.rdx.toBitVec = q)
    (hm : s.dmem =⋆ Eq (B.At p) ⋆ (Eq (W.At q) ⋆ R)) :
    Eventually (step1 exe) (BlockPost (P := P) entry s B W p q R 16)
      ⟨s, (exe).addrOf (bulk+26)⟩ := by
  refine eventually_trans _ _ _ _
    (vector_pair (bulk+26) 0 s B [] W p q R 0 (layout.bulkInstr 26 rfl)
      (layout.bulkInstr 27 rfl) (by omega) (by omega) (by omega) (by simp; omega)
      (by simpa only [Int64.toBitVec_zero, BitVec.add_zero] using input)
      (by simpa only [Int64.toBitVec_zero, List.length_nil, BitVec.add_zero] using output)
      hm) ?_
  rintro ⟨u, pc⟩ ⟨saved, target, memory⟩
  change pc = (exe).addrOf (bulk+28) at target
  subst pc
  exact after_vectors s u B W p q R 16 (bulk+28) entry (label "copy") saved input output
    (by simpa only [List.drop_zero, List.nil_append] using memory)
    (layout.bulkInstr 28 rfl) (layout.bulkInstr 29 rfl) (layout.bulkInstr 30 rfl)
    (layout.bulkInstr 31 rfl) layout.findEntry

end
end Libp2pAsm.X64.Woof.BulkCopy
