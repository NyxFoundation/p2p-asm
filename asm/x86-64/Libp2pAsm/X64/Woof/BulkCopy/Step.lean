import Libp2pAsm.X64.Woof.BulkCopy.Byte

namespace Libp2pAsm.X64.Woof.BulkCopy
open Kraken (WellFormedLayout)
set_option maxHeartbeats 2000000

section
variable {P : Program} [WellFormedLayout P] {label : String → String} {done : String}
  {entry bulk finish : Nat} (layout : Layout P label done entry bulk finish)
include layout
local notation "exe" => Kraken.Program.toExecutable P

theorem step_nonempty (s : MachineData) (B W : List UInt8) (p q : BitVec 64)
    (R : Mem 64 → Prop) (room : 0 < B.length) (bound : B.length < 2^64)
    (size : W.length = B.length) (input : s.regs.r9.toBitVec = p)
    (output : s.regs.rdx.toBitVec = q) (count : s.regs.rsi.toBitVec = .ofNat 64 B.length)
    (hm : s.dmem =⋆ Eq (B.At p) ⋆ (Eq (W.At q) ⋆ R)) :
    Eventually (step1 exe) (fun st => ∃ n, 0 < n ∧ n ≤ B.length ∧
      BlockPost (P := P) entry s B W p q R n st) ⟨s, (exe).addrOf entry⟩ := by
  have countNat : s.regs.rsi.toNat = B.length := by
    change s.regs.rsi.toBitVec.toNat = _
    rw [count, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]
  have nonzero : s.regs.rsi.toBitVec ≠ 0#64 := by
    intro h; have := congrArg BitVec.toNat h
    change s.regs.rsi.toNat = 0 at this
    omega
  refine eventually_trans _ _ _ _ (dispatch layout s) ?_
  rintro ⟨u, pc⟩ ⟨f, rfl, cursor⟩
  by_cases large : 128 ≤ B.length
  · have cursor' : pc = (exe).addrOf (bulk+3) := by
      simpa only [target, countNat, show ¬ B.length < 128 by omega, ↓reduceIte] using cursor
    subst pc
    refine eventually_weaken _ _ _ _ ?_
      (block128 layout {s with status := f} B W p q R large bound size input output hm)
    intro st post; exact ⟨128, by decide, large, post⟩
  · by_cases medium : 16 ≤ B.length
    · have cursor' : pc = (exe).addrOf (bulk+26) := by
        simpa only [target, shortTarget, countNat, show B.length < 128 by omega,
          show ¬ B.length < 16 by omega, ↓reduceIte] using cursor
      subst pc
      refine eventually_weaken _ _ _ _ ?_
        (block16 layout {s with status := f} B W p q R medium bound size input output hm)
      intro st post; exact ⟨16, by decide, medium, post⟩
    · have cursor' : pc = (exe).addrOf (entry+3) := by
        simpa only [target, shortTarget, tailTarget, countNat,
          show B.length < 128 by omega, show B.length < 16 by omega,
          nonzero, ↓reduceIte] using cursor
      subst pc
      refine eventually_weaken _ _ _ _ ?_
        (byte_block layout {s with status := f} B W p q R room bound size input output hm)
      intro st post; exact ⟨1, by decide, by omega, post⟩

end
end Libp2pAsm.X64.Woof.BulkCopy
