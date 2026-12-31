import Libp2pAsm.X64.Woof.BulkCopy.Step

namespace Libp2pAsm.X64.Woof.BulkCopy
open Kraken (WellFormedLayout)
open ProofChunks (Kept)
set_option maxHeartbeats 200000

section
variable {P : Program} [WellFormedLayout P] {label : String → String} {done : String}
  {entry bulk finish : Nat} (layout : Layout P label done entry bulk finish)
include layout
local notation "exe" => Kraken.Program.toExecutable P

/-- Total copy, including zero length, with an arbitrary disjoint memory frame. -/
theorem exec (B W : List UInt8) (p q : BitVec 64) (R : Mem 64 → Prop)
    (s : MachineData) (hb : B.length < 2^64) (hw : W.length = B.length)
    (h9 : s.regs.r9.toBitVec = p) (hdx : s.regs.rdx.toBitVec = q)
    (hsi : s.regs.rsi.toBitVec = BitVec.ofNat 64 B.length)
    (hm : s.dmem =⋆ Eq (B.At p) ⋆ (Eq (W.At q) ⋆ R)) :
    Eventually (step1 exe)
      (fun st => Kept s st.data ∧ st.pc = (exe).addrOf finish ∧
        st.data.regs.r8 = s.regs.r8 ∧
        st.data.regs.rdx.toBitVec = q + BitVec.ofNat 64 B.length ∧
        st.data.dmem =⋆ Eq (B.At p) ⋆ (Eq (B.At q) ⋆ R))
      ⟨s, (exe).addrOf entry⟩ := by
  generalize length : B.length = size at *
  induction size using Nat.strongRecOn generalizing B W p q R s with
  | ind size ih =>
    subst size
    by_cases zero : B.length = 0
    · have empty : B = [] := List.eq_nil_of_length_eq_zero zero
      subst B
      have outEmpty : W = [] := List.eq_nil_of_length_eq_zero hw
      subst W
      refine eventually_weaken _ _ _ _ ?_ (dispatch layout s)
      rintro ⟨u, cursor⟩ ⟨f, rfl, pc⟩
      refine ⟨(ProofChunks.Unwritten.refl s).1, ?_, rfl, ?_, hm⟩
      · simpa [target, shortTarget, tailTarget, show s.regs.rsi.toNat = 0 from
          congrArg BitVec.toNat hsi, hsi] using pc
      · simpa using hdx
    · refine eventually_trans _ _ _ _
        (step_nonempty layout s B W p q R (by omega) (by omega) (by omega) h9 hdx hsi hm) ?_
      rintro ⟨u, pc⟩ ⟨n, positive, room, keep, cursor, r8, memory, src, dst, count⟩
      change pc = (exe).addrOf entry at cursor
      subst pc
      have remaining : u.regs.rsi.toBitVec = .ofNat 64 (B.drop n).length := by
        rw [count, hsi, List.length_drop,
          BitVec.ofNat_sub_ofNat_of_le _ _ (by omega) (by omega)]
      have submem := split_memory B W p q R n room (by omega) hw memory
      change u.regs.r9.toBitVec = p + BitVec.ofNat 64 n at src
      change u.regs.rdx.toBitVec = q + BitVec.ofNat 64 n at dst
      have recurse :=  ih (B.drop n).length (by simp only [List.length_drop]; omega)
        (B.drop n) (W.drop n) (p + BitVec.ofNat 64 n) (q + BitVec.ofNat 64 n)
        (Eq ((B.take n).At p) ⋆ (Eq ((B.take n).At q) ⋆ R)) u
      have recurse1 := recurse src
      have recurse2 := recurse1 dst
      have recurse3 := recurse2 submem
      have recurse4 := recurse3 rfl
        (by simp only [List.length_drop]; omega)
        (by simp only [List.length_drop]; omega) remaining
      refine eventually_weaken _ _ _ _ ?_ recurse4
      rintro st ⟨kept, pc, out8, outDst, result⟩
      refine ⟨keep.trans kept, pc, out8.trans r8, ?_,
        join_memory B p q R n room (by omega) result⟩
      rw [outDst, BitVec.add_assoc, ← BitVec.ofNat_add, List.length_drop]
      congr 1
      congr 1
      omega

end
end Libp2pAsm.X64.Woof.BulkCopy
