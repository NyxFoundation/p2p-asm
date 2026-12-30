import Libp2pAsm.X64.Common.Machine.Bytes

namespace Libp2pAsm.X64.Varint.Encode

open Kraken (WellFormedLayout)
open Std.ExtHashMap

theorem byte_bytes (b : UInt8) : Int.toBytes 1 b.toBitVec.toInt = [b] := by
  simp only [Int.toBytes, Int.take, BitVec.toInt_eq_toNat_bmod]
  change [UInt8.ofNat ((Int.bmod (b.toNat : Int) 256) % (256 : Nat)).toNat] = [b]
  rw [Int.bmod_emod]
  congr 1
  apply UInt8.toNat_inj.mp
  simp only [UInt8.toNat_ofNat']
  have := b.toNat_lt
  omega

theorem head_sep {m : Mem 64} {old : UInt8} {tail : List UInt8}
    {p : BitVec 64} {R : Mem 64 → Prop}
    (hm : m =⋆ Eq ((old :: tail).At p) ⋆ R) (hl : tail.length + 1 ≤ 2 ^ 64) :
    m =⋆ Eq ([old].At p) ⋆ (Eq (tail.At (p + 1#64)) ⋆ R) := by
  change m =⋆ Eq (([old] ++ tail).At p) ⋆ R at hm
  rw [Mem.At_append_sep _ _ _ (by simp only [List.length_cons, List.length_nil]; omega),
    sep_assoc] at hm
  exact hm

theorem join_head {m : Mem 64} {b : UInt8} {tail : List UInt8}
    {p : BitVec 64} {R : Mem 64 → Prop}
    (hm : m =⋆ Eq ([b].At p) ⋆ (Eq (tail.At (p + 1#64)) ⋆ R))
    (hl : tail.length + 1 ≤ 2 ^ 64) : m =⋆ Eq ((b :: tail).At p) ⋆ R := by
  change m =⋆ Eq (([b] ++ tail).At p) ⋆ R
  rw [Mem.At_append_sep _ _ _ (by simp only [List.length_cons, List.length_nil]; omega),
    sep_assoc]
  exact hm

section
variable {P : Program} [WellFormedLayout P] {post : MachineState → Prop} {i : Nat}
  {s : MachineData} {g : Reg64s} {f : StatusFlags} {m : Mem 64}
  {old : UInt8} {tail : List UInt8} {p : BitVec 64} {R : Mem 64 → Prop}
local notation "exe" => Kraken.Program.toExecutable P
local notation "Runs" => Eventually (step1 exe) post

/-- A byte store preserves every other byte of the owned output and its frame. -/
theorem store_head_step {a : Reg64} {d : Int64} (b : UInt8)
    (hd : P[i]? = some (.instr (.regular .W64 .W8
      (.mov (.mem (at_ a d)) (.reg .al)))))
    (hm : m =⋆ Eq ((old :: tail).At p) ⋆ R) (hl : tail.length + 1 ≤ 2 ^ 64)
    (ha : g.get64 a + d.toBitVec = p) (hv : g.get .al = b.toBitVec)
    (h : ∀ m', (m' =⋆ Eq ((b :: tail).At p) ⋆ R) →
      Runs ⟨stateOf s g f m', (exe).addrOf (i + 1)⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf i⟩ := by
  refine step_at hd ?_
  simp only [Directive.interp, Instr.interp, Effects.All,
    Operation.interp, Operand.interp, RegOrMem.interp, MachineData.set, stateOf, hv]
  change (MachineData.store (stateOf s g f m) _ b.toBitVec _).All _
  have hp := addr_eq _ _ d ha
  letI := (exe).labels
  letI : AddressSize := ⟨.W64⟩
  change ((at_ a d).interp g ((exe).addrOf i...(exe).addrOf (i + 1))).zeroExtend 64 = p at hp
  rw [hp, store_sep (stateOf s g f m) p .W8 b.toBitVec _ [old] _
    (head_sep hm hl) rfl, Effects.All_require_write_access]
  have hout := Mem.storeInt_sep p 1 [old] _ m ⟨head_sep hm hl, rfl⟩ b.toBitVec.toInt
  rw [byte_bytes] at hout
  exact h _ (join_head hout hl)

end
end Libp2pAsm.X64.Varint.Encode
