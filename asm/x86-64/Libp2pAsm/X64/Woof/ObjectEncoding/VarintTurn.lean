import Libp2pAsm.X64.Woof.ObjectEncoding.VarintWrite

namespace Libp2pAsm.X64.Woof.ObjectEncoding
open Kraken (WellFormedLayout)
open Std.ExtHashMap
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def shifted (s : MachineData) (n : Nat) (f : StatusFlags) : MachineData :=
  { s with
    regs := { s.regs with
      rax := ⟨BitVec.ofNat 64 (n/128)⟩
      r10 := ⟨BitVec.ofNat 64 n &&& 127#64⟩ }
    status := f }

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

theorem varint_head (s : MachineData) (n : Nat) (hn : n < 2^64)
    (ha : s.regs.rax.toBitVec = BitVec.ofNat 64 n) :
    Eventually (step1 exe)
      (fun st => ∃ f, st = ⟨shifted s n f, (exe).addrOf (if n < 128 then 152 else 148)⟩)
      ⟨s, (exe).addrOf 142⟩ := by
  refine label_step rfl ?_
  refine move_step rfl ha ?_
  refine and_const_step rfl ?_; intro f
  refine shr7_step rfl ?_; intro f'
  refine test_step rfl (v := BitVec.ofNat 64 (n/128)) ?_ ?_
  · change s.regs.rax.toBitVec >>> 7 = _; rw [ha, shr7_nat n hn]
  intro f'' hz
  refine jz_step 152 rfl rfl hz ?_ ?_
  · intro h
    have hn' : n < 128 := by have := congrArg BitVec.toNat h; simp at this; omega
    refine Eventually.done _ ⟨f'', ?_⟩
    simp [shifted, stateOf, Reg64s.get64, Reg64s.set64, ha, shr7_nat n hn, hn']
  · intro h
    have hn' : ¬ n < 128 := by intro hn'; apply h; simp [Nat.div_eq_of_lt hn']
    refine Eventually.done _ ⟨f'', ?_⟩
    simp [shifted, stateOf, Reg64s.get64, Reg64s.set64, ha, shr7_nat n hn, hn']

theorem varint_turn (s : MachineData) (n : Nat) (W : List UInt8) (q : BitVec 64)
    (R : Mem 64 → Prop) (hn : n < 2^64) (hw : 0 < W.length) (hl : W.length ≤ 2^64)
    (ha : s.regs.rax.toBitVec = BitVec.ofNat 64 n) (hdx : s.regs.rdx.toBitVec = q)
    (hm : s.dmem =⋆ Eq (W.At q) ⋆ R) :
    Eventually (step1 exe)
      (fun st => ∃ f m, st = ⟨advanced (shifted s n f) (digit n) f m,
          (exe).addrOf (if n < 128 then 155 else 142)⟩ ∧
        m =⋆ Eq ((digit n :: W.drop 1).At q) ⋆ R) ⟨s, (exe).addrOf 142⟩ := by
  refine eventually_trans _ _ _ _ (varint_head s n hn ha) ?_
  rintro _ ⟨f, rfl⟩
  by_cases h : n < 128
  · simp only [h, ↓reduceIte]
    refine eventually_weaken _ _ _ _ ?_ (write_last (shifted s n f) (digit n) W q R hw hl hdx ?_ hm)
    · rintro _ ⟨f', m, rfl, hm'⟩; exact ⟨f', m, rfl, hm'⟩
    · change BitVec.ofNat 64 n &&& 127#64 = _
      rw [masked n hn]; simp [digit, h, Nat.mod_eq_of_lt h]; congr 1; omega
  · simp only [h, ↓reduceIte]
    refine eventually_weaken _ _ _ _ ?_ (write_more (shifted s n f) (digit n) W q R hw hl hdx ?_ hm)
    · rintro _ ⟨f', m, rfl, hm'⟩; exact ⟨f', m, rfl, hm'⟩
    · change (BitVec.ofNat 64 n &&& 127#64) ||| 128#64 = _
      rw [continued n hn]; simp [digit, h]; congr 1; omega

end
end Libp2pAsm.X64.Woof.ObjectEncoding
