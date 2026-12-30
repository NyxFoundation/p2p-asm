import Libp2pAsm.X64.Common.Machine.Bits

namespace Libp2pAsm.X64.Varint.Encode

theorem digit_mask (v : BitVec 64) :
    v &&& 127#64 = BitVec.ofNat 64 (v.toNat % 128) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
  have h := Nat.and_two_pow_sub_one_eq_mod v.toNat 7
  change v.toNat &&& 127 = (v.toNat % 128) % 2 ^ 64
  rw [show v.toNat &&& 127 = v.toNat % 128 from h]
  exact (Nat.mod_eq_of_lt (by omega)).symm

theorem continuation_mask (v : Nat) :
    BitVec.ofNat 64 (v % 128) ||| 128#64 = BitVec.ofNat 64 (v % 128 + 128) := by
  rw [← BitVec.ofNat_or, Nat.or_comm]
  have h := Nat.two_pow_add_eq_or_of_lt (show v % 128 < 2 ^ 7 from Nat.mod_lt _ (by decide))
    (a := 1)
  simpa [Nat.add_comm] using congrArg (BitVec.ofNat 64) h.symm

theorem shift_seven (v : BitVec 64) :
    v >>> 7 = BitVec.ofNat 64 (v.toNat / 128) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
  have := v.isLt
  omega

theorem low_byte (v : Nat) :
    (BitVec.ofNat 64 v).extractLsb' 0 8 = (UInt8.ofNat v).toBitVec := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.extractLsb', Nat.mod_mod_of_dvd _ (show 256 ∣ 2 ^ 64 by decide)]

open Kraken (WellFormedLayout)
section
variable {P : Program} [WellFormedLayout P] {post : MachineState → Prop} {i : Nat}
  {s : MachineData} {g : Reg64s} {f : StatusFlags} {m : Mem 64}
local notation "exe" => Kraken.Program.toExecutable P
local notation "Runs" => Eventually (step1 exe) post

theorem shr7_step {a : Reg64}
    (hd : P[i]? = some (ins (.shr (.reg (.low a .W64)) (.imm8 (.int64 7)))))
    (h : ∀ f', Runs ⟨stateOf s (g.set64 a (g.get64 a >>> 7)) f' m,
      (exe).addrOf (i + 1)⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf i⟩ := by
  refine step_at hd ?_
  sym =>
  kstep 0
  tactic =>
  simp (config := { zetaDelta := true }) only
  intro af of
  simpa [Effects.All, stateOf, Reg64s.get64, Reg64s.set64, Reg64s.get, Reg.base, Reg.offset,
    BitVec.take, BitVec.drop] using h _

end
end Libp2pAsm.X64.Varint.Encode
