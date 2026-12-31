import Libp2pAsm.X64.Woof.ObjectEncoding.GeometryInput

namespace Libp2pAsm.X64.Woof.ObjectEncoding
open Kraken (WellFormedLayout)
open ProofChunks (Unwritten)
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem range_matches (C : List UInt8) (j : Nat)
    (ho : (qwordAt C 17).toNat + bodySize C < 2^64) :
    inputRange (qwordAt C (10+2*j)) (qwordAt C (11+2*j)) (qwordAt C 17)
      (qwordAt C 17 + BitVec.ofNat 64 (bodySize C)) = inputValid C j := by
  have hs : bodySize C < 2^64 := by omega
  have hz : qwordAt C (11+2*j) = (0 : BitVec 64) ↔ inputLength C j = 0 := by
    constructor
    · intro h; simp [inputLength, h]
    · intro h; exact BitVec.eq_of_toNat_eq h
  simp only [inputRange, hz, inputValid, inputLength, BitVec.toNat_add,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt ho]
  rfl

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

theorem geometry_field (s : MachineData) (C : List UInt8) (j : Nat)
    (ho : (qwordAt C 17).toNat + bodySize C < 2^64)
    (h9 : s.regs.r9.toBitVec = qwordAt C (10+2*j))
    (hsi : s.regs.rsi.toBitVec = qwordAt C (11+2*j))
    (hdx : s.regs.rdx.toBitVec = qwordAt C 17)
    (h11 : s.regs.r11.toBitVec = qwordAt C 17 + BitVec.ofNat 64 (bodySize C)) :
    Eventually (step1 exe)
      (fun st => Unwritten s st.data ∧
        st.pc = (exe).addrOf (if inputValid C j then geometryNext s.regs.r8.toBitVec else 186) ∧
        st.data.regs.rdx = s.regs.rdx ∧ st.data.regs.r11 = s.regs.r11)
      ⟨s, (exe).addrOf 98⟩ := by
  refine eventually_trans _ _ _ _ (input_range s _ _ _ _ h9 hsi hdx h11) ?_
  rintro ⟨t, pc⟩ ⟨hk, hp, h8, hd, he⟩
  dsimp only at hk hp h8 hd he
  rw [range_matches C j ho] at hp
  cases hv : inputValid C j with
  | false =>
    exact Eventually.done _ ⟨hk, by simpa [hv] using hp, hd, he⟩
  | true =>
    simp only [hv, ↓reduceIte] at hp
    subst pc
    refine eventually_weaken _ _ _ _ ?_ (geometry_next t)
    rintro st ⟨hk', hp', hd', he'⟩
    exact ⟨hk.trans hk', by simpa [hv, h8] using hp', hd'.trans hd, he'.trans he⟩

end
end Libp2pAsm.X64.Woof.ObjectEncoding
