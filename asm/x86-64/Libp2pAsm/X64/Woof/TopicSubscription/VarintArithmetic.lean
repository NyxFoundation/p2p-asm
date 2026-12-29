import Libp2pAsm.X64.Common.Machine.Bits
import Libp2pAsm.Waggle.SubscriptionSpec

namespace Libp2pAsm.X64.Woof.TopicSubscription

theorem append_digit (value digit shift : Nat) (hv : value < 2 ^ shift) :
    BitVec.ofNat 64 value ||| (BitVec.ofNat 64 digit <<< shift) =
      BitVec.ofNat 64 (value + digit * 2 ^ shift) := by
  have hs : BitVec.ofNat 64 digit <<< shift = BitVec.ofNat 64 (digit * 2 ^ shift) := by
    apply BitVec.eq_of_toNat_eq
    simp [Nat.shiftLeft_eq, Nat.mul_mod]
  rw [hs, ← BitVec.ofNat_or, Nat.or_comm, Nat.mul_comm digit,
    ← Nat.two_pow_add_eq_or_of_lt hv, Nat.add_comm]

theorem digit_bound (value digit shift : Nat) (hv : value < 2 ^ shift) (hd : digit < 128) :
    value + digit * 2 ^ shift < 2 ^ (shift + 7) := by
  have hm := Nat.mul_le_mul_right (2 ^ shift) (show digit ≤ 127 by omega)
  rw [Nat.pow_add]
  omega

theorem last_digit_bound (value digit : Nat) (hv : value < 2 ^ 63) (hd : digit ≤ 1) :
    value + digit * 2 ^ 63 < 2 ^ 64 := by
  have hm := Nat.mul_le_mul_right (2 ^ 63) hd
  omega

theorem shift_count (index : Nat) (hi : index ≤ 9) :
    ((BitVec.ofNat 64 (7 * index)).take 8).toNat &&& 63 = 7 * index := by
  have hsmall : 7 * index < 64 := by omega
  change ((BitVec.ofNat 64 (7 * index)).take 8).toNat &&& (2 ^ 6 - 1) = _
  have ht : ((BitVec.ofNat 64 (7 * index)).take 8).toNat = 7 * index := by
    simp [BitVec.take, Nat.mod_eq_of_lt (show 7 * index < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show 7 * index < 2 ^ 8 by omega)]
  rw [ht]
  exact Nat.and_two_pow_sub_one_of_lt_two_pow hsmall

theorem continuation_digit (byte : UInt8) (hb : 128 ≤ byte.toNat) :
    BitVec.ofNat 64 byte.toNat - 128#64 = BitVec.ofNat 64 (byte.toNat % 128) := by
  have hbyte := byte.toNat_lt
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_sub, Nat.mod_eq_of_lt (show byte.toNat < 2 ^ 64 by omega)]
  omega

theorem index_is_last (index : Nat) (hi : index ≤ 9) :
    BitVec.ofNat 64 (7 * index) = 63#64 ↔ index = 9 := by
  constructor
  · intro h
    have ht := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat] at ht
    omega
  · intro h; subst h; rfl

theorem address_injective (p : BitVec 64) (a b : Nat) (ha : a < 2 ^ 64)
    (hb : b < 2 ^ 64) :
    p + BitVec.ofNat 64 a = p + BitVec.ofNat 64 b ↔ a = b := by
  constructor
  · intro h
    have hn := congrArg (fun x => (x - p).toNat) h
    simp only [BitVec.add_comm p, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hn
    exact hn
  · intro h; subst h; rfl

open CodecAsm.Spec.Codec (Decoded)
open CodecAsm.Spec.Codec.ProtobufVarint (decodeLoop)

theorem decoded_value_bound (fuel index value : Nat) (bytes : List UInt8) (result : Decoded)
    (hi : index ≤ 9) (hf : index + fuel = 10) (hv : value < 2 ^ (7 * index))
    (h : decodeLoop fuel index value bytes = .ok result) : result.value < 2 ^ 64 := by
  induction fuel generalizing index value bytes with
  | zero => omega
  | succ fuel ih =>
    cases bytes with
    | nil => simp [decodeLoop] at h
    | cons byte rest =>
      simp only [decodeLoop] at h
      split at h
      · contradiction
      · rename_i hguard
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, not_and] at hguard
        have hn := digit_bound value (byte.toNat % 128) (7 * index) hv (Nat.mod_lt _ (by decide))
        split at h
        · cases h
          by_cases heq : index = 9
          · subst heq
            exact last_digit_bound value _ hv (by have hb := hguard rfl; omega)
          · have he : 2 ^ (7 * index + 7) ≤ 2 ^ 64 :=
              Nat.pow_le_pow_right (by decide) (by omega)
            exact Nat.lt_of_lt_of_le hn he
        · rename_i hb
          have hindex : index < 9 := by
            by_cases heq : index = 9
            · have hg := hguard heq; omega
            · omega
          exact ih _ _ _ (by omega) (by omega)
            (by simpa only [Nat.mul_add, Nat.mul_one] using hn) h

end Libp2pAsm.X64.Woof.TopicSubscription
