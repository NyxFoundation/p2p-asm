import Libp2pAsm.X64.Woof.TopicSubscription.VarintArithmetic

namespace Libp2pAsm.X64.Woof.TopicSubscription

theorem remaining_bytes (p : BitVec 64) (offset length : Nat) (ho : offset ≤ length)
    (hl : length < 2 ^ 64) :
    p + BitVec.ofNat 64 length - (p + BitVec.ofNat 64 offset) =
      BitVec.ofNat 64 (length - offset) := by
  rw [← BitVec.sub_sub, BitVec.add_comm p, BitVec.add_sub_cancel,
    BitVec.ofNat_sub_ofNat_of_le _ _ (by omega) ho]

theorem advance_address (p : BitVec 64) (offset length : Nat) :
    (p + BitVec.ofNat 64 offset) + BitVec.ofNat 64 length =
      p + BitVec.ofNat 64 (offset + length) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

theorem field_number (tag : Nat) (ht : tag < 2 ^ 32) :
    BitVec.ofNat 64 tag >>> 3 = BitVec.ofNat 64 (tag / 8) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  omega

end Libp2pAsm.X64.Woof.TopicSubscription
