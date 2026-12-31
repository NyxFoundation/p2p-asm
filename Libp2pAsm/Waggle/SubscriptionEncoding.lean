import Libp2pAsm.Waggle.Wire
import Libp2pAsm.Waggle.SubscriptionInvariant

namespace Libp2pAsm.Waggle.SubscriptionEncoding

open CodecAsm.Spec.Codec.ProtobufVarint

theorem put_acc (n : Nat) (acc : List UInt8) : putVarint n acc = acc ++ putVarint n [] := by
  induction n using Nat.strongRecOn generalizing acc with
  | _ n ih =>
    rw [putVarint, putVarint.eq_def n []]
    split
    · simp
    · rw [ih (n/128) (by omega), ih (n/128) (by omega) ([] ++ _)]; simp

theorem decodeLoop_more (f i v : Nat) (b : List UInt8) r
    (h : decodeLoop f i v b = .ok r) : decodeLoop (f+1) i v b = .ok r := by
  induction f generalizing i v b with
  | zero => simp [decodeLoop] at h
  | succ f ih =>
    cases b with
    | nil => simp [decodeLoop] at h
    | cons x xs =>
      rw [decodeLoop] at h ⊢
      split at h
      · contradiction
      · rename_i hx; rw [ite_eq_right hx]
        dsimp only at h ⊢
        split at h
        · rename_i hy; rw [ite_eq_left hy]; exact h
        · rename_i hy; rw [ite_eq_right hy]; exact ih _ _ _ h

theorem loop_put (n : Nat) : ∀ (fuel index value : Nat) (rest : List UInt8),
    n < 2 ^ (7 * fuel) → 0 < fuel → index + fuel ≤ 9 →
    decodeLoop fuel index value (putVarint n [] ++ rest) =
      .ok ⟨value + n * 2 ^ (7 * index), index + (putVarint n []).length⟩ := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro fuel index value rest hn hf hi
    obtain ⟨fuel, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
    have h9 : (index == 9) = false := by simp; omega
    rw [putVarint]
    split
    · rename_i h
      have hb : (UInt8.ofNat n).toNat = n := by simp; omega
      simp [decodeLoop, h9, hb, h, Nat.mod_eq_of_lt h]
    · rename_i h
      have hb : (UInt8.ofNat (128 + n % 128)).toNat = 128 + n % 128 := by simp; omega
      rw [put_acc]
      have hlt : n / 128 < 2 ^ (7 * fuel) := by
        rw [Nat.div_lt_iff_lt_mul (by decide)]
        have : 2 ^ (7 * (fuel + 1)) = 2 ^ (7 * fuel) * 128 := by rw [Nat.mul_add, Nat.pow_add]
        omega
      have hf0 : 0 < fuel := by
        rcases Nat.eq_zero_or_pos fuel with h0 | h0
        · subst h0; simp at hlt; omega
        · exact h0
      have := ih (n / 128) (by omega) fuel (index + 1)
        (value + (128 + n % 128) % 128 * 2 ^ (7 * index)) rest hlt hf0 (by omega)
      simp only [List.nil_append, List.cons_append, decodeLoop, h9, Bool.false_and,
        Bool.false_eq_true, ↓reduceIte, hb, show ¬ (128 + n % 128 < 128) by omega]
      rw [this]
      have hp : 2 ^ (7 * (index + 1)) = 128 * 2 ^ (7 * index) := by rw [Nat.mul_add, Nat.pow_add]; omega
      have hm : (128 + n % 128) % 128 = n % 128 := by omega
      have hd : n * 2 ^ (7 * index) = (n % 128) * 2 ^ (7 * index) + n / 128 * (128 * 2 ^ (7 * index)) := by
        rw [← Nat.mul_assoc, ← Nat.add_mul]; congr 1; omega
      simp only [hp, hm, List.length_cons, Except.ok.injEq, CodecAsm.Spec.Codec.Decoded.mk.injEq]
      refine ⟨by rw [hd, Nat.add_assoc], by omega⟩

theorem read_encoded_length (t : List UInt8) (hl : t.length < 2 ^ 31) :
    Subscription.readVarint (10 :: (putVarint t.length [] ++ t)) 1 =
      .ok (t.length, 1 + (putVarint t.length []).length) := by
  have h9 := loop_put t.length 9 0 0 t (by omega) (by omega) (by omega)
  have h10 := decodeLoop_more _ _ _ _ _ h9
  simp [Subscription.readVarint, decode, h10]

end Libp2pAsm.Waggle.SubscriptionEncoding
