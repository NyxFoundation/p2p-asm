import Libp2pAsm.Waggle.SubscriptionEncoding

namespace Libp2pAsm.X64.Woof.TopicEncoding

open Libp2pAsm.Waggle

/-- Number of bytes in the shortest nonnegative base-128 varint. -/
def varintSize (n : Nat) : Nat :=
  if n < 128 then 1 else 1 + varintSize (n / 128)

def encodedSize (n : Nat) : Nat := 1 + varintSize n + n

theorem varintSize_eq_length (n : Nat) : varintSize n = (putVarint n []).length := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    rw [varintSize, putVarint]
    split
    · rfl
    · rw [SubscriptionEncoding.put_acc, List.length_append, ← ih (n / 128) (by omega)]
      rfl

theorem varintSize_positive (n : Nat) : 0 < varintSize n := by
  rw [varintSize]; split <;> omega

theorem varintSize_bound (n fuel : Nat) (hf : 0 < fuel) (hn : n < 128 ^ fuel) :
    varintSize n ≤ fuel := by
  induction fuel generalizing n with
  | zero => omega
  | succ fuel ih =>
    rw [varintSize]
    split
    · omega
    · have hn' : n / 128 < 128 ^ fuel := by
        rw [Nat.div_lt_iff_lt_mul (by decide)]; simpa [Nat.pow_succ] using hn
      have hf' : 0 < fuel := by
        cases fuel with
        | zero => simp at hn; omega
        | succ fuel => omega
      have := ih _ hf' hn'; omega

theorem varintSize_large (n : Nat) (hl : 268435456 ≤ n) (hu : n < 2^31) :
    varintSize n = 5 := by
  rw [varintSize, ite_eq_right (by omega), varintSize, ite_eq_right (by omega),
    varintSize, ite_eq_right (by omega), varintSize, ite_eq_right (by omega),
    varintSize, ite_eq_left (by omega)]

theorem valid_size (n : Nat) : encodedSize n < 2^31 ↔ n ≤ 2147483641 := by
  constructor
  · intro h
    have hn : n < 2^31 := by unfold encodedSize at h; omega
    by_cases hl : n < 268435456
    · omega
    · rw [encodedSize, varintSize_large n (by omega) hn] at h; omega
  · intro h
    have hs := varintSize_bound n 5 (by decide) (by omega)
    unfold encodedSize; omega

/-- Complete wire body, with the public Waggle specification as its source. -/
def encode (topic : List UInt8) : Except Nat (List UInt8) :=
  if encodedSize topic.length < 2^31 then .ok (encodeTopicSubscription ⟨topic⟩)
  else .error 1

theorem wire_length (topic : List UInt8) :
    (encodeTopicSubscription ⟨topic⟩).length = encodedSize topic.length := by
  simp [encodeTopicSubscription, field, putVarint.eq_def 10 [], encodedSize,
    varintSize_eq_length] <;> omega

end Libp2pAsm.X64.Woof.TopicEncoding
