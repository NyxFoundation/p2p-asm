import Libp2pAsm.X64.Woof.ObjectEncoding.Model

namespace Libp2pAsm.X64.Woof.ObjectEncoding

def countInput (C : List UInt8) (j a : Nat) : Option Nat :=
  if present C j then
    if 2147483641 < inputLength C j then none else some (a + TopicEncoding.encodedSize (inputLength C j))
  else some a

def countPieces (C : List UInt8) (a : Nat) : Option Nat := countInput C 2 a
def countMetadata (C : List UInt8) (a : Nat) : Option Nat :=
  (countInput C 1 a).bind (countPieces C)
def countObject (C : List UInt8) : Option Nat :=
  (countInput C 0 0).bind (countMetadata C)

theorem countInput_some {C : List UInt8} {j a b : Nat} (h : countInput C j a = some b) :
    b = a + contribution C j ∧ (present C j = true → inputLength C j ≤ 2147483641) := by
  unfold countInput at h
  split at h
  · rename_i hp
    split at h
    · cases h
    · simp only [Option.some.injEq] at h
      exact ⟨by simp [contribution, hp, ← h], by omega⟩
  · rename_i hp
    simp only [Option.some.injEq] at h
    simp [contribution, hp, ← h]

theorem countInput_none {C : List UInt8} {j a : Nat} (h : countInput C j a = none) :
    2147483647 < contribution C j := by
  unfold countInput at h
  split at h
  · rename_i hp
    split at h
    · rename_i hn
      have hbound : ¬ TopicEncoding.encodedSize (inputLength C j) < 2^31 := by
        intro hsize; have := (TopicEncoding.valid_size _).mp hsize; omega
      simp only [contribution, hp, ↓reduceIte]; omega
    · cases h
  · cases h

theorem countObject_some {C : List UInt8} {b : Nat} (h : countObject C = some b) :
    b = bodySize C ∧ b < 2^64 := by
  unfold countObject countMetadata countPieces at h
  cases h0 : countInput C 0 0 <;> simp only [h0, Option.bind] at h
  · cases h
  · rename_i a
    cases h1 : countInput C 1 a <;> simp only [h1] at h
    · cases h
    · rename_i a'
      obtain ⟨he0, _⟩ := countInput_some h0
      obtain ⟨he1, _⟩ := countInput_some h1
      obtain ⟨he2, _⟩ := countInput_some h
      refine ⟨by unfold bodySize; omega, ?_⟩
      have hb0 := (countInput_some h0).2
      have hb1 := (countInput_some h1).2
      have hb2 := (countInput_some h).2
      have small (j : Nat) (hj : present C j = true → inputLength C j ≤ 2147483641) :
          contribution C j < 2^31 := by
        unfold contribution; split
        · rename_i hp; exact (TopicEncoding.valid_size _).mpr (hj hp)
        · omega
      have := small 0 hb0; have := small 1 hb1; have := small 2 hb2
      omega

theorem countObject_none {C : List UInt8} (h : countObject C = none) :
    2147483647 < bodySize C := by
  unfold countObject countMetadata countPieces at h
  cases h0 : countInput C 0 0 <;> simp only [h0, Option.bind] at h
  · have := countInput_none h0; unfold bodySize; omega
  · rename_i a
    cases h1 : countInput C 1 a <;> simp only [h1] at h
    · have := countInput_none h1; unfold bodySize; omega
    · have := countInput_none h; unfold bodySize; omega

end Libp2pAsm.X64.Woof.ObjectEncoding
