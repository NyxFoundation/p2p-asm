import Libp2pAsm.X64.Woof.TopicSubscription.Model

namespace Libp2pAsm.X64.Woof.TopicSubscription

theorem stack_push {scratch : List UInt8} {groups : List Nat} (number : Nat)
    (hs : scratch.length = 816) (hg : StackMatches scratch groups) (hd : groups.length < 100) :
    StackMatches (setQword scratch groups.length (.ofNat 64 number)) (number :: groups) := by
  refine ⟨by simp only [List.length_cons]; omega, ?_⟩
  intro index hi
  have hlength : 8 * groups.length + 8 ≤ scratch.length := by omega
  simp only [List.length_cons] at hi
  by_cases heq : index = groups.length
  · subst heq
    rw [qwordAt_setQword_self _ hlength]
    simp
  · have hindex : index < groups.length := by omega
    rw [qwordAt_setQword_ne _ hlength (by omega), hg.2 index hindex]
    simp [List.reverse_cons, List.getElem_append_left, hindex]

theorem stack_top {scratch : List UInt8} {first : Nat} {rest : List Nat}
    (hg : StackMatches scratch (first :: rest)) :
    qwordAt scratch rest.length = BitVec.ofNat 64 first := by
  have h := hg.2 rest.length (by simp)
  simpa using h

theorem stack_pop {scratch : List UInt8} {first : Nat} {rest : List Nat}
    (hg : StackMatches scratch (first :: rest)) : StackMatches scratch rest := by
  refine ⟨by have := hg.1; simp only [List.length_cons] at this; omega, ?_⟩
  intro index hi
  have h := hg.2 index (by simp only [List.length_cons]; omega)
  simpa [List.reverse_cons, List.getElem_append_left, hi] using h

theorem stack_after_topic {scratch : List UInt8} {groups : List Nat}
    (offset length : BitVec 64) (hs : scratch.length = 816) (hg : StackMatches scratch groups) :
    StackMatches (setQword (setQword scratch 100 offset) 101 length) groups := by
  have hfirst : (setQword scratch 100 offset).length = 816 := by
    rw [length_setQword _ (by omega), hs]
  refine ⟨hg.1, ?_⟩
  intro index hi
  have hb := hg.1
  rw [qwordAt_setQword_ne _ (by omega) (by omega),
    qwordAt_setQword_ne _ (by omega) (by omega)]
  exact hg.2 index hi

theorem topic_after_push {scratch : List UInt8} {topic : Option Libp2pAsm.Waggle.Subscription.Span}
    (index : Nat) (number : BitVec 64) (hs : scratch.length = 816) (hi : index < 100)
    (ht : TopicMatches scratch topic) : TopicMatches (setQword scratch index number) topic := by
  cases topic with
  | none =>
    simp only [TopicMatches] at ht ⊢
    rw [qwordAt_setQword_ne _ (by omega) (by omega)]
    exact ht
  | some span =>
    simp only [TopicMatches] at ht ⊢
    rw [qwordAt_setQword_ne _ (by omega) (by omega),
      qwordAt_setQword_ne _ (by omega) (by omega)]
    exact ht

theorem topic_after_write {scratch : List UInt8} (offset length : Nat)
    (hs : scratch.length = 816) :
    TopicMatches (setQword (setQword scratch 100 (.ofNat 64 offset)) 101 (.ofNat 64 length))
      (some ⟨offset, length⟩) := by
  have hfirst : (setQword scratch 100 (.ofNat 64 offset)).length = 816 := by
    rw [length_setQword _ (by omega), hs]
  constructor
  · rw [qwordAt_setQword_ne _ (by omega) (by omega), qwordAt_setQword_self _ (by omega)]
  · rw [qwordAt_setQword_self _ (by omega)]

end Libp2pAsm.X64.Woof.TopicSubscription
