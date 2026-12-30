import Libp2pAsm.X64.Woof.ObjectDecoding.Model

namespace Libp2pAsm.X64.Woof.ObjectDecoding

theorem stack_push {scratch : List UInt8} {groups : List Nat} (number : Nat)
    (hs : scratch.length = 848) (hg : StackMatches scratch groups) (hd : groups.length < 100) :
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

open Libp2pAsm.Waggle.Objects (Span Selection)

def saveSpan (scratch : List UInt8) (index : Nat) (span : Span) : List UInt8 :=
  setQword (setQword scratch (100 + 2 * index) (.ofNat 64 span.offset))
    (101 + 2 * index) (.ofNat 64 span.length)

theorem saveSpan_length {scratch : List UInt8} (index : Nat) (span : Span)
    (hs : scratch.length = 848) (hi : index < 3) : (saveSpan scratch index span).length = 848 := by
  unfold saveSpan
  rw [length_setQword _ (by rw [length_setQword _ (by omega)]; omega),
    length_setQword _ (by omega), hs]

theorem stack_after_write {scratch : List UInt8} {groups : List Nat}
    (index : Nat) (span : Span) (hs : scratch.length = 848) (hi : index < 3)
    (hg : StackMatches scratch groups) : StackMatches (saveSpan scratch index span) groups := by
  have hf : (setQword scratch (100 + 2 * index) (.ofNat 64 span.offset)).length = 848 := by
    rw [length_setQword _ (by omega), hs]
  refine ⟨hg.1, ?_⟩
  intro j hj
  have hb := hg.1
  rw [saveSpan, qwordAt_setQword_ne _ (by omega) (by omega),
    qwordAt_setQword_ne _ (by omega) (by omega)]
  exact hg.2 j hj

theorem selection_after_push {scratch : List UInt8} {selected : Selection}
    (index : Nat) (number : BitVec 64) (hs : scratch.length = 848) (hi : index < 100)
    (ht : SelectionMatches scratch selected) :
    SelectionMatches (setQword scratch index number) selected := by
  intro j hj
  simp only [FieldMatches]
  rw [qwordAt_setQword_ne _ (by omega) (by omega),
    qwordAt_setQword_ne _ (by omega) (by omega)]
  exact ht j hj

theorem selection_after_write {scratch : List UInt8} {selected : Selection}
    (index : Nat) (span : Span) (hs : scratch.length = 848) (hi : index < 3)
    (ht : SelectionMatches scratch selected) :
    SelectionMatches (saveSpan scratch index span) (selected.set index span) := by
  have hf : (setQword scratch (100 + 2 * index) (.ofNat 64 span.offset)).length = 848 := by
    rw [length_setQword _ (by omega), hs]
  intro j hj
  by_cases heq : j = index
  · subst j
    rw [Selection.get_set_self]
    constructor
    · simp only [saveSpan, spanOffset]
      rw [qwordAt_setQword_ne _ (by omega) (by omega), qwordAt_setQword_self _ (by omega)]
    · simp only [saveSpan, spanLength]
      rw [qwordAt_setQword_self _ (by omega)]
  · rw [Selection.get_set_ne selected index j span hi hj heq]
    simp only [FieldMatches, saveSpan]
    rw [qwordAt_setQword_ne _ (by omega) (by omega),
      qwordAt_setQword_ne _ (by omega) (by omega),
      qwordAt_setQword_ne _ (by omega) (by omega),
      qwordAt_setQword_ne _ (by omega) (by omega)]
    exact ht j hj

end Libp2pAsm.X64.Woof.ObjectDecoding
