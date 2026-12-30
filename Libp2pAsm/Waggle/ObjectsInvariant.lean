import Libp2pAsm.Waggle.ObjectsSpec

namespace Libp2pAsm.Waggle.Objects

theorem Selection.get_set_self (s : Selection) (index : Nat) (span : Span) :
    (s.set index span).get index = some span := by
  cases index with
  | zero => rfl
  | succ n => cases n <;> rfl

theorem Selection.get_set_ne (s : Selection) (index other : Nat) (span : Span)
    (hi : index < 3) (ho : other < 3) (hne : other ≠ index) :
    (s.set index span).get other = s.get other := by
  have hi' : index = 0 ∨ index = 1 ∨ index = 2 := by omega
  have ho' : other = 0 ∨ other = 1 ∨ other = 2 := by omega
  rcases hi' with rfl | rfl | rfl <;> rcases ho' with rfl | rfl | rfl <;> simp_all [Selection.set, Selection.get]

def Selection.Valid (size : Nat) (selected : Selection) : Prop :=
  ∀ index, index < 3 → ∀ span, selected.get index = some span → span.offset + span.length ≤ size

theorem Selection.valid_more {s : Selection} {size more : Nat}
    (h : s.Valid size) (hm : size ≤ more) : s.Valid more := by
  intro i hi span hs
  exact Nat.le_trans (h i hi span hs) hm

theorem Selection.valid_set {s : Selection} {size index : Nat} {span : Span}
    (h : s.Valid size) (hi : index < 3) (hs : span.offset + span.length ≤ size) :
    (s.set index span).Valid size := by
  intro j hj selected heq
  by_cases hji : j = index
  · subst j; rw [Selection.get_set_self] at heq; cases heq; exact hs
  · rw [Selection.get_set_ne s index j span hi hj hji] at heq
    exact h j hj selected heq

def Cursor.Valid (size : Nat) (cursor : Cursor) : Prop :=
  cursor.offset ≤ size ∧ cursor.groups.length ≤ maxDepth ∧
    (∀ number ∈ cursor.groups, number < 2^32) ∧ cursor.selected.Valid cursor.offset

theorem valid_offset {size : Nat} {cursor : Cursor} (hv : cursor.Valid size)
    (offset : Nat) (ho : cursor.offset ≤ offset) (hb : offset ≤ size) :
    ({ cursor with offset } : Cursor).Valid size :=
  ⟨hb, hv.2.1, hv.2.2.1, Selection.valid_more hv.2.2.2 ho⟩

theorem advance_valid {bytes : List UInt8} {cursor next : Cursor} {length : Nat}
    (hv : cursor.Valid bytes.length) (h : advance bytes cursor length = .ok next) :
    next.Valid bytes.length := by
  unfold advance at h
  split at h
  · cases h; exact valid_offset hv _ (by omega) (by assumption)
  · contradiction

theorem groupStart_valid {size number : Nat} {cursor next : Cursor}
    (hv : cursor.Valid size) (hn : number < 2^32)
    (h : groupStart cursor number = .ok next) : next.Valid size := by
  unfold groupStart at h
  split at h
  · contradiction
  · cases h
    refine ⟨hv.1, by simp only [List.length_cons]; unfold maxDepth at *; omega, ?_, hv.2.2.2⟩
    intro value hh
    rcases List.mem_cons.mp hh with heq | hmem
    · simpa only [heq] using hn
    · exact hv.2.2.1 value hmem

theorem groupEnd_valid {size number : Nat} {cursor next : Cursor}
    (hv : cursor.Valid size) (h : groupEnd cursor number = .ok next) : next.Valid size := by
  unfold groupEnd at h
  split at h
  · rename_i first rest hg
    split at h
    · cases h
      refine ⟨hv.1, ?_, ?_, hv.2.2.2⟩
      · have hd := hv.2.1; rw [hg, List.length_cons] at hd
        change rest.length ≤ maxDepth; omega
      · intro value hh; exact hv.2.2.1 value (hg ▸ List.mem_cons_of_mem first hh)
    · contradiction
  · contradiction

theorem payload_valid {bytes : List UInt8} {cursor next : Cursor} {number length : Nat}
    (hv : cursor.Valid bytes.length) (h : payload bytes cursor number length = .ok next) :
    next.Valid bytes.length := by
  unfold payload advance at h
  split at h
  · contradiction
  · dsimp only at h
    split at h
    · rename_i hfit
      cases h
      refine ⟨hfit, hv.2.1, hv.2.2.1, ?_⟩
      split
      · rename_i hselect
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hselect
        have hn : 2 ≤ number ∧ number ≤ 4 := hselect.1
        exact Selection.valid_set (Selection.valid_more hv.2.2.2 (Nat.le_add_right _ _))
          (by omega) (Nat.le_refl _)
      · exact Selection.valid_more hv.2.2.2 (Nat.le_add_right _ _)
    · contradiction

theorem lengthDelimited_valid {bytes : List UInt8} {number : Nat} {cursor next : Cursor}
    (hv : cursor.Valid bytes.length) (h : lengthDelimited bytes cursor number = .ok next) :
    next.Valid bytes.length := by
  unfold lengthDelimited at h
  cases hr : readVarint bytes cursor.offset with
  | error e => simp [hr, bind, Except.bind] at h
  | ok pair =>
    rcases pair with ⟨length, offset⟩
    have hb := Subscription.readVarint_bounds hr
    simp only [hr, bind, Except.bind] at h
    exact payload_valid (valid_offset hv offset (by omega) hb.2) h

theorem field_valid {bytes : List UInt8} {cursor next : Cursor}
    (hv : cursor.Valid bytes.length) (h : field bytes cursor = .ok next) :
    next.Valid bytes.length := by
  unfold field at h
  cases hr : readVarint bytes cursor.offset with
  | error e => simp [hr, bind, Except.bind] at h
  | ok pair =>
    rcases pair with ⟨tag, offset⟩
    have hb := Subscription.readVarint_bounds hr
    have hn := valid_offset hv offset (by omega) hb.2
    simp only [hr, bind, Except.bind, wire, pure, Except.pure, throw] at h
    split at h
    · contradiction
    · rename_i htag
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at htag
      split at h
      · cases hv' : readVarint bytes offset with
        | error e => simp [hv'] at h
        | ok pair =>
          rcases pair with ⟨value, stop⟩
          have hs := Subscription.readVarint_bounds hv'
          simp only [hv'] at h
          cases h
          exact valid_offset hv stop (by omega) hs.2
      · exact advance_valid hn h
      · exact lengthDelimited_valid hn h
      · exact groupStart_valid hn (by omega) h
      · exact groupEnd_valid hn h
      · exact advance_valid hn h
      · contradiction

end Libp2pAsm.Waggle.Objects
