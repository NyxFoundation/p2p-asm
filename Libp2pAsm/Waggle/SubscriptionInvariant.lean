import Libp2pAsm.Waggle.SubscriptionSpec

namespace Libp2pAsm.Waggle.Subscription

def Cursor.Valid (size : Nat) (cursor : Cursor) : Prop :=
  cursor.offset ≤ size ∧ cursor.groups.length ≤ maxDepth ∧
    (∀ number ∈ cursor.groups, number < 2 ^ 32) ∧
    (∀ span, cursor.topic = some span → span.offset + span.length ≤ cursor.offset)

theorem valid_offset {size : Nat} {cursor : Cursor} (hv : cursor.Valid size)
    (offset : Nat) (ho : cursor.offset ≤ offset) (hb : offset ≤ size) :
    ({ cursor with offset } : Cursor).Valid size := by
  refine ⟨hb, hv.2.1, hv.2.2.1, ?_⟩
  intro span ht
  have hs := hv.2.2.2 span ht
  exact Nat.le_trans hs ho

theorem advance_valid {bytes : List UInt8} {cursor next : Cursor} {length : Nat}
    (hv : cursor.Valid bytes.length) (h : advance bytes cursor length = .ok next) :
    next.Valid bytes.length := by
  unfold advance at h
  split at h
  · rename_i hb
    cases h
    exact valid_offset hv _ (by omega) hb
  · contradiction

theorem groupStart_valid {size number : Nat} {cursor next : Cursor}
    (hv : cursor.Valid size) (hn : number < 2 ^ 32)
    (h : groupStart cursor number = .ok next) : next.Valid size := by
  unfold groupStart at h
  split at h
  · contradiction
  · rename_i hd
    cases h
    refine ⟨hv.1, by simp only [List.length_cons]; omega, ?_, hv.2.2.2⟩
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
      · have hd := hv.2.1
        rw [hg, List.length_cons] at hd
        change rest.length ≤ maxDepth
        omega
      · intro value hh
        exact hv.2.2.1 value (hg ▸ List.mem_cons_of_mem first hh)
    · contradiction
  · contradiction

theorem lengthDelimited_valid {bytes : List UInt8} {number : Nat} {cursor next : Cursor}
    (hv : cursor.Valid bytes.length) (h : lengthDelimited bytes cursor number = .ok next) :
    next.Valid bytes.length := by
  unfold lengthDelimited at h
  cases hr : readVarint bytes cursor.offset with
  | error e => simp [hr, bind, Except.bind] at h
  | ok pair =>
    rcases pair with ⟨length, offset⟩
    have hb := readVarint_bounds hr
    simp only [hr, bind, Except.bind, payload] at h
    split at h
    · contradiction
    · unfold advance at h
      dsimp only at h
      split at h
      · rename_i hlength
        cases h
        refine ⟨hlength, hv.2.1, hv.2.2.1, ?_⟩
        intro span ht
        split at ht
        · cases ht; exact Nat.le_refl _
        · have hs := hv.2.2.2 span ht
          dsimp only
          omega
      · contradiction

theorem field_valid {bytes : List UInt8} {cursor next : Cursor}
    (hv : cursor.Valid bytes.length) (h : field bytes cursor = .ok next) :
    next.Valid bytes.length := by
  unfold field at h
  cases hr : readVarint bytes cursor.offset with
  | error e => simp [hr, bind, Except.bind] at h
  | ok pair =>
    rcases pair with ⟨tag, offset⟩
    have hb := readVarint_bounds hr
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
          have hs := readVarint_bounds hv'
          simp only [hv'] at h
          cases h
          exact valid_offset hv stop (by omega) hs.2
      · exact advance_valid hn h
      · exact lengthDelimited_valid hn h
      · exact groupStart_valid hn (by omega) h
      · exact groupEnd_valid hn h
      · exact advance_valid hn h
      · contradiction

theorem initial_valid (size : Nat) : (⟨0, [], none⟩ : Cursor).Valid size := by
  simp [Cursor.Valid, maxDepth]

theorem finish_bounds {bytes : List UInt8} {cursor : Cursor} {span : Span}
    (hv : cursor.Valid bytes.length) (h : finish cursor = .ok span) :
    span.offset + span.length ≤ bytes.length := by
  unfold finish at h
  split at h
  · contradiction
  · cases ht : cursor.topic with
    | none => simp only [ht] at h; contradiction
    | some value =>
      simp only [ht] at h
      cases h
      exact Nat.le_trans (hv.2.2.2 span ht) hv.1

theorem scan_bounds (bytes : List UInt8) (fuel : Nat) (cursor : Cursor) (span : Span)
    (hv : cursor.Valid bytes.length) (h : scan bytes fuel cursor = .ok span) :
    span.offset + span.length ≤ bytes.length := by
  induction fuel generalizing cursor with
  | zero => simp [scan] at h
  | succ fuel ih =>
    unfold scan at h
    split at h
    · exact finish_bounds hv h
    · split at h
      · contradiction
      · cases hf : field bytes cursor with
        | error error => simp [hf, bind, Except.bind] at h
        | ok next =>
          simp only [hf, bind, Except.bind] at h
          exact ih next (field_valid hv hf) h

theorem decode_bounds {bytes : List UInt8} {span : Span} (h : decode bytes = .ok span) :
    bytes.length < 2 ^ 31 ∧ span.offset + span.length ≤ bytes.length := by
  unfold decode at h
  split at h
  · contradiction
  · rename_i hn
    exact ⟨by unfold maxMessage at hn; omega, scan_bounds bytes _ _ span (initial_valid _) h⟩

end Libp2pAsm.Waggle.Subscription
