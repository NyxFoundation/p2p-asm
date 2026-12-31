import Libp2pAsm.Waggle.ObjectsInvariant

namespace Libp2pAsm.Waggle.Objects

def Projection.selection (projection : Projection) : Selection :=
  ⟨some projection.objectID, projection.metadata, projection.pieces⟩

def Projection.Valid (size : Nat) (projection : Projection) : Prop :=
  projection.selection.Valid size

theorem initial_valid (size : Nat) : initial.Valid size := by
  refine ⟨by simp [initial], by decide, by simp [initial], ?_⟩
  intro index _ span h
  cases index with
  | zero => cases h
  | succ n => cases n <;> cases h

theorem finish_bounds {bytes : List UInt8} {cursor : Cursor} {projection : Projection}
    (hv : cursor.Valid bytes.length) (h : finish cursor = .ok projection) :
    projection.Valid bytes.length := by
  unfold finish at h
  split at h
  · contradiction
  · cases ht : cursor.selected.objectID with
    | none => simp only [ht] at h; contradiction
    | some value =>
      simp only [ht] at h
      cases h
      intro index hi span hs
      apply Nat.le_trans (hv.2.2.2 index hi span ?_) hv.1
      cases index with
      | zero => exact ht.trans hs
      | succ n => cases n <;> exact hs

theorem scan_bounds (bytes : List UInt8) (fuel : Nat) (cursor : Cursor) (projection : Projection)
    (hv : cursor.Valid bytes.length) (h : scan bytes fuel cursor = .ok projection) :
    projection.Valid bytes.length := by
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

theorem decode_bounds {bytes : List UInt8} {projection : Projection}
    (h : decode bytes = .ok projection) :
    bytes.length < 2^31 ∧ projection.Valid bytes.length := by
  unfold decode at h
  split at h
  · contradiction
  · rename_i hn
    exact ⟨by unfold maxMessage Subscription.maxMessage at hn; omega,
      scan_bounds bytes _ _ projection (initial_valid _) h⟩

end Libp2pAsm.Waggle.Objects
