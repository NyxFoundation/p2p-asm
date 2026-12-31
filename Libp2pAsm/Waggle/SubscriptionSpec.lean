import Libp2pAsm.Waggle.Subscription

namespace Libp2pAsm.Waggle.Subscription

open CodecAsm.Spec.Codec (Decoded)
open CodecAsm.Spec.Codec.ProtobufVarint

/-- A successful varint consumes at least one byte and cannot leave the supplied suffix. -/
theorem varint_consumed (fuel index value : Nat) (bytes : List UInt8) (result : Decoded)
    (h : decodeLoop fuel index value bytes = .ok result) :
    index < result.consumed ∧ result.consumed ≤ index + bytes.length ∧
      result.consumed ≤ index + fuel := by
  induction fuel generalizing index value bytes with
  | zero => simp [decodeLoop] at h
  | succ fuel ih =>
    cases bytes with
    | nil => simp [decodeLoop] at h
    | cons byte rest =>
      simp only [decodeLoop] at h
      split at h
      · contradiction
      · split at h
        · cases h; simp
        · have hi := ih _ _ _ h
          simp only [List.length_cons]
          omega

theorem readVarint_bounds {bytes : List UInt8} {start value stop : Nat}
    (h : readVarint bytes start = .ok (value, stop)) :
    start < stop ∧ stop ≤ bytes.length := by
  unfold readVarint at h
  split at h
  · contradiction
  · rename_i result hr
    cases h
    have hp := varint_consumed 10 0 0 (bytes.drop start) result hr
    simp only [List.length_drop] at hp
    omega

theorem advance_bounds {bytes : List UInt8} {cursor next : Cursor} {length : Nat}
    (h : advance bytes cursor length = .ok next) :
    cursor.offset ≤ next.offset ∧ next.offset ≤ bytes.length := by
  unfold advance at h
  split at h
  · cases h; simp_all
  · contradiction

theorem lengthDelimited_bounds {bytes : List UInt8} {cursor next : Cursor} {number : Nat}
    (h : lengthDelimited bytes cursor number = .ok next) :
    cursor.offset < next.offset ∧ next.offset ≤ bytes.length := by
  unfold lengthDelimited at h
  cases hr : readVarint bytes cursor.offset with
  | error e => simp [hr, bind, Except.bind] at h
  | ok pair =>
    rcases pair with ⟨length, offset⟩
    have hb := readVarint_bounds hr
    simp only [hr, bind, Except.bind, payload] at h
    split at h
    · contradiction
    · have ha := advance_bounds h
      exact ⟨by dsimp only at ha; omega, ha.2⟩

theorem groupStart_offset {cursor next : Cursor} {number : Nat}
    (h : groupStart cursor number = .ok next) : next.offset = cursor.offset := by
  unfold groupStart at h
  split at h
  · contradiction
  · cases h; rfl

theorem groupEnd_offset {cursor next : Cursor} {number : Nat}
    (h : groupEnd cursor number = .ok next) : next.offset = cursor.offset := by
  unfold groupEnd at h
  split at h
  · split at h
    · cases h; rfl
    · contradiction
  · contradiction

/-- Every successful record advances strictly; zero-length payloads still consume their tag. -/
theorem field_bounds {bytes : List UInt8} {cursor next : Cursor}
    (h : field bytes cursor = .ok next) :
    cursor.offset < next.offset ∧ next.offset ≤ bytes.length := by
  unfold field at h
  cases hr : readVarint bytes cursor.offset with
  | error e => simp [hr, bind, Except.bind] at h
  | ok pair =>
    rcases pair with ⟨tag, offset⟩
    have hb := readVarint_bounds hr
    simp only [hr, bind, Except.bind, wire, pure, Except.pure, throw] at h
    split at h
    · contradiction
    · split at h
      · cases hv : readVarint bytes offset with
        | error e => simp [hv] at h
        | ok pair =>
          rcases pair with ⟨value, stop⟩
          have hvb := readVarint_bounds hv
          simp only [hv] at h
          cases h
          exact ⟨by change cursor.offset < stop; omega, hvb.2⟩
      · have ha := advance_bounds h
        exact ⟨by dsimp only at ha; omega, ha.2⟩
      · have ha := lengthDelimited_bounds h
        exact ⟨by dsimp only at ha; omega, ha.2⟩
      · have ha := groupStart_offset h
        exact ⟨by dsimp only at ha; omega, by dsimp only at ha; omega⟩
      · have ha := groupEnd_offset h
        exact ⟨by dsimp only at ha; omega, by dsimp only at ha; omega⟩
      · have ha := advance_bounds h
        exact ⟨by dsimp only at ha; omega, ha.2⟩
      · contradiction

/-- The specification consumes records until EOF, without an artificial fuel rejection. -/
def parse (bytes : List UInt8) (cursor : Cursor) : Except Error Span :=
  if cursor.offset = bytes.length then finish cursor
  else if cursor.offset > bytes.length then .error .malformed
  else match _h : field bytes cursor with
    | .error error => .error error
    | .ok next => parse bytes next
termination_by bytes.length - cursor.offset
decreasing_by
  have hb := field_bounds _h
  omega

/-- Input length is sufficient fuel, even for empty LEN values and groups. -/
theorem scan_refines (bytes : List UInt8) (fuel : Nat) (cursor : Cursor)
    (hf : bytes.length - cursor.offset < fuel) :
    scan bytes fuel cursor = parse bytes cursor := by
  induction fuel generalizing cursor with
  | zero => omega
  | succ fuel ih =>
    rw [scan, parse]
    split
    · rfl
    · split
      · rfl
      · cases hr : field bytes cursor with
        | error error => rfl
        | ok next =>
          have hb := field_bounds hr
          exact ih next (by omega)

theorem decode_refines (bytes : List UInt8) :
    decode bytes = if bytes.length > maxMessage then .error .length
      else parse bytes ⟨0, [], none⟩ := by
  unfold decode
  split
  · rfl
  · exact scan_refines bytes _ _ (by simp)

end Libp2pAsm.Waggle.Subscription
