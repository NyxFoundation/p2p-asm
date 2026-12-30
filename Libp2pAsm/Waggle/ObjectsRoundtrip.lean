import Libp2pAsm.Waggle.ObjectsEncoding

namespace Libp2pAsm.Waggle.ObjectsEncoding

def optionalField (number : Nat) (payload : Option (List UInt8)) : List UInt8 :=
  (payload.map (field number)).getD []

def selectOptional (before : List UInt8) (number : Nat) (payload : Option (List UInt8))
    (selected : Objects.Selection) : Objects.Selection :=
  match payload with
  | none => selected
  | some B => selected.set (number-2) (span before number B)

theorem parse_optional (before tail : List UInt8) (payload : Option (List UInt8)) (number : Nat)
    (hn : 2 ≤ number ∧ number ≤ 4) (hB : ∀ B, payload = some B → B.length < 2^31)
    (selected : Objects.Selection) :
    Objects.parse (before ++ optionalField number payload ++ tail) ⟨before.length, [], selected⟩ =
      Objects.parse (before ++ optionalField number payload ++ tail)
        ⟨before.length+(optionalField number payload).length, [], selectOptional before number payload selected⟩ := by
  cases payload with
  | none => simp [optionalField, selectOptional]
  | some B => exact parse_field before tail B number hn (hB B rfl) selected

theorem wire_shape (value : ObjectPieces) : encodeObjectPieces value =
    field 2 value.objectID ++ optionalField 3 value.piecesMetadata ++ optionalField 4 value.pieces := rfl

theorem decode_encoded (value : ObjectPieces) (h : (encodeObjectPieces value).length < 2^31) :
    Objects.decode (encodeObjectPieces value) = .ok
      ⟨span [] 2 value.objectID,
       value.piecesMetadata.map (span (field 2 value.objectID) 3),
       value.pieces.map (span (field 2 value.objectID ++ optionalField 3 value.piecesMetadata) 4)⟩ := by
  have h0 : value.objectID.length < 2^31 := by
    simp only [encodeObjectPieces, appendOptional, List.length_append, field] at h
    omega
  have h1 : ∀ B, value.piecesMetadata = some B → B.length < 2^31 := by
    intro B hb
    simp only [encodeObjectPieces, appendOptional, hb, Option.map_some, Option.getD_some,
      List.length_append, field] at h
    omega
  have h2 : ∀ B, value.pieces = some B → B.length < 2^31 := by
    intro B hb
    simp only [encodeObjectPieces, appendOptional, hb, Option.map_some, Option.getD_some,
      List.length_append, field] at h
    omega
  let a := field 2 value.objectID
  let b := optionalField 3 value.piecesMetadata
  let c := optionalField 4 value.pieces
  let s1 : Objects.Selection := ⟨some (span [] 2 value.objectID), none, none⟩
  let s2 := selectOptional a 3 value.piecesMetadata s1
  let s3 := selectOptional (a++b) 4 value.pieces s2
  have step1 : Objects.parse (a++b++c) Objects.initial = Objects.parse (a++b++c) ⟨a.length, [], s1⟩ := by
    simpa [a, Objects.initial, s1, List.append_assoc, Objects.Selection.set] using
      parse_field [] (b++c) value.objectID 2 (by omega) h0 ⟨none, none, none⟩
  have step2 : Objects.parse (a++b++c) ⟨a.length, [], s1⟩ =
      Objects.parse (a++b++c) ⟨(a++b).length, [], s2⟩ := by
    simpa [b, s2] using parse_optional a c value.piecesMetadata 3 (by omega) h1 s1
  have step3 : Objects.parse (a++b++c) ⟨(a++b).length, [], s2⟩ =
      Objects.parse (a++b++c) ⟨(a++b++c).length, [], s3⟩ := by
    simpa [c, s3, Nat.add_assoc] using parse_optional (a++b) [] value.pieces 4 (by omega) h2 s2
  rw [Objects.decode_refines, ite_eq_right (by unfold Objects.maxMessage Subscription.maxMessage; omega), wire_shape]
  change Objects.parse (a++b++c) Objects.initial = _
  rw [step1, step2, step3, Objects.parse, ite_eq_left rfl]
  cases hm : value.piecesMetadata <;> cases hp : value.pieces <;>
    simp [Objects.finish, s3, s2, s1, selectOptional, hm, hp, Objects.Selection.set, a, b]

theorem drop_past_end (B : List UInt8) (n : Nat) : B.drop (B.length+n) = [] := by
  apply List.eq_nil_of_length_eq_zero
  simp

end ObjectsEncoding

open ObjectsEncoding in
/-- Every canonical ObjectPieces body below the protobuf limit survives a roundtrip. -/
theorem decode_encode_objectPieces (value : ObjectPieces)
    (h : (encodeObjectPieces value).length < 2^31) :
    decodeObjectPieces (encodeObjectPieces value) = some value := by
  rw [decodeObjectPieces, decode_encoded value h]
  rcases value with ⟨object, metadata, pieces⟩
  cases metadata <;> cases pieces <;>
    simp only [Except.toOption, Option.map_some, Option.map_none, Objects.Projection.read]
  all_goals
    simp [encodeObjectPieces, appendOptional, optionalField, span, Subscription.Span.read,
      field_shape 2 (by omega), field_shape 3 (by omega), field_shape 4 (by omega),
      List.append_assoc, List.drop_append, List.length_append, Nat.add_assoc, drop_past_end]

end Libp2pAsm.Waggle
