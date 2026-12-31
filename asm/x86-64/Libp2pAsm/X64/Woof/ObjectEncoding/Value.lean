import Libp2pAsm.X64.Woof.ObjectEncoding.ReadOnly

namespace Libp2pAsm.X64.Woof.ObjectEncoding
open Libp2pAsm.Waggle

def optionalWire (j : Nat) (payload : Option (List UInt8)) : List UInt8 :=
  (payload.map (encodedField (UInt8.ofNat (18+8*j)))).getD []

def optionalMatch (C : List UInt8) (j : Nat) (payload : Option (List UInt8)) : Prop :=
  match payload with
  | none => present C j = false
  | some B => present C j = true ∧ B.length = inputLength C j

def optionalView (C : List UInt8) (M : Mem 64) (j : Nat) (payload : Option (List UInt8)) : Prop :=
  match payload with
  | none => True
  | some B => ReadView M (qwordAt C (10+2*j)) B

def valueMatch (C : List UInt8) (value : ObjectPieces) : Prop :=
  value.objectID.length = inputLength C 0 ∧
    optionalMatch C 1 value.piecesMetadata ∧ optionalMatch C 2 value.pieces

/-- These three views need not be mutually disjoint. -/
def valueViews (C : List UInt8) (M : Mem 64) (value : ObjectPieces) : Prop :=
  ReadView M (qwordAt C 10) value.objectID ∧
    optionalView C M 1 value.piecesMetadata ∧ optionalView C M 2 value.pieces

theorem optionalWire_length (j : Nat) (payload : Option (List UInt8)) :
    (optionalWire j payload).length = optionalSize payload := by
  cases payload <;> simp [optionalWire, optionalSize, encodedField_length]

theorem optionalSize_matches {C : List UInt8} {j : Nat} {payload : Option (List UInt8)}
    (h : optionalMatch C j payload) : optionalSize payload = contribution C j := by
  cases payload with
  | none =>
    change present C j = false at h
    simp [optionalSize, contribution, h]
  | some B =>
    obtain ⟨hp, hl⟩ := h
    simp [optionalSize, contribution, hp, hl]

theorem value_size {C : List UInt8} {value : ObjectPieces} (h : valueMatch C value) :
    encodedSize value = bodySize C := by
  rcases h with ⟨h0, h1, h2⟩
  rw [encodedSize, h0, optionalSize_matches h1, optionalSize_matches h2]
  simp [bodySize, contribution, present]

theorem value_wire (value : ObjectPieces) :
    encodeObjectPieces value = encodedField 18 value.objectID ++
      optionalWire 1 value.piecesMetadata ++ optionalWire 2 value.pieces := by
  rcases value with ⟨object, metadata, pieces⟩
  cases metadata <;> cases pieces <;>
    simp [encodeObjectPieces, appendOptional, optionalWire,
      field_eq 0 (by omega), field_eq 1 (by omega), field_eq 2 (by omega)]

theorem status_size {C : List UInt8} (h : status C = 0) : bodySize C < 2^31 := by
  unfold status at h
  split at h
  · cases h
  · split at h
    · cases h
    · omega

end Libp2pAsm.X64.Woof.ObjectEncoding
