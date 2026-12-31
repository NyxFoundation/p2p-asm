import Libp2pAsm.X64.Woof.TopicEncoding.Executable

namespace Libp2pAsm.X64.Woof.ObjectEncoding
open Libp2pAsm.Waggle


def encodedField (tag : UInt8) (B : List UInt8) : List UInt8 :=
  (tag :: putVarint B.length []) ++ B

def optionalSize (B : Option (List UInt8)) : Nat :=
  (B.map fun bytes => TopicEncoding.encodedSize bytes.length).getD 0

def encodedSize (value : ObjectPieces) : Nat :=
  TopicEncoding.encodedSize value.objectID.length + optionalSize value.piecesMetadata + optionalSize value.pieces

def encode (value : ObjectPieces) : Except Nat (List UInt8) :=
  if encodedSize value < 2^31 then .ok (encodeObjectPieces value) else .error 1

theorem encodedField_length (tag : UInt8) (B : List UInt8) :
    (encodedField tag B).length = TopicEncoding.encodedSize B.length := by
  simp [encodedField, TopicEncoding.encodedSize, TopicEncoding.varintSize_eq_length]
  omega

theorem field_eq (j : Nat) (hj : j < 3) (B : List UInt8) :
    field (j+2) B = encodedField (UInt8.ofNat (18+8*j)) B := by
  have he : (j+2)*8+2 = 18+8*j := by omega
  rw [field, he, putVarint, ite_eq_left (by omega)]
  rfl

theorem wire_length (value : ObjectPieces) :
    (encodeObjectPieces value).length = encodedSize value := by
  rcases value with ⟨object, metadata, pieces⟩
  cases metadata <;> cases pieces <;>
    simp [encodeObjectPieces, appendOptional, encodedSize, optionalSize,
      field_eq 0 (by omega), field_eq 1 (by omega), field_eq 2 (by omega), encodedField_length, Nat.add_assoc]

end Libp2pAsm.X64.Woof.ObjectEncoding
