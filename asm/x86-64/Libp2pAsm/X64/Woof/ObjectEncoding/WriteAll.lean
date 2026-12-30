import Libp2pAsm.X64.Woof.ObjectEncoding.Optional

namespace Libp2pAsm.X64.Woof.ObjectEncoding
open Kraken (WellFormedLayout)
open Libp2pAsm.Waggle
set_option maxRecDepth 100000
set_option maxHeartbeats 400000

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

theorem writes_object (C B : List UInt8) (p : BitVec 64) (M : Mem 64)
    (hC : C.length = 256) (hB : B.length = inputLength C 0)
    (hn : B.length ≤ 2147483641) (hview : ReadView M (qwordAt C 10) B) :
    Writes C p M (encodedField 18 B) 114 120 := by
  intro s W q R hdi hdx hw hm
  refine label_step rfl ?_
  exact writes_selected C B p M 0 (by omega) hC hB hn hview s W q R hdi hdx hw hm

/-- All optional combinations, including present-empty, produce the wire specification. -/
theorem writes_all (C : List UInt8) (p : BitVec 64) (M : Mem 64) (value : ObjectPieces)
    (hC : C.length = 256) (hmatch : valueMatch C value) (hview : valueViews C M value)
    (hs : encodedSize value < 2^31) : Writes C p M (encodeObjectPieces value) 114 170 := by
  rcases hmatch with ⟨h0, h1, h2⟩
  rcases hview with ⟨hv0, hv1, hv2⟩
  have hs0 : TopicEncoding.encodedSize value.objectID.length < 2^31 := by unfold encodedSize at hs; omega
  have hs1 : optionalSize value.piecesMetadata < 2^31 := by unfold encodedSize at hs; omega
  have hs2 : optionalSize value.pieces < 2^31 := by unfold encodedSize at hs; omega
  have first := writes_object C value.objectID p M hC h0 ((TopicEncoding.valid_size _).mp hs0) hv0
  have middle := writes_optional_1 C p M value.piecesMetadata hC h1 hv1 hs1
  have last := writes_optional_2 C p M value.pieces hC h2 hv2 hs2
  have hfirst : (encodedField 18 value.objectID).length +
      (optionalWire 1 value.piecesMetadata).length ≤ 2^64 := by
    rw [encodedField_length, optionalWire_length]; omega
  have hwhole : ((encodedField 18 value.objectID) ++ optionalWire 1 value.piecesMetadata).length +
      (optionalWire 2 value.pieces).length ≤ 2^64 := by
    simp only [List.length_append, encodedField_length, optionalWire_length]
    unfold encodedSize at hs; omega
  rw [value_wire]
  exact (first.append middle hfirst).append last hwhole

end
end Libp2pAsm.X64.Woof.ObjectEncoding
