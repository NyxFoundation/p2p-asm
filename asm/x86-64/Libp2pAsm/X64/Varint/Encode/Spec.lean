import CodecAsm.Refinement.Codec.UnsignedWidth
import CodecAsm.Spec.Codec.ProtobufVarint

namespace Libp2pAsm.X64.Varint.Encode

open CodecAsm.Spec.Codec
open CodecAsm.Refinement.Codec.UnsignedVarint

/-- Reuse the existing bounded LEB128 loop, with ten bytes and the full u64
domain. The multiformats public encoder's 63-bit restriction is not applied. -/
def encode (value : BitVec 64) : Except Error (List UInt8) :=
  UnsignedVarint.encodeLoop 10 value.toNat

theorem encode_total (value : BitVec 64) :
    ∃ bytes, encode value = .ok bytes ∧ 0 < bytes.length ∧ bytes.length ≤ 10 := by
  apply encodeLoop_exists 10 value.toNat (by decide)
  have := value.isLt
  omega

/-- The number of bytes is the unique positive base-128 width of the value. -/
theorem encode_minimal (value : BitVec 64) (bytes : List UInt8)
    (he : encode value = .ok bytes) :
    0 < bytes.length ∧ bytes.length ≤ 10 ∧ value.toNat < 128 ^ bytes.length ∧
      (bytes.length = 1 ∨ 128 ^ (bytes.length - 1) ≤ value.toNat) :=
  encodeLoop_width 10 value.toNat bytes he

/-- The generic base-128 decoder, also given ten bytes of fuel, recovers the
exact u64 value and stops before an arbitrary suffix. No u63 wrapper is used. -/
theorem encode_value (value : BitVec 64) (bytes suffix : List UInt8)
    (he : encode value = .ok bytes) :
    UnsignedVarint.decodeLoop 10 (bytes ++ suffix) 0 0 0 =
      .ok ⟨value.toNat, bytes.length⟩ := by
  simpa using decodeLoop_encodeLoop 10 value.toNat bytes suffix he 0 0 0 (Or.inl rfl)

end Libp2pAsm.X64.Varint.Encode
