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

/-- The encoder loop decodes in the production protobuf uint64 specification. -/
theorem protobuf_loop (fuel v : Nat) (bytes suffix : List UInt8)
    (he : UnsignedVarint.encodeLoop fuel v = .ok bytes) (idx acc : Nat)
    (hi : fuel + idx = 10) (hv : v < 2 ^ (64 - 7 * idx)) :
    ProtobufVarint.decodeLoop fuel idx acc (bytes ++ suffix) =
      .ok ⟨acc + v * 2 ^ (7 * idx), idx + bytes.length⟩ := by
  induction fuel generalizing v bytes idx acc with
  | zero => simp [UnsignedVarint.encodeLoop] at he
  | succ fuel ih =>
    have h9 : idx = 9 → v < 2 := by intro h; subst h; simpa using hv
    by_cases ht : v < 128
    · simp only [encodeLoop_step, ht, ↓reduceIte, Except.ok.injEq] at he
      subst bytes
      have hb : (Nat.toUInt8 v).toNat = v := by simp; omega
      simp only [List.singleton_append, ProtobufVarint.decodeLoop, hb, List.length_singleton]
      have : (idx == 9 && decide (v > 1)) = false := by
        by_cases h : idx = 9
        · have := h9 h; simp [h]; omega
        · simp [h]
      simp [this, ht, Nat.mod_eq_of_lt ht]
    · cases hr : UnsignedVarint.encodeLoop fuel (v / 128) with
      | error e => simp only [encodeLoop_step, ht, ↓reduceIte, hr] at he; cases he
      | ok tail =>
        simp only [encodeLoop_step, ht, ↓reduceIte, hr, Except.ok.injEq] at he
        subst bytes
        have hi9 : idx < 9 := by
          rcases Nat.lt_or_ge idx 9 with h | h
          · exact h
          · have := h9 (by omega); omega
        have hb : (Nat.toUInt8 (v % 128 + 128)).toNat = v % 128 + 128 := by simp; omega
        have hv' : v / 128 < 2 ^ (64 - 7 * (idx + 1)) := by
          apply (Nat.div_lt_iff_lt_mul (by decide)).2
          rw [show (128:Nat) = 2 ^ 7 from rfl, ← Nat.pow_add]
          rwa [show 64 - 7 * (idx + 1) + 7 = 64 - 7 * idx by omega]
        have := ih (v / 128) tail hr (idx + 1) (acc + (v % 128) * 2 ^ (7 * idx)) (by omega) hv'
        simp only [List.cons_append, ProtobufVarint.decodeLoop, hb]
        rw [show ((v % 128 + 128) % 128) = v % 128 by omega]
        have hne : (idx == 9) = false := by simp; omega
        simp only [hne, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
          show ¬ (v % 128 + 128 < 128) by omega, this, List.length_cons]
        have hp : 2 ^ (7 * (idx + 1)) = 128 * 2 ^ (7 * idx) := by
          rw [show 7 * (idx + 1) = 7 + 7 * idx by omega, Nat.pow_add]
        have hd := Nat.mod_add_div v 128
        congr 2
        · rw [hp, Nat.add_assoc]; congr 1
          rw [← Nat.mul_assoc, ← Nat.add_mul, Nat.mul_comm (v/128), hd]
        · omega

theorem native_specs_round_trip (value : BitVec 64) (bytes suffix : List UInt8)
    (he : encode value = .ok bytes) :
    ProtobufVarint.decode (bytes ++ suffix) = .ok ⟨value.toNat, bytes.length⟩ := by
  simpa [ProtobufVarint.decode] using
    protobuf_loop 10 value.toNat bytes suffix he 0 0 rfl (by simpa using value.isLt)

end Libp2pAsm.X64.Varint.Encode
