import Libp2pAsm.X64.Woof.ObjectEncoding.Correctness
import Libp2pAsm.Waggle.ObjectsRoundtrip

namespace Libp2pAsm.X64.Woof.ObjectEncoding

theorem encode_ok (value : Libp2pAsm.Waggle.ObjectPieces) (h : encodedSize value < 2^31) :
    encode value = .ok (Libp2pAsm.Waggle.encodeObjectPieces value) := by simp [encode, h]

theorem encode_reject (value : Libp2pAsm.Waggle.ObjectPieces) (h : 2^31 ≤ encodedSize value) :
    encode value = .error 1 := by simp [encode, Nat.not_lt.mpr h]

theorem resultContext_preserved (C : List UInt8) (hC : C.length = 256)
    (j : Nat) (h10 : j ≠ 10) (h11 : j ≠ 11) (h12 : j ≠ 12) :
    qwordAt (resultContext C) j = qwordAt C j := by
  have h1 := length_setQword (B := C) (j := 10) (BitVec.ofNat 64 (status C)) (by omega)
  unfold resultContext ProofChunks.writeResults
  rw [qwordAt_setQword_ne _ (by rw [length_setQword _ (by omega)]; omega) h12,
    qwordAt_setQword_ne _ (by omega) h11, qwordAt_setQword_ne _ (by omega) h10]

open Kraken.X64 Kraken.X64.Stack Kraken.X64.SysV Std.ExtHashMap in
/-- One statement connects native output, the executable spec, and the Waggle wire spec. -/
theorem end_to_end [Kraken.WellFormedLayout program] (C W : List UInt8) (p : BitVec 64)
    (M : Mem 64) (value : Libp2pAsm.Waggle.ObjectPieces) (ra : Int64) (R : Mem 64 → Prop)
    (hC : C.length = 256) (hmatch : valueMatch C value) (hview : valueViews C M value)
    (hW : W.length = encodedSize value) (hz : status C = 0) :
    (Kraken.Program.toExecutable program).ProcSpec
      ((Kraken.Program.toExecutable program).addrOf 0) ra
      (fun s => Call 0 (Eq (C.At p) ⋆ (Eq M ⋆ (Eq (W.At (qwordAt C 17)) ⋆ R))) ra s ∧
        s.regs.rdi.toBitVec = p)
      (fun s t => ∃ O,
        encode value = .ok O ∧ O = Libp2pAsm.Waggle.encodeObjectPieces value ∧
        Libp2pAsm.Waggle.decodeObjectPieces O = some value ∧
        Ret 0 (Eq ((resultContext C).At p) ⋆ (Eq M ⋆ (Eq (O.At (qwordAt C 17)) ⋆ R))) ra s t ∧
        t.regs.rax.toBitVec = 0#64) := by
  intro s hs
  have hsize : encodedSize value < 2^31 := by rw [value_size hmatch]; exact status_size hz
  have execution := encodeObjectPieces_spec C W p M value ra R hC (fun _ => ⟨hmatch, hview, hW⟩) s
    (by simpa only [dataFrame, hz, ↓reduceIte] using hs)
  refine eventually_weaken _ _ _ _ ?_ execution
  rintro st ⟨hpc, hr, ha⟩
  refine ⟨hpc, Libp2pAsm.Waggle.encodeObjectPieces value, encode_ok value hsize, rfl, ?_, ?_, ?_⟩
  · exact Libp2pAsm.Waggle.decode_encode_objectPieces value (by rwa [wire_length])
  · simpa only [dataFrame, hz, ↓reduceIte] using hr
  · simpa only [hz] using ha

end Libp2pAsm.X64.Woof.ObjectEncoding
