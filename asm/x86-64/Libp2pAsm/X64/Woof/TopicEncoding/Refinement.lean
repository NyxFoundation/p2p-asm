import Libp2pAsm.X64.Woof.TopicEncoding.Correctness
import Libp2pAsm.Waggle.SubscriptionRoundtrip

namespace Libp2pAsm.X64.Woof.TopicEncoding

theorem encode_ok (B : List UInt8) (h : B.length ≤ 2147483641) :
    encode B = .ok (Libp2pAsm.Waggle.encodeTopicSubscription ⟨B⟩) := by
  simp [encode, (valid_size B.length).mpr h]

theorem encode_reject (B : List UInt8) (h : 2147483641 < B.length) : encode B = .error 1 := by
  have hs : ¬ encodedSize B.length < 2^31 := by
    intro hs; have := (valid_size B.length).mp hs; omega
  simp only [encode, hs, ↓reduceIte]

theorem resultContext_preserved (C : List UInt8) (hC : C.length = 256)
    (j : Nat) (h10 : j ≠ 10) (h11 : j ≠ 11) (h12 : j ≠ 12) :
    qwordAt (resultContext C) j = qwordAt C j := by
  have h1 := length_setQword (B := C) (j := 10) (BitVec.ofNat 64 (status C)) (by omega)
  unfold resultContext ProofChunks.writeResults
  rw [qwordAt_setQword_ne _ (by rw [length_setQword _ (by omega)]; omega) h12,
    qwordAt_setQword_ne _ (by omega) h11, qwordAt_setQword_ne _ (by omega) h10]

open Kraken.X64 Kraken.X64.Stack Kraken.X64.SysV Std.ExtHashMap in
/-- Machine bytes, the executable specification, the wire specification, and roundtrip agree. -/
theorem end_to_end [Kraken.WellFormedLayout program] (C B W : List UInt8)
    (p : BitVec 64) (ra : Int64) (R : Mem 64 → Prop)
    (hC : C.length = 256) (hB : B.length = (qwordAt C 11).toNat)
    (hW : W.length = encodedSize B.length) (hz : status C = 0) :
    (Kraken.Program.toExecutable program).ProcSpec
      ((Kraken.Program.toExecutable program).addrOf 0) ra
      (fun s => Call 0 (Eq (C.At p) ⋆
        (Eq (B.At (qwordAt C 10)) ⋆ (Eq (W.At (qwordAt C 12)) ⋆ R))) ra s ∧
        s.regs.rdi.toBitVec = p)
      (fun s t => ∃ O,
        encode B = .ok O ∧ O = Libp2pAsm.Waggle.encodeTopicSubscription ⟨B⟩ ∧
        Libp2pAsm.Waggle.decodeTopicSubscription O = some ⟨B⟩ ∧
        Ret 0 (Eq ((resultContext C).At p) ⋆
          (Eq (B.At (qwordAt C 10)) ⋆ (Eq (O.At (qwordAt C 12)) ⋆ R))) ra s t ∧
        t.regs.rax.toBitVec = 0#64) := by
  intro s hs
  have hn : B.length ≤ 2147483641 := by rw [hB]; exact status_success_length hz
  have execution := encodeTopicSubscription_spec C B W p ra R hC (fun _ => ⟨hB, hW⟩) s
    (by simpa only [dataFrame, hz, ↓reduceIte] using hs)
  refine eventually_weaken _ _ _ _ ?_ execution
  rintro st ⟨hpc, hr, hax⟩
  refine ⟨hpc, Libp2pAsm.Waggle.encodeTopicSubscription ⟨B⟩, encode_ok B hn, rfl, ?_, ?_, ?_⟩
  · exact Libp2pAsm.Waggle.decode_encode_topicSubscription ⟨B⟩
      (by rw [wire_length]; exact (valid_size B.length).mpr hn)
  · simpa only [dataFrame, hz, ↓reduceIte] using hr
  · simpa only [hz] using hax

end Libp2pAsm.X64.Woof.TopicEncoding
