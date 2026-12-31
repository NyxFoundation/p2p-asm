import Libp2pAsm.X64.Woof.TopicSubscription.BufferRanges

namespace Libp2pAsm.X64.Woof.TopicSubscription

theorem geometry_false_of_output (C : List UInt8) (h : outputGuard C = false) :
    geometryValid C = false := by
  simp only [outputGuard, Bool.and_eq_false_iff, beq_eq_false_iff_ne,
    decide_eq_false_iff_not] at h
  rcases h with h | h <;> simp [geometryValid, h]

theorem geometry_false_of_scratch (C : List UInt8) (h : scratchGuard C = false) :
    geometryValid C = false := by
  simp only [scratchGuard, Bool.and_eq_false_iff, beq_eq_false_iff_ne,
    decide_eq_false_iff_not] at h
  rcases h with h | h <;> simp [geometryValid, h]

theorem input_end_nat (s : MachineData) (C : List UInt8)
    (hi : (qwordAt C 10).toNat + (qwordAt C 11).toNat < 2 ^ 64)
    (hdx : s.regs.rdx.toBitVec = qwordAt C 10 + qwordAt C 11) :
    s.regs.rdx.toNat = (qwordAt C 10).toNat + (qwordAt C 11).toNat := by
  change s.regs.rdx.toBitVec.toNat = _
  rw [hdx, BitVec.toNat_add, Nat.mod_eq_of_lt hi]

theorem empty_input_iff (s : MachineData) (C : List UInt8)
    (hi : (qwordAt C 10).toNat + (qwordAt C 11).toNat < 2 ^ 64)
    (hsi : s.regs.rsi.toBitVec = qwordAt C 10)
    (hdx : s.regs.rdx.toBitVec = qwordAt C 10 + qwordAt C 11) :
    s.regs.rsi = s.regs.rdx ↔ (qwordAt C 11).toNat = 0 := by
  rw [← UInt64.toBitVec_inj, ← BitVec.toNat_inj]
  change s.regs.rsi.toBitVec.toNat = s.regs.rdx.toNat ↔ _
  rw [hsi, input_end_nat s C hi hdx]
  omega

theorem separation_matches (s : MachineData) (C : List UInt8)
    (hi : (qwordAt C 10).toNat + (qwordAt C 11).toNat < 2 ^ 64)
    (ho : outputGuard C = true) (hs : scratchGuard C = true)
    (hsi : s.regs.rsi.toBitVec = qwordAt C 10)
    (hdx : s.regs.rdx.toBitVec = qwordAt C 10 + qwordAt C 11)
    (h10 : s.regs.r10.toBitVec = qwordAt C 12)
    (h11 : s.regs.r11.toBitVec = qwordAt C 12 + 16#64)
    (h8 : s.regs.r8.toBitVec = qwordAt C 2)
    (h9 : s.regs.r9.toBitVec = qwordAt C 2 + 816#64) :
    machineSeparated s = geometryValid C := by
  simp only [outputGuard, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ho
  simp only [scratchGuard, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hs
  have h11n : s.regs.r11.toNat = (qwordAt C 12).toNat + 16 := by
    change s.regs.r11.toBitVec.toNat = _
    rw [h11, BitVec.toNat_add]
    change ((qwordAt C 12).toNat + 16) % 2 ^ 64 = _
    exact Nat.mod_eq_of_lt ho.2
  have h9n : s.regs.r9.toNat = (qwordAt C 2).toNat + 816 := by
    change s.regs.r9.toBitVec.toNat = _
    rw [h9, BitVec.toNat_add]
    change ((qwordAt C 2).toNat + 816) % 2 ^ 64 = _
    exact Nat.mod_eq_of_lt hs.2
  have hsin : s.regs.rsi.toNat = (qwordAt C 10).toNat := congrArg BitVec.toNat hsi
  have h10n : s.regs.r10.toNat = (qwordAt C 12).toNat := congrArg BitVec.toNat h10
  have h8n : s.regs.r8.toNat = (qwordAt C 2).toNat := congrArg BitVec.toNat h8
  unfold machineSeparated inputScratch outputScratch
  simp only [empty_input_iff s C hi hsi hdx, input_end_nat s C hi hdx, h11n, h9n, hsin, h10n, h8n]
  simp only [geometryValid, hi, ho.1, ho.2, hs.1, hs.2, decide_true, beq_self_eq_true,
    Bool.true_and, separated]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  omega

end Libp2pAsm.X64.Woof.TopicSubscription
