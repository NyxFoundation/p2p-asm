import Libp2pAsm.X64.Woof.TopicSubscription.VarintStep

namespace Libp2pAsm.X64.Woof.TopicSubscription

open Kraken (WellFormedLayout)
open CodecAsm.Spec.Codec (Decoded)
open CodecAsm.Spec.Codec.ProtobufVarint (decodeLoop)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- A varint may change exactly four caller-saved registers and arithmetic flags. -/
def varintSaved (s : MachineData) : MachineData :=
  { s with
    regs := { s.regs with rax := 0, rcx := 0, rsi := 0, r11 := 0 }
    status := .mk false false false false false false }

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

def VarintPost (s : MachineData) (p : BitVec 64) (start : Nat)
    (decoded : Except CodecAsm.Spec.Codec.Error Decoded) (st : MachineState) : Prop :=
  varintSaved st.data = varintSaved s ∧
  match decoded with
  | .error _ => st.pc = (exe).addrOf 201
  | .ok result => st.pc = (exe).addrOf 103 ∧
    st.data.regs.rax.toBitVec = BitVec.ofNat 64 result.value ∧
    st.data.regs.rsi.toBitVec = p + BitVec.ofNat 64 (start + result.consumed)

/-- Every uint64 varint, including truncation and overflow, reaches the correct exit. -/
theorem varint_loop (fuel index value start : Nat) (B : List UInt8) (p : BitVec 64)
    (R : Mem 64 → Prop) (s : MachineData) (hi : index ≤ 9) (hf : index + fuel = 10)
    (hv : value < 2 ^ (7 * index)) (ho : start + index ≤ B.length) (hl : B.length < 2 ^ 64)
    (hsi : s.regs.rsi.toBitVec = p + BitVec.ofNat 64 (start + index))
    (hdx : s.regs.rdx.toBitVec = p + BitVec.ofNat 64 B.length)
    (hax : s.regs.rax.toBitVec = BitVec.ofNat 64 value)
    (hcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 (7 * index))
    (hm : s.dmem =⋆ Eq (B.At p) ⋆ R) :
    Eventually (step1 exe)
      (VarintPost s p start (decodeLoop fuel index value (B.drop (start + index))))
      ⟨s, (exe).addrOf 83⟩ := by
  induction fuel generalizing index value s with
  | zero => omega
  | succ fuel ih =>
    have hend : s.regs.rsi = s.regs.rdx ↔ start + index = B.length := by
      rw [← UInt64.toBitVec_inj, hsi, hdx]
      exact address_injective p _ _ (by omega) hl
    refine eventually_trans _ _ _ _ (varint_end_guard s) ?_
    rintro ⟨t, pc⟩ ⟨f0, rfl, hpc⟩
    by_cases heof : start + index = B.length
    · rw [ite_eq_left (hend.mpr heof)] at hpc
      dsimp only at hpc
      subst pc
      refine Eventually.done _ ⟨rfl, ?_⟩
      simp only [heof, List.drop_length, decodeLoop]
    · have hoff : start + index < B.length := by omega
      rw [ite_eq_right (fun h => heof (hend.mp h))] at hpc
      dsimp only at hpc
      subst pc
      refine eventually_trans _ _ _ _
        (varint_load { s with status := f0 } B p R (start + index) hoff
          (by omega) hsi hm) ?_
      rintro ⟨t, pc⟩ ⟨f1, hstate⟩
      cases hstate
      let byte := B[start + index]
      let loaded := byteLoaded { s with status := f0 } byte f1
      have hdrop := List.drop_eq_getElem_cons hoff
      change B.drop (start + index) = byte :: B.drop (start + index + 1) at hdrop
      have hlast : (loaded.regs.rcx.toBitVec = 63#64 ∧ 1 < loaded.regs.r11.toNat) ↔
          (index = 9 ∧ 1 < byte.toNat) := by
        change (s.regs.rcx.toBitVec = 63#64 ∧ 1 < (BitVec.ofNat 64 byte.toNat).toNat) ↔ _
        simp only [hcx, index_is_last index hi, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (show byte.toNat < 2 ^ 64 by have := byte.toNat_lt; omega)]
      refine eventually_trans _ _ _ _ (varint_tenth_guard loaded) ?_
      rintro ⟨t, pc⟩ ⟨f2, rfl, hpc⟩
      by_cases hbad : index = 9 ∧ 1 < byte.toNat
      · rw [ite_eq_left (hlast.mpr hbad)] at hpc
        dsimp only at hpc
        subst pc
        refine Eventually.done _ ⟨rfl, ?_⟩
        simp only [hdrop, decodeLoop, show (index == 9) = true by simp [hbad.1],
          show decide (byte.toNat > 1) = true from decide_eq_true hbad.2,
          Bool.and_self, ↓reduceIte]
      · rw [ite_eq_right (fun h => hbad (hlast.mp h))] at hpc
        dsimp only at hpc
        subst pc
        have hguard : ¬ (index == 9 && decide (byte.toNat > 1)) = true := by
          simpa only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] using hbad
        refine eventually_trans _ _ _ _
          (varint_accumulate { loaded with status := f2 } byte index value hi hv hax hcx rfl) ?_
        rintro ⟨t, pc⟩ ⟨f3, rfl, hpc⟩
        by_cases hsmall : byte.toNat < 128
        · rw [ite_eq_left hsmall] at hpc
          dsimp only at hpc
          subst pc
          refine Eventually.done _ ⟨rfl, ?_⟩
          simp only [hdrop, decodeLoop, hguard, Bool.false_eq_true, ↓reduceIte, hsmall]
          refine ⟨trivial, rfl, ?_⟩
          change s.regs.rsi.toBitVec + 1#64 = p + BitVec.ofNat 64 (start + (index + 1))
          rw [hsi, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]
        · rw [ite_eq_right hsmall] at hpc
          dsimp only at hpc
          subst pc
          have hindex : index < 9 := by
            by_cases heq : index = 9
            · exact False.elim (hbad ⟨heq, by omega⟩)
            · omega
          have hnext := digit_bound value (byte.toNat % 128) (7 * index) hv
            (Nat.mod_lt _ (by decide))
          let next := accumulated { loaded with status := f2 } byte index value f3
          have hsi' : next.regs.rsi.toBitVec = p + BitVec.ofNat 64 (start + (index + 1)) := by
            change s.regs.rsi.toBitVec + 1#64 = _
            rw [hsi, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]
          have hcx' : next.regs.rcx.toBitVec = BitVec.ofNat 64 (7 * (index + 1)) := by
            simp only [next, accumulated, hsmall, ↓reduceIte, Nat.mul_add, Nat.mul_one]
          refine eventually_weaken _ _ _ _ ?_
            (ih (index + 1) _ next (by omega) (by omega)
              (by simpa only [Nat.mul_add, Nat.mul_one] using hnext)
              (by omega) hsi' hdx rfl hcx' hm)
          intro st hp
          simp only [VarintPost] at hp ⊢
          refine ⟨hp.1, ?_⟩
          simpa only [hdrop, decodeLoop, hguard, Bool.false_eq_true, ↓reduceIte,
            hsmall, Nat.add_assoc] using hp.2

theorem varint_exec (start : Nat) (B : List UInt8) (p : BitVec 64)
    (R : Mem 64 → Prop) (s : MachineData) (ho : start ≤ B.length) (hl : B.length < 2 ^ 64)
    (hsi : s.regs.rsi.toBitVec = p + BitVec.ofNat 64 start)
    (hdx : s.regs.rdx.toBitVec = p + BitVec.ofNat 64 B.length)
    (hm : s.dmem =⋆ Eq (B.At p) ⋆ R) :
    Eventually (step1 exe)
      (VarintPost s p start (CodecAsm.Spec.Codec.ProtobufVarint.decode (B.drop start)))
      ⟨s, (exe).addrOf 80⟩ := by
  refine label_step rfl ?_
  refine const_step rfl rfl ?_
  refine const_step rfl rfl ?_
  refine eventually_weaken _ _ _ _ ?_
    (varint_loop 10 0 0 start B p R _ (by decide) rfl (by decide)
      (by simpa using ho) hl (by simpa only [stateOf, Reg64s.set64, Nat.add_zero] using hsi)
      hdx rfl rfl hm)
  intro st h
  exact h

end
end Libp2pAsm.X64.Woof.TopicSubscription
