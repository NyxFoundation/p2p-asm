import Libp2pAsm.X64.Woof.ProofChunks.Correctness.Loop
import Libp2pAsm.X64.Woof.ProofChunks.Correctness.Geometry

namespace Libp2pAsm.X64.Woof.ProofChunks

open Kraken (WellFormedLayout)
open Std.ExtHashMap

def Unwritten (s t : MachineData) : Prop := Kept s t ∧ t.dmem = s.dmem

theorem Unwritten.refl (s : MachineData) : Unwritten s s := by
  exact ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩, rfl⟩

theorem Unwritten.trans {s t u : MachineData} (h : Unwritten s t) (h' : Unwritten t u) :
    Unwritten s u := by
  obtain ⟨⟨⟨a, b, c, d, e, f⟩, sp, df, di⟩, mem⟩ := h
  obtain ⟨⟨⟨a', b', c', d', e', f'⟩, sp', df', di'⟩, mem'⟩ := h'
  exact ⟨⟨⟨a'.trans a, b'.trans b, c'.trans c, d'.trans d, e'.trans e, f'.trans f⟩,
    sp'.trans sp, df'.trans df, di'.trans di⟩, mem'.trans mem⟩

def outputGuard (C : List UInt8) : Bool :=
  (qwordAt C 12 &&& 7#64 == 0#64) && decide ((qwordAt C 12).toNat + 1024 < 2 ^ 64)

theorem geometry_false_of_output (C : List UInt8) (h : outputGuard C = false) :
    geometryValid C = false := by
  simp only [outputGuard, Bool.and_eq_false_iff, beq_eq_false_iff_ne,
    decide_eq_false_iff_not] at h
  rcases h with h | h <;> simp [geometryValid, h]

theorem separation_matches (s : MachineData) (C : List UInt8)
    (hi : (qwordAt C 10).toNat + (qwordAt C 11).toNat < 2 ^ 64)
    (ho : outputGuard C = true)
    (hsi : s.regs.rsi.toBitVec = qwordAt C 11)
    (h8 : s.regs.r8.toBitVec = qwordAt C 10)
    (h9 : s.regs.r9.toBitVec = qwordAt C 10 + qwordAt C 11)
    (hdx : s.regs.rdx.toBitVec = qwordAt C 12)
    (h10 : s.regs.r10.toBitVec = qwordAt C 12 + 1024#64) :
    separated s = geometryValid C := by
  simp only [outputGuard, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ho
  have hn : (qwordAt C 12).toNat + (1024#64).toNat < 2 ^ 64 := ho.2
  change decide (s.regs.rsi.toBitVec = 0#64 ∨
    s.regs.r9.toBitVec.toNat ≤ s.regs.rdx.toBitVec.toNat ∨
    s.regs.r10.toBitVec.toNat ≤ s.regs.r8.toBitVec.toNat) = _
  rw [hsi, h8, h9, hdx, h10]
  simp only [geometryValid, hi, ho.1, ho.2, decide_true, beq_self_eq_true,
    Bool.true_and, BitVec.toNat_add, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hn]
  congr 1
  have hz : qwordAt C 11 = 0#64 ↔ (qwordAt C 11).toNat = 0 := by
    constructor
    · intro h; rw [h]; rfl
    · intro h; exact BitVec.eq_of_toNat_eq h
  simp only [hz]
  rfl

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

def OutputPost (s : MachineData) (C : List UInt8) (st : MachineState) : Prop :=
  Unwritten s st.data ∧ st.data.regs.rsi = s.regs.rsi ∧
    st.data.regs.r8 = s.regs.r8 ∧ st.data.regs.r9 = s.regs.r9 ∧
    ((outputGuard C = false ∧ st.pc = (exe).addrOf 81) ∨
      (outputGuard C = true ∧ st.pc = (exe).addrOf 48 ∧
        st.data.regs.rdx.toBitVec = qwordAt C 12 ∧
        st.data.regs.r10.toBitVec = qwordAt C 12 + 1024#64))

theorem output_range_exec (s : MachineData) (C : List UInt8) (p : BitVec 64)
    (R : Mem 64 → Prop) (hC : C.length = 256) (hdi : s.regs.rdi.toBitVec = p)
    (hm : s.dmem =⋆ Eq (C.At p) ⋆ R) :
    Eventually (step1 exe) (OutputPost s C) ⟨s, (exe).addrOf 42⟩ := by
  refine load_step 12 rfl hm (by omega) (by omega)
    (by change s.regs.rdi.toBitVec + 96#64 = p + 96#64; rw [hdi]) ?_
  refine test_const_step rfl rfl ?_
  intro f1 hz
  refine jnz_step 81 rfl rfl hz ?_ ?_
  · intro h
    refine Eventually.done _ ⟨?_, rfl, rfl, rfl, .inl ⟨?_, rfl⟩⟩
    · exact ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩, rfl⟩
    · change ¬ qwordAt C 12 &&& 7#64 = 0#64 at h
      simp only [outputGuard, beq_eq_false_iff_ne.mpr h, Bool.false_and]
  · intro halign
    change qwordAt C 12 &&& 7#64 = 0#64 at halign
    refine move_step rfl rfl ?_
    refine add_const_carry_step rfl ?_
    intro f2 hc
    refine jb_step 81 rfl rfl hc ?_ ?_
    · intro h
      change 2 ^ 64 ≤ (qwordAt C 12).toNat + 1024 at h
      refine Eventually.done _ ⟨?_, rfl, rfl, rfl, .inl ⟨?_, rfl⟩⟩
      · exact ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩, rfl⟩
      · simp only [outputGuard, halign, beq_self_eq_true, Bool.true_and, decide_eq_false_iff_not]
        omega
    · intro h
      change ¬ 2 ^ 64 ≤ (qwordAt C 12).toNat + 1024 at h
      refine Eventually.done _ ⟨?_, rfl, rfl, rfl, .inr ⟨?_, rfl, rfl, rfl⟩⟩
      · exact ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩, rfl⟩
      · simp only [outputGuard, halign, beq_self_eq_true, Bool.true_and, decide_eq_true_eq]
        omega

def GeometryPost (s : MachineData) (C : List UInt8) (st : MachineState) : Prop :=
  Unwritten s st.data ∧ st.data.regs.rsi = s.regs.rsi ∧
    ((geometryValid C = false ∧ st.pc = (exe).addrOf 81) ∨
      (geometryValid C = true ∧ st.pc = (exe).addrOf 54 ∧
        st.data.regs.rdx.toBitVec = qwordAt C 12))

theorem geometry_after_input (s : MachineData) (C : List UInt8) (p : BitVec 64)
    (R : Mem 64 → Prop) (hC : C.length = 256) (hdi : s.regs.rdi.toBitVec = p)
    (hm : s.dmem =⋆ Eq (C.At p) ⋆ R)
    (hi : (qwordAt C 10).toNat + (qwordAt C 11).toNat < 2 ^ 64)
    (hsi : s.regs.rsi.toBitVec = qwordAt C 11)
    (h8 : s.regs.r8.toBitVec = qwordAt C 10)
    (h9 : s.regs.r9.toBitVec = qwordAt C 10 + qwordAt C 11) :
    Eventually (step1 exe) (GeometryPost s C) ⟨s, (exe).addrOf 42⟩ := by
  refine eventually_trans _ _ _ _ (output_range_exec s C p R hC hdi hm) ?_
  rintro ⟨t, pc⟩ ⟨hkeep, hsi', h8', h9', hout⟩
  dsimp only at hkeep hsi' h8' h9' hout
  rcases hout with ⟨hbad, hpc⟩ | ⟨hgood, hpc, hdx, h10⟩
  · exact Eventually.done _ ⟨hkeep, hsi', .inl ⟨geometry_false_of_output C hbad, hpc⟩⟩
  · subst pc
    have heq := separation_matches t C hi hgood (by rw [hsi']; exact hsi)
      (by rw [h8']; exact h8) (by rw [h9']; exact h9) hdx h10
    refine eventually_weaken _ _ _ _ ?_ (separation_exec t)
    rintro _ ⟨f, rfl⟩
    have hkeep' : Unwritten s { t with status := f } := hkeep
    refine ⟨hkeep', hsi', ?_⟩
    rw [heq]
    cases hg : geometryValid C with
    | false => exact .inl ⟨rfl, rfl⟩
    | true => exact .inr ⟨rfl, rfl, hdx⟩

theorem geometry_exec (s : MachineData) (C : List UInt8) (p : BitVec 64)
    (R : Mem 64 → Prop) (hC : C.length = 256) (hdi : s.regs.rdi.toBitVec = p)
    (hm : s.dmem =⋆ Eq (C.At p) ⋆ R) (hsi : s.regs.rsi.toBitVec = qwordAt C 11) :
    Eventually (step1 exe) (GeometryPost s C) ⟨s, (exe).addrOf 38⟩ := by
  refine load_step 10 rfl hm (by omega) (by omega)
    (by change s.regs.rdi.toBitVec + 80#64 = p + 80#64; rw [hdi]) ?_
  refine move_step rfl rfl ?_
  refine add_carry_step rfl ?_
  intro f hc
  refine jb_step 81 rfl rfl hc ?_ ?_
  · intro h
    change 2 ^ 64 ≤ (qwordAt C 10).toNat + s.regs.rsi.toBitVec.toNat at h
    rw [hsi] at h
    refine Eventually.done _ ⟨?_, rfl, .inl ⟨?_, rfl⟩⟩
    · exact ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩, rfl⟩
    · simp [geometryValid, Nat.not_lt.mpr h]
  · intro h
    change ¬ 2 ^ 64 ≤ (qwordAt C 10).toNat + s.regs.rsi.toBitVec.toNat at h
    rw [hsi] at h
    refine eventually_weaken _ _ _ _ ?_
      (geometry_after_input _ C p R hC hdi hm (by omega) hsi rfl ?_)
    · rintro st ⟨hkeep, hsi', hout⟩
      exact ⟨hkeep.trans (Unwritten.refl _), hsi', hout⟩
    · change qwordAt C 10 + s.regs.rsi.toBitVec = _
      rw [hsi]

end
end Libp2pAsm.X64.Woof.ProofChunks
