import Libp2pAsm.X64.Woof.TopicEncoding.Model
import Libp2pAsm.X64.Woof.TopicEncoding.Separation

namespace Libp2pAsm.X64.Woof.TopicEncoding
open Kraken (WellFormedLayout)
open Std.ExtHashMap
open ProofChunks (Unwritten)
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem separation_matches (s : MachineData) (C : List UInt8)
    (hi : (qwordAt C 10).toNat + (qwordAt C 11).toNat < 2^64)
    (ho : (qwordAt C 12).toNat + encodedSize (qwordAt C 11).toNat < 2^64)
    (hsi : s.regs.rsi.toBitVec = qwordAt C 11)
    (h9 : s.regs.r9.toBitVec = qwordAt C 10)
    (h10 : s.regs.r10.toBitVec = qwordAt C 10 + qwordAt C 11)
    (hdx : s.regs.rdx.toBitVec = qwordAt C 12)
    (h11 : s.regs.r11.toBitVec = qwordAt C 12 +
      BitVec.ofNat 64 (encodedSize (qwordAt C 11).toNat)) :
    separated s = geometryValid C := by
  have hs : encodedSize (qwordAt C 11).toNat < 2^64 := by omega
  change decide (s.regs.rsi.toBitVec = 0#64 ∨
    s.regs.r10.toBitVec.toNat ≤ s.regs.rdx.toBitVec.toNat ∨
    s.regs.r11.toBitVec.toNat ≤ s.regs.r9.toBitVec.toNat) = _
  rw [hsi, h9, h10, hdx, h11]
  simp only [geometryValid, hi, ho, decide_true, Bool.true_and,
    BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi,
    Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt ho]
  have hz : qwordAt C 11 = 0#64 ↔ (qwordAt C 11).toNat = 0 := by
    constructor
    · intro h; rw [h]; rfl
    · intro h; exact BitVec.eq_of_toNat_eq h
  simp only [hz]

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

def GeometryPost (s : MachineData) (C : List UInt8) (st : MachineState) : Prop :=
  Unwritten s st.data ∧ st.data.regs.rsi = s.regs.rsi ∧ st.data.regs.r8 = s.regs.r8 ∧
    st.pc = (exe).addrOf (if geometryValid C then 61 else 101) ∧
    (geometryValid C = true → st.data.regs.r9.toBitVec = qwordAt C 10 ∧
      st.data.regs.rdx.toBitVec = qwordAt C 12)

theorem output_range (s : MachineData) (C : List UInt8) (p : BitVec 64)
    (R : Mem 64 → Prop) (hC : C.length = 256) (hdi : s.regs.rdi.toBitVec = p)
    (hm : s.dmem =⋆ Eq (C.At p) ⋆ R)
    (hi : (qwordAt C 10).toNat + (qwordAt C 11).toNat < 2^64)
    (hs : encodedSize (qwordAt C 11).toNat < 2^64)
    (hsi : s.regs.rsi.toBitVec = qwordAt C 11)
    (h8 : s.regs.r8.toBitVec = BitVec.ofNat 64 (encodedSize (qwordAt C 11).toNat))
    (h9 : s.regs.r9.toBitVec = qwordAt C 10)
    (h10 : s.regs.r10.toBitVec = qwordAt C 10 + qwordAt C 11) :
    Eventually (step1 exe) (GeometryPost s C) ⟨s, (exe).addrOf 51⟩ := by
  refine load_step 12 rfl hm (by omega) (by omega)
    (by change s.regs.rdi.toBitVec + 96#64 = p+96#64; rw [hdi]) ?_
  refine move_step rfl rfl ?_
  refine add_carry_step rfl ?_; intro f hc
  refine jb_step 101 rfl rfl hc ?_ ?_
  · intro h
    change 2^64 ≤ (qwordAt C 12).toNat + s.regs.r8.toNat at h
    have hg : geometryValid C = false := by
      change 2^64 ≤ (qwordAt C 12).toNat + s.regs.r8.toBitVec.toNat at h
      rw [h8, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hs] at h
      simp [geometryValid, Nat.not_lt.mpr h]
    refine Eventually.done _ ⟨Unwritten.refl s, rfl, rfl, ?_, ?_⟩
    · simp [hg]
    · simp [hg]
  · intro h
    have ho : (qwordAt C 12).toNat + encodedSize (qwordAt C 11).toNat < 2^64 := by
      change ¬ 2^64 ≤ (qwordAt C 12).toNat + s.regs.r8.toBitVec.toNat at h
      rw [h8, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hs] at h; omega
    refine eventually_weaken _ _ _ _ ?_ (separation_exec _)
    rintro _ ⟨f', rfl⟩
    have heq := separation_matches
      { s with regs := { s.regs with
        rdx := ⟨qwordAt C 12⟩
        r11 := ⟨qwordAt C 12 + s.regs.r8.toBitVec⟩ } } C hi ho hsi h9 h10 rfl
      (show qwordAt C 12 + s.regs.r8.toBitVec = _ by rw [h8])
    refine ⟨Unwritten.refl s, rfl, rfl, ?_, fun _ => ⟨h9, rfl⟩⟩
    change (if separated _ then _ else _) = _
    dsimp only [separated, stateOf, Reg64s.get64, Reg64s.set64] at heq ⊢
    have hp := congrArg (fun b : Bool => if b then (exe).addrOf 61 else (exe).addrOf 101) heq
    exact hp.trans (by cases geometryValid C <;> rfl)

theorem geometry_exec (s : MachineData) (C : List UInt8) (p : BitVec 64)
    (R : Mem 64 → Prop) (hC : C.length = 256) (hdi : s.regs.rdi.toBitVec = p)
    (hm : s.dmem =⋆ Eq (C.At p) ⋆ R) (hs : encodedSize (qwordAt C 11).toNat < 2^64)
    (hsi : s.regs.rsi.toBitVec = qwordAt C 11)
    (h8 : s.regs.r8.toBitVec = BitVec.ofNat 64 (encodedSize (qwordAt C 11).toNat)) :
    Eventually (step1 exe) (GeometryPost s C) ⟨s, (exe).addrOf 47⟩ := by
  refine load_step 10 rfl hm (by omega) (by omega)
    (by change s.regs.rdi.toBitVec+80#64 = p+80#64; rw [hdi]) ?_
  refine move_step rfl rfl ?_
  refine add_carry_step rfl ?_; intro f hc
  refine jb_step 101 rfl rfl hc ?_ ?_
  · intro h
    change 2^64 ≤ (qwordAt C 10).toNat + s.regs.rsi.toBitVec.toNat at h
    rw [hsi] at h
    have hg : geometryValid C = false := by simp [geometryValid, Nat.not_lt.mpr h]
    refine Eventually.done _ ⟨Unwritten.refl s, rfl, rfl, ?_, ?_⟩
    · simp [hg]
    · simp [hg]
  · intro h
    change ¬ 2^64 ≤ (qwordAt C 10).toNat + s.regs.rsi.toBitVec.toNat at h
    rw [hsi] at h
    refine eventually_weaken _ _ _ _ ?_ (output_range _ C p R hC hdi hm
      (by omega) hs hsi h8 rfl (by change qwordAt C 10 + s.regs.rsi.toBitVec = _; rw [hsi]))
    rintro st ⟨hk, hsi', h8', hp, ho⟩
    exact ⟨hk, hsi', h8', hp, ho⟩

end
end Libp2pAsm.X64.Woof.TopicEncoding
