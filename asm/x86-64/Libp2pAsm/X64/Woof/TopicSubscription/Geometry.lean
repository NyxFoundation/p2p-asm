import Libp2pAsm.X64.Woof.TopicSubscription.GeometryModel

namespace Libp2pAsm.X64.Woof.TopicSubscription

open Kraken (WellFormedLayout)
open ProofChunks (Unwritten)

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

def GeometryPost (s : MachineData) (C : List UInt8) (st : MachineState) : Prop :=
  Unwritten s st.data ∧
    ((geometryValid C = false ∧ st.pc = (exe).addrOf 198) ∨
      (geometryValid C = true ∧ st.pc = (exe).addrOf 71 ∧
        st.data.regs.rsi.toBitVec = qwordAt C 10 ∧
        st.data.regs.rdx.toBitVec = qwordAt C 10 + qwordAt C 11 ∧
        st.data.regs.r8.toBitVec = qwordAt C 2))

theorem geometry_scratch (s : MachineData) (C : List UInt8) (p : BitVec 64)
    (R : Mem 64 → Prop) (hC : C.length = 256) (hdi : s.regs.rdi.toBitVec = p)
    (hm : s.dmem =⋆ Eq (C.At p) ⋆ R)
    (hi : (qwordAt C 10).toNat + (qwordAt C 11).toNat < 2 ^ 64)
    (ho : outputGuard C = true) (hsi : s.regs.rsi.toBitVec = qwordAt C 10)
    (hdx : s.regs.rdx.toBitVec = qwordAt C 10 + qwordAt C 11)
    (h10 : s.regs.r10.toBitVec = qwordAt C 12)
    (h11 : s.regs.r11.toBitVec = qwordAt C 12 + 16#64) :
    Eventually (step1 exe) (GeometryPost s C) ⟨s, (exe).addrOf 49⟩ := by
  refine eventually_trans _ _ _ _ (scratch_range_exec s C p R hC hdi hm) ?_
  rintro ⟨t, pc⟩ ⟨hk, hsi', hdx', h10', h11', hs⟩
  dsimp only at hk hsi' hdx' h10' h11' hs
  rcases hs with ⟨hbad, hpc⟩ | ⟨hgood, hpc, h8, h9⟩
  · exact Eventually.done _ ⟨hk, .inl ⟨geometry_false_of_scratch C hbad, hpc⟩⟩
  · subst pc
    have hinput : t.regs.rsi.toBitVec = qwordAt C 10 := by rw [hsi']; exact hsi
    have hend : t.regs.rdx.toBitVec = qwordAt C 10 + qwordAt C 11 := by rw [hdx']; exact hdx
    have heq := separation_matches t C hi ho hgood hinput hend
      (by rw [h10']; exact h10) (by rw [h11']; exact h11) h8 h9
    refine eventually_weaken _ _ _ _ ?_ (separation_exec t)
    rintro _ ⟨f, rfl⟩
    refine ⟨hk, ?_⟩
    rw [heq]
    cases hg : geometryValid C with
    | false => exact .inl ⟨rfl, rfl⟩
    | true => exact .inr ⟨rfl, rfl, hinput, hend, h8⟩

theorem geometry_output (s : MachineData) (C : List UInt8) (p : BitVec 64)
    (R : Mem 64 → Prop) (hC : C.length = 256) (hdi : s.regs.rdi.toBitVec = p)
    (hm : s.dmem =⋆ Eq (C.At p) ⋆ R)
    (hi : (qwordAt C 10).toNat + (qwordAt C 11).toNat < 2 ^ 64)
    (hsi : s.regs.rsi.toBitVec = qwordAt C 10)
    (hdx : s.regs.rdx.toBitVec = qwordAt C 10 + qwordAt C 11) :
    Eventually (step1 exe) (GeometryPost s C) ⟨s, (exe).addrOf 43⟩ := by
  refine eventually_trans _ _ _ _ (output_range_exec s C p R hC hdi hm) ?_
  rintro ⟨t, pc⟩ ⟨hk, hsi', hdx', hs⟩
  dsimp only at hk hsi' hdx' hs
  rcases hs with ⟨hbad, hpc⟩ | ⟨hgood, hpc, h10, h11⟩
  · exact Eventually.done _ ⟨hk, .inl ⟨geometry_false_of_output C hbad, hpc⟩⟩
  · subst pc
    refine eventually_weaken _ _ _ _ ?_ (geometry_scratch t C p R hC
      (by rw [hk.1.2.2.2]; exact hdi) (by rw [hk.2]; exact hm) hi hgood
      (by rw [hsi']; exact hsi) (by rw [hdx']; exact hdx) h10 h11)
    rintro st ⟨hk', hout⟩
    exact ⟨hk.trans hk', hout⟩

theorem geometry_exec (s : MachineData) (C : List UInt8) (p : BitVec 64)
    (R : Mem 64 → Prop) (hC : C.length = 256) (hdi : s.regs.rdi.toBitVec = p)
    (hm : s.dmem =⋆ Eq (C.At p) ⋆ R) (hax : s.regs.rax.toBitVec = qwordAt C 11) :
    Eventually (step1 exe) (GeometryPost s C) ⟨s, (exe).addrOf 39⟩ := by
  refine load_step 10 rfl hm (by omega) (by omega)
    (by change s.regs.rdi.toBitVec + 80#64 = p + 80#64; rw [hdi]) ?_
  refine move_step rfl rfl ?_
  refine add_carry_step rfl ?_
  intro f hc
  refine jb_step 198 rfl rfl hc ?_ ?_
  · intro h
    change 2 ^ 64 ≤ (qwordAt C 10).toNat + s.regs.rax.toBitVec.toNat at h
    rw [hax] at h
    refine Eventually.done _ ⟨Unwritten.refl s, .inl ⟨?_, rfl⟩⟩
    simp [geometryValid, Nat.not_lt.mpr h]
  · intro h
    change ¬ 2 ^ 64 ≤ (qwordAt C 10).toNat + s.regs.rax.toBitVec.toNat at h
    rw [hax] at h
    refine eventually_weaken _ _ _ _ ?_
      (geometry_output _ C p R hC hdi hm (by omega) rfl ?_)
    · rintro st ⟨hk, hp⟩
      exact ⟨hk, hp⟩
    · change qwordAt C 10 + s.regs.rax.toBitVec = _
      rw [hax]

end
end Libp2pAsm.X64.Woof.TopicSubscription
