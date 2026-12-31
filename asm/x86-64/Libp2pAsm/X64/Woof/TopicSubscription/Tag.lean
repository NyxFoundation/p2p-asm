import Libp2pAsm.X64.Woof.TopicSubscription.Dispatch

namespace Libp2pAsm.X64.Woof.TopicSubscription

open Kraken (WellFormedLayout)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def tagValid (tag : Nat) : Prop := 8 ≤ tag ∧ tag < 2 ^ 32
instance (tag : Nat) : Decidable (tagValid tag) := inferInstanceAs (Decidable (_ ∧ _))

def tagChecked (s : MachineData) (f : StatusFlags) : MachineData :=
  { s with
    regs := { s.regs with r11 := 4294967296 }
    status := f }

def tagReady (s : MachineData) (f : StatusFlags) : MachineData :=
  { s with
    regs := { s.regs with
      r11 := 4294967296
      r10 := s.regs.rax
      rax := ⟨s.regs.rax.toBitVec &&& 7#64⟩ }
    status := f }

theorem wire_mask (tag : BitVec 64) : (tag &&& 7#64).toNat = tag.toNat % 8 := by
  change (tag &&& BitVec.ofNat 64 (2 ^ 3 - 1)).toNat = _
  rw [BitVec.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod tag.toNat 3

theorem tag_valid_iff (tag : Nat) : tagValid tag ↔ ¬ (tag ≥ 2 ^ 32 ∨ tag / 8 = 0) := by
  simp only [tagValid]
  omega

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

theorem tag_validate (s : MachineData) :
    Eventually (step1 exe)
      (fun st => ∃ f, if tagValid s.regs.rax.toNat then
        st = ⟨tagReady s f, (exe).addrOf 116⟩
        else st = ⟨tagChecked s f, (exe).addrOf 201⟩)
      ⟨s, (exe).addrOf 108⟩ := by
  refine label_step rfl ?_
  refine const_step rfl rfl ?_
  refine cmp_step rfl rfl rfl ?_
  intro f _ hc
  refine jae_step 201 rfl rfl hc ?_ ?_
  · intro h
    change ¬ s.regs.rax.toNat < 2 ^ 32 at h
    exact Eventually.done _ ⟨f, by rw [ite_eq_right (fun hh => h hh.2)]; rfl⟩
  · intro h
    change s.regs.rax.toNat < 2 ^ 32 at h
    refine cmp_const_step rfl rfl rfl ?_
    intro f' _ hc'
    refine jb_step 201 rfl rfl hc' ?_ ?_
    · intro h'
      change s.regs.rax.toNat < 8 at h'
      exact Eventually.done _ ⟨f', by rw [ite_eq_right (fun hh => by have := hh.1; omega)]; rfl⟩
    · intro h'
      change ¬ s.regs.rax.toNat < 8 at h'
      refine move_step rfl rfl ?_
      refine and_const_step rfl ?_
      intro f''
      exact Eventually.done _ ⟨f'', by rw [ite_eq_left ⟨by omega, h⟩]; rfl⟩

theorem tag_dispatch (s : MachineData) :
    Eventually (step1 exe)
      (fun st => ∃ f, if tagValid s.regs.rax.toNat then
        st = ⟨tagReady s f, (exe).addrOf (wireTarget (s.regs.rax.toNat % 8))⟩
        else st = ⟨tagChecked s f, (exe).addrOf 201⟩)
      ⟨s, (exe).addrOf 108⟩ := by
  refine eventually_trans _ _ _ _ (tag_validate s) ?_
  intro st hs
  rcases hs with ⟨f, hs⟩
  by_cases hv : tagValid s.regs.rax.toNat
  · rw [ite_eq_left hv] at hs
    subst hs
    refine eventually_weaken _ _ _ _ ?_ (wire_dispatch (tagReady s f))
    rintro st ⟨f', hs, hp⟩
    refine ⟨f', ?_⟩
    rw [ite_eq_left hv]
    cases st
    dsimp only at hs hp
    cases hs
    change _ = (exe).addrOf (wireTarget ((s.regs.rax.toBitVec &&& 7#64).toNat)) at hp
    rw [wire_mask] at hp
    rw [hp]
    rfl
  · rw [ite_eq_right hv] at hs
    exact Eventually.done _ ⟨f, by rw [ite_eq_right hv]; exact hs⟩

end
end Libp2pAsm.X64.Woof.TopicSubscription
