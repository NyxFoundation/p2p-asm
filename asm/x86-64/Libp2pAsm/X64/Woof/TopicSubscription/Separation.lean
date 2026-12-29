import Libp2pAsm.X64.Woof.TopicSubscription.Core
import Libp2pAsm.X64.Common.Machine.Arithmetic

namespace Libp2pAsm.X64.Woof.TopicSubscription

open Kraken (WellFormedLayout)

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

def outputScratch (s : MachineData) : Bool :=
  decide (s.regs.r9.toNat ≤ s.regs.r10.toNat ∨ s.regs.r11.toNat ≤ s.regs.r8.toNat)

def inputScratch (s : MachineData) : Bool :=
  decide (s.regs.rdx.toNat ≤ s.regs.r8.toNat ∨ s.regs.r9.toNat ≤ s.regs.rsi.toNat)

def machineSeparated (s : MachineData) : Bool :=
  (decide (s.regs.rsi = s.regs.rdx) ||
    (decide (s.regs.rdx.toNat ≤ s.regs.r10.toNat ∨ s.regs.r11.toNat ≤ s.regs.rsi.toNat) &&
      inputScratch s)) && outputScratch s

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

def SeparationPost (s : MachineData) (good : Bool) (st : MachineState) : Prop :=
  ∃ f, st = ⟨{ s with status := f }, (exe).addrOf (if good then 71 else 198)⟩

theorem separation_scratch (s : MachineData) :
    Eventually (step1 exe) (SeparationPost s (outputScratch s)) ⟨s, (exe).addrOf 66⟩ := by
  refine label_step rfl ?_
  refine cmp_step rfl rfl rfl ?_
  intro f _ hc
  refine jae_step 71 rfl rfl hc ?_ ?_
  · intro h
    have hg : outputScratch s = true := by
      simp only [outputScratch, decide_eq_true_eq]
      exact .inl (Nat.le_of_not_lt h)
    exact Eventually.done _ ⟨f, by rw [hg]; rfl⟩
  · intro hlt
    refine cmp_step rfl rfl rfl ?_
    intro f' _ hc'
    refine jb_step 198 rfl rfl hc' ?_ ?_
    · intro h
      have hg : outputScratch s = false := by
        simp only [outputScratch, decide_eq_false_iff_not]
        rintro (hl | hr)
        · exact Nat.not_le_of_gt hlt hl
        · exact Nat.not_le_of_gt h hr
      exact Eventually.done _ ⟨f', by rw [hg]; rfl⟩
    · intro h
      have hg : outputScratch s = true := by
        simp only [outputScratch, decide_eq_true_eq]
        exact .inr (Nat.le_of_not_lt h)
      exact Eventually.done _ ⟨f', by rw [hg]; rfl⟩

theorem separation_input_scratch (s : MachineData) :
    Eventually (step1 exe) (SeparationPost s (inputScratch s && outputScratch s))
      ⟨s, (exe).addrOf 61⟩ := by
  refine label_step rfl ?_
  refine cmp_step rfl rfl rfl ?_
  intro f _ hc
  refine jae_step 66 rfl rfl hc ?_ ?_
  · intro h
    have hg : inputScratch s = true := by
      simp only [inputScratch, decide_eq_true_eq]
      exact .inl (Nat.le_of_not_lt h)
    refine eventually_weaken _ _ _ _ ?_ (separation_scratch { s with status := f })
    rintro _ ⟨g, rfl⟩
    exact ⟨g, by rw [hg]; rfl⟩
  · intro hlt
    refine cmp_step rfl rfl rfl ?_
    intro f' _ hc'
    refine jb_step 198 rfl rfl hc' ?_ ?_
    · intro h
      have hg : inputScratch s = false := by
        simp only [inputScratch, decide_eq_false_iff_not]
        rintro (hl | hr)
        · exact Nat.not_le_of_gt hlt hl
        · exact Nat.not_le_of_gt h hr
      exact Eventually.done _ ⟨f', by rw [hg]; rfl⟩
    · intro h
      have hg : inputScratch s = true := by
        simp only [inputScratch, decide_eq_true_eq]
        exact .inr (Nat.le_of_not_lt h)
      refine eventually_weaken _ _ _ _ ?_ (separation_scratch { s with status := f' })
      rintro _ ⟨g, rfl⟩
      exact ⟨g, by rw [hg]; rfl⟩

theorem separation_nonempty (s : MachineData) (hn : s.regs.rsi ≠ s.regs.rdx) :
    Eventually (step1 exe) (SeparationPost s (machineSeparated s)) ⟨s, (exe).addrOf 57⟩ := by
  refine cmp_step rfl rfl rfl ?_
  intro f _ hc
  refine jae_step 61 rfl rfl hc ?_ ?_
  · intro h
    have hg : s.regs.rdx.toNat ≤ s.regs.r10.toNat := Nat.le_of_not_lt h
    refine eventually_weaken _ _ _ _ ?_ (separation_input_scratch { s with status := f })
    rintro _ ⟨g, rfl⟩
    refine ⟨g, ?_⟩
    simp only [machineSeparated, hn, decide_false, hg, true_or, decide_true, Bool.true_and,
      Bool.false_or]
    rfl
  · intro hlt
    refine cmp_step rfl rfl rfl ?_
    intro f' _ hc'
    refine jb_step 198 rfl rfl hc' ?_ ?_
    · intro h
      have hl : ¬ s.regs.rdx.toNat ≤ s.regs.r10.toNat := Nat.not_le_of_gt hlt
      have hr : ¬ s.regs.r11.toNat ≤ s.regs.rsi.toNat := Nat.not_le_of_gt h
      refine Eventually.done _ ⟨f', ?_⟩
      simp only [machineSeparated, hn, hl, hr, false_or, decide_false, Bool.false_and, Bool.false_or]
      rfl
    · intro h
      have hg : s.regs.r11.toNat ≤ s.regs.rsi.toNat := Nat.le_of_not_lt h
      refine eventually_weaken _ _ _ _ ?_ (separation_input_scratch { s with status := f' })
      rintro _ ⟨g, rfl⟩
      refine ⟨g, ?_⟩
      simp only [machineSeparated, hn, decide_false, hg, or_true, decide_true, Bool.true_and,
        Bool.false_or]
      rfl

theorem separation_exec (s : MachineData) :
    Eventually (step1 exe) (SeparationPost s (machineSeparated s)) ⟨s, (exe).addrOf 55⟩ := by
  refine cmp_step rfl rfl rfl ?_
  intro f hz _
  refine jz_step 66 rfl rfl hz ?_ ?_
  · intro h
    have he : s.regs.rsi = s.regs.rdx := UInt64.toBitVec_inj.mp h
    refine eventually_weaken _ _ _ _ ?_ (separation_scratch { s with status := f })
    rintro _ ⟨g, rfl⟩
    refine ⟨g, ?_⟩
    simp only [machineSeparated, he, decide_true, Bool.true_or, Bool.true_and]
    rfl
  · intro h
    have hn : s.regs.rsi ≠ s.regs.rdx := by intro he; exact h (congrArg UInt64.toBitVec he)
    exact separation_nonempty { s with status := f } hn

end
end Libp2pAsm.X64.Woof.TopicSubscription
