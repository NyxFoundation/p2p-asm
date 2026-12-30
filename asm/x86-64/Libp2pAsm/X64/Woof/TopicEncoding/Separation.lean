module

public import Libp2pAsm.X64.Woof.TopicEncoding.Program
public import Libp2pAsm.X64.Common.Machine.Arithmetic

@[expose] public section

namespace Libp2pAsm.X64.Woof.TopicEncoding

open Kraken (WellFormedLayout)
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def separated (s : MachineData) : Bool :=
  decide (s.regs.rsi.toBitVec = 0#64 ∨ s.regs.r10.toNat ≤ s.regs.rdx.toNat ∨
    s.regs.r11.toNat ≤ s.regs.r9.toNat)

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

/-- The final geometry tests accept an empty input or disjoint half-open intervals. -/
theorem separation_exec (s : MachineData) :
    Eventually (step1 exe)
      (fun st => ∃ f, st = ⟨{ s with status := f },
        if separated s then (exe).addrOf 61 else (exe).addrOf 101⟩)
      ⟨s, (exe).addrOf 55⟩ := by
  refine test_step rfl rfl ?_
  intro f1 hz
  refine jz_step 61 rfl rfl hz ?_ ?_
  · intro h
    have hs : separated s = true := by simp only [separated, decide_eq_true_eq]; exact .inl h
    exact Eventually.done _ ⟨f1, by rw [hs]; rfl⟩
  · intro hn
    refine cmp_step rfl rfl rfl ?_
    intro f2 _ hc
    refine jae_step 61 rfl rfl hc ?_ ?_
    · intro h
      have hs : separated s = true := by
        simp only [separated, decide_eq_true_eq]; exact .inr (.inl (by exact Nat.le_of_not_lt h))
      exact Eventually.done _ ⟨f2, by rw [hs]; rfl⟩
    · intro hlt
      refine cmp_step rfl rfl rfl ?_
      intro f3 _ hc
      refine jb_step 101 rfl rfl hc ?_ ?_
      · intro h
        have hs : separated s = false := by
          simp only [separated, decide_eq_false_iff_not]
          rintro (hz | hg | hg)
          · exact hn hz
          · exact Nat.not_le_of_gt hlt hg
          · exact Nat.not_le_of_gt h hg
        exact Eventually.done _ ⟨f3, by rw [hs]; rfl⟩
      · intro h
        have hs : separated s = true := by
          simp only [separated, decide_eq_true_eq]; exact .inr (.inr (Nat.le_of_not_lt h))
        exact Eventually.done _ ⟨f3, by rw [hs]; rfl⟩

end
end Libp2pAsm.X64.Woof.TopicEncoding
