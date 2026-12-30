import Libp2pAsm.X64.Woof.ObjectDecoding.Tag
import Libp2pAsm.X64.Woof.ObjectDecoding.Bounds

namespace Libp2pAsm.X64.Woof.ObjectDecoding

open Kraken (WellFormedLayout)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def remainingState (s : MachineData) (f : StatusFlags) : MachineData :=
  { s with
    regs := { s.regs with r11 := s.regs.rdx - s.regs.rsi }
    status := f }

def advanced (s : MachineData) (f : StatusFlags) : MachineData :=
  { s with
    regs := { s.regs with rsi := s.regs.rsi + s.regs.rax }
    status := f }

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

theorem remaining_guard (s : MachineData) (index : Nat) (hi : index = 159 ∨ index = 181) :
    Eventually (step1 exe)
      (fun st => ∃ f, st.data = remainingState s f ∧ st.pc = (exe).addrOf
        (if (s.regs.rdx.toBitVec - s.regs.rsi.toBitVec).toNat < s.regs.rax.toNat
          then 231 else index + 4))
      ⟨s, (exe).addrOf index⟩ := by
  rcases hi with rfl | rfl <;> (
    refine move_step rfl rfl ?_
    refine sub_step rfl rfl ?_
    intro f
    refine cmp_step rfl rfl rfl ?_
    intro f' _ hc
    refine jb_step 231 rfl rfl hc ?_ ?_
    · intro h
      simp only [Reg64s.get64, Reg64s.set64] at h
      change (s.regs.rdx.toBitVec - s.regs.rsi.toBitVec).toNat < s.regs.rax.toNat at h
      exact Eventually.done _ ⟨f', rfl, by rw [ite_eq_left h]⟩
    · intro h
      simp only [Reg64s.get64, Reg64s.set64] at h
      change ¬ (s.regs.rdx.toBitVec - s.regs.rsi.toBitVec).toNat < s.regs.rax.toNat at h
      exact Eventually.done _ ⟨f', rfl, by rw [ite_eq_right h]⟩)

theorem advance_exec (s : MachineData) :
    Eventually (step1 exe)
      (fun st => ∃ f, st = ⟨advanced s f, (exe).addrOf 79⟩)
      ⟨s, (exe).addrOf 177⟩ := by
  refine label_step rfl ?_
  refine add_step rfl rfl ?_
  intro f
  refine jump_step 79 rfl rfl ?_
  exact Eventually.done _ ⟨f, rfl⟩

theorem length_guard (s : MachineData) :
    Eventually (step1 exe)
      (fun st => ∃ f, st.data = { s with status := f } ∧ st.pc = (exe).addrOf
        (if 2147483647 < s.regs.rax.toNat then 231 else 159))
      ⟨s, (exe).addrOf 156⟩ := by
  refine label_step rfl ?_
  refine cmp_const_step rfl rfl rfl ?_
  intro f hz hc
  refine ja_step 231 rfl rfl hz hc ?_ ?_
  · intro h
    change 2147483647 < s.regs.rax.toNat at h
    exact Eventually.done _ ⟨f, rfl, by rw [ite_eq_left h]⟩
  · intro h
    change ¬ 2147483647 < s.regs.rax.toNat at h
    exact Eventually.done _ ⟨f, rfl, by rw [ite_eq_right h]⟩

end
end Libp2pAsm.X64.Woof.ObjectDecoding
