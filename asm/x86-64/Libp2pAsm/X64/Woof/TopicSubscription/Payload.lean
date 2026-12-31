import Libp2pAsm.X64.Woof.TopicSubscription.Tag
import Libp2pAsm.X64.Woof.TopicSubscription.Bounds

namespace Libp2pAsm.X64.Woof.TopicSubscription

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

theorem remaining_guard (s : MachineData) (index : Nat) (hi : index = 155 ∨ index = 172) :
    Eventually (step1 exe)
      (fun st => ∃ f, st.data = remainingState s f ∧ st.pc = (exe).addrOf
        (if (s.regs.rdx.toBitVec - s.regs.rsi.toBitVec).toNat < s.regs.rax.toNat
          then 201 else index + 4))
      ⟨s, (exe).addrOf index⟩ := by
  rcases hi with rfl | rfl <;> (
    refine move_step rfl rfl ?_
    refine sub_step rfl rfl ?_
    intro f
    refine cmp_step rfl rfl rfl ?_
    intro f' _ hc
    refine jb_step 201 rfl rfl hc ?_ ?_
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
      (fun st => ∃ f, st = ⟨advanced s f, (exe).addrOf 75⟩)
      ⟨s, (exe).addrOf 168⟩ := by
  refine label_step rfl ?_
  refine add_step rfl rfl ?_
  intro f
  refine jump_step 75 rfl rfl ?_
  exact Eventually.done _ ⟨f, rfl⟩

theorem length_guard (s : MachineData) :
    Eventually (step1 exe)
      (fun st => ∃ f, st.data = { s with status := f } ∧ st.pc = (exe).addrOf
        (if 2147483647 < s.regs.rax.toNat then 201 else 155))
      ⟨s, (exe).addrOf 152⟩ := by
  refine label_step rfl ?_
  refine cmp_const_step rfl rfl rfl ?_
  intro f hz hc
  refine ja_step 201 rfl rfl hz hc ?_ ?_
  · intro h
    change 2147483647 < s.regs.rax.toNat at h
    exact Eventually.done _ ⟨f, rfl, by rw [ite_eq_left h]⟩
  · intro h
    change ¬ 2147483647 < s.regs.rax.toNat at h
    exact Eventually.done _ ⟨f, rfl, by rw [ite_eq_right h]⟩

theorem topic_select (s : MachineData) :
    Eventually (step1 exe)
      (fun st => ∃ f, st.data = { s with status := f } ∧ st.pc = (exe).addrOf
        (if s.regs.r10.toBitVec = 10#64 ∧ s.regs.r9.toBitVec = 0#64 then 163 else 168))
      ⟨s, (exe).addrOf 159⟩ := by
  refine cmp_const_step rfl rfl rfl ?_
  intro f hz _
  refine jnz_step 168 rfl rfl hz ?_ ?_
  · intro h
    change ¬ s.regs.r10.toBitVec = 10#64 at h
    exact Eventually.done _ ⟨f, rfl, by rw [ite_eq_right (fun hc => h hc.1)]⟩
  · intro h
    change s.regs.r10.toBitVec = 10#64 at h
    refine test_step rfl rfl ?_
    intro f' hz'
    refine jnz_step 168 rfl rfl hz' ?_ ?_
    · intro h'
      change ¬ s.regs.r9.toBitVec = 0#64 at h'
      exact Eventually.done _ ⟨f', rfl, by rw [ite_eq_right (fun hc => h' hc.2)]⟩
    · intro h'
      change s.regs.r9.toBitVec = 0#64 at h'
      exact Eventually.done _ ⟨f', rfl, by rw [ite_eq_left ⟨h, h'⟩]⟩

def topicStored (s : MachineData) (base : BitVec 64) (f : StatusFlags) (m : Mem 64) : MachineData :=
  { s with
    regs := { s.regs with r10 := ⟨base⟩, r11 := ⟨s.regs.rsi.toBitVec - base⟩ }
    status := f
    dmem := m }

theorem topic_store (s : MachineData) (C S : List UInt8) (p q : BitVec 64) (R : Mem 64 → Prop)
    (hC : C.length = 256) (hS : S.length = 816)
    (hdi : s.regs.rdi.toBitVec = p) (h8 : s.regs.r8.toBitVec = q)
    (hm : s.dmem =⋆ Eq (C.At p) ⋆ (Eq (S.At q) ⋆ R)) :
    Eventually (step1 exe)
      (fun st => ∃ f m, st = ⟨topicStored s (qwordAt C 10) f m, (exe).addrOf 168⟩ ∧
        (m =⋆ Eq (C.At p) ⋆
          (Eq ((setQword (setQword S 100 (s.regs.rsi.toBitVec - qwordAt C 10)) 101
            s.regs.rax.toBitVec).At q) ⋆ R)))
      ⟨s, (exe).addrOf 163⟩ := by
  refine load_step 10 rfl hm (by omega) (by omega) ?_ ?_
  · change s.regs.rdi.toBitVec + 80#64 = p + 80#64; rw [hdi]
  refine move_step rfl rfl ?_
  refine sub_step rfl rfl ?_
  intro f
  refine store_step 100 rfl (swap hm) (by omega) (by omega) ?_ rfl ?_
  · change s.regs.r8.toBitVec + 800#64 = q + 800#64; rw [h8]
  intro m1 hm1
  dsimp only [Reg64s.get64, Reg64s.set64] at hm1
  have hS1 : (setQword S 100 (s.regs.rsi.toBitVec - qwordAt C 10)).length = 816 := by
    rw [length_setQword _ (by omega), hS]
  refine store_step 101 rfl hm1 (by change 816 ≤ _; rw [hS1]; omega) (by rw [hS1]; omega) ?_ rfl ?_
  · change s.regs.r8.toBitVec + 808#64 = q + 808#64; rw [h8]
  intro m2 hm2
  exact Eventually.done _ ⟨f, m2, rfl, swap hm2⟩

end
end Libp2pAsm.X64.Woof.TopicSubscription
