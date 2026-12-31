import Libp2pAsm.X64.Woof.BulkCopy.Layout

namespace Libp2pAsm.X64.Woof.BulkCopy
open Kraken (WellFormedLayout)
set_option maxHeartbeats 2000000

section
variable {P : Program} [WellFormedLayout P] {label : String → String} {done : String}
  {entry bulk finish : Nat} (layout : Layout P label done entry bulk finish)
local notation "exe" => Kraken.Program.toExecutable P

def tailTarget (s : MachineData) (entry finish : Nat) : Nat :=
  if s.regs.rsi.toBitVec = 0#64 then finish else entry+3

include layout in
theorem tail_guard (s : MachineData) :
    Eventually (step1 exe) (fun st => ∃ f, st.data = {s with status := f} ∧
      st.pc = (exe).addrOf (tailTarget s entry finish))
      ⟨s, (exe).addrOf (bulk+32)⟩ := by
  refine label_step (layout.bulkInstr 32 rfl) ?_
  refine test_step (layout.bulkInstr 33 rfl) rfl ?_
  intro f hz
  refine jz_step finish (layout.bulkInstr 34 rfl) layout.findFinish hz ?_ ?_
  · intro zero
    change s.regs.rsi.toBitVec = 0#64 at zero
    exact Eventually.done _ ⟨f, rfl, by simp only [tailTarget, zero, ↓reduceIte]⟩
  · intro nonzero
    change ¬ s.regs.rsi.toBitVec = 0#64 at nonzero
    refine jump_step (entry+2) (layout.bulkInstr 35 rfl) layout.findByte ?_
    refine label_step (layout.entryInstr 2 rfl) ?_
    exact Eventually.done _ ⟨f, rfl, by simp only [tailTarget, nonzero, ↓reduceIte, Nat.add_assoc]⟩

def shortTarget (s : MachineData) (entry bulk finish : Nat) : Nat :=
  if s.regs.rsi.toNat < 16 then tailTarget s entry finish else bulk+26

include layout in
theorem short_guard (s : MachineData) :
    Eventually (step1 exe) (fun st => ∃ f, st.data = {s with status := f} ∧
      st.pc = (exe).addrOf (shortTarget s entry bulk finish))
      ⟨s, (exe).addrOf (bulk+23)⟩ := by
  refine label_step (layout.bulkInstr 23 rfl) ?_
  refine cmp_const_step (layout.bulkInstr 24 rfl) rfl rfl ?_
  intro f hz hc
  refine jb_step (bulk+32) (layout.bulkInstr 25 rfl) layout.findTail hc ?_ ?_
  · intro small
    change s.regs.rsi.toNat < 16 at small
    refine eventually_weaken _ _ _ _ ?_ (tail_guard layout {s with status := f})
    rintro st ⟨f', state, pc⟩
    exact ⟨f', state, by simpa only [shortTarget, small, ↓reduceIte, tailTarget] using pc⟩
  · intro large
    change ¬ s.regs.rsi.toNat < 16 at large
    exact Eventually.done _ ⟨f, rfl, by simp only [shortTarget, large, ↓reduceIte]⟩

def target (s : MachineData) (entry bulk finish : Nat) : Nat :=
  if s.regs.rsi.toNat < 128 then shortTarget s entry bulk finish else bulk+3

include layout in
theorem dispatch (s : MachineData) :
    Eventually (step1 exe) (fun st => ∃ f, st.data = {s with status := f} ∧
      st.pc = (exe).addrOf (target s entry bulk finish))
      ⟨s, (exe).addrOf entry⟩ := by
  refine label_step (layout.entryInstr 0 rfl) ?_
  refine jump_step bulk (layout.entryInstr 1 rfl) layout.findBulk ?_
  refine label_step (layout.bulkInstr 0 rfl) ?_
  refine cmp_const_step (layout.bulkInstr 1 rfl) rfl rfl ?_
  intro f hz hc
  refine jb_step (bulk+23) (layout.bulkInstr 2 rfl) layout.findShort hc ?_ ?_
  · intro small
    change s.regs.rsi.toNat < 128 at small
    refine eventually_weaken _ _ _ _ ?_ (short_guard layout {s with status := f})
    rintro st ⟨f', state, pc⟩
    exact ⟨f', state, by simpa only [target, small, ↓reduceIte, shortTarget, tailTarget] using pc⟩
  · intro large
    change ¬ s.regs.rsi.toNat < 128 at large
    exact Eventually.done _ ⟨f, rfl, by simp only [target, large, ↓reduceIte]⟩

end
end Libp2pAsm.X64.Woof.BulkCopy
