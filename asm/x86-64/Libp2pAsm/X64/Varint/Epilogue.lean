import Libp2pAsm.X64.Varint.Initialize

namespace Libp2pAsm.X64.Varint

open Kraken (WellFormedLayout)

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

def Results (status value count : BitVec 64) (s : MachineData) : Prop :=
  s.regs.rax.toBitVec = status ∧ s.regs.r10.toBitVec = value ∧
    s.regs.r11.toBitVec = count

theorem success_exec (s : MachineData) :
    Eventually (step1 exe)
      (fun st => saved st.data = saved s ∧ st.pc = (exe).addrOf 38 ∧
        Results 0 s.regs.rax.toBitVec (s.regs.rsi.toBitVec - s.regs.r8.toBitVec) st.data)
      ⟨s, (exe).addrOf 28⟩ := by
  refine label_step rfl ?_
  refine move_step rfl rfl ?_
  refine move_step rfl rfl ?_
  refine sub_step rfl rfl ?_
  intro f
  refine const_step rfl rfl ?_
  refine jump_step 38 rfl rfl ?_
  exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem error_exec (s : MachineData) :
    Eventually (step1 exe)
      (fun st => saved st.data = saved s ∧ st.pc = (exe).addrOf 38 ∧
        Results 1 0 0 st.data)
      ⟨s, (exe).addrOf 34⟩ := by
  refine label_step rfl ?_
  refine const_step rfl rfl ?_
  refine const_step rfl rfl ?_
  refine const_step rfl rfl ?_
  exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl⟩

end
end Libp2pAsm.X64.Varint
