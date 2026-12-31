import Libp2pAsm.X64.Woof.TopicSubscription.VarintProof
import Libp2pAsm.X64.Woof.ProofChunks.Correctness.ABI

namespace Libp2pAsm.X64.Woof.TopicSubscription

open ProofChunks (Kept Unwritten)

/-- Reuse the first unit's SysV frame lemmas; the varint also preserves vector registers. -/
theorem varint_unwritten {s t : MachineData} (h : varintSaved t = varintSaved s) :
    Unwritten s t := by
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩, ?_⟩
  · exact congrArg (fun u => u.regs.rbx) h
  · exact congrArg (fun u => u.regs.rbp) h
  · exact congrArg (fun u => u.regs.r12) h
  · exact congrArg (fun u => u.regs.r13) h
  · exact congrArg (fun u => u.regs.r14) h
  · exact congrArg (fun u => u.regs.r15) h
  · exact congrArg (fun u => u.regs.rsp) h
  · have hf := congrArg MachineData.df h; exact hf
  · exact congrArg (fun u => u.regs.rdi) h
  · have hm := congrArg MachineData.dmem h; exact hm

theorem varint_registers {s t : MachineData} (h : varintSaved t = varintSaved s) :
    t.regs.rdx = s.regs.rdx ∧ t.regs.r8 = s.regs.r8 ∧ t.regs.r9 = s.regs.r9 ∧
      t.regs.r10 = s.regs.r10 :=
  ⟨congrArg (fun u => u.regs.rdx) h, congrArg (fun u => u.regs.r8) h,
   congrArg (fun u => u.regs.r9) h, congrArg (fun u => u.regs.r10) h⟩

theorem varint_vectors {s t : MachineData} (h : varintSaved t = varintSaved s) :
    t.zmms = s.zmms := by
  have hz := congrArg MachineData.zmms h
  exact hz

end Libp2pAsm.X64.Woof.TopicSubscription
