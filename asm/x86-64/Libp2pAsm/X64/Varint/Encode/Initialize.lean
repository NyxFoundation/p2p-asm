import Libp2pAsm.X64.Varint.Encode.Loop
import Libp2pAsm.X64.Varint.Encode.Return

namespace Libp2pAsm.X64.Varint.Encode

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.Stack Kraken.X64.SysV

theorem ret_saved {s t u : MachineData} {R : Mem 64 → Prop} {ra : Int64}
    (h : saved t = saved s) (hr : SysV.Ret 0 R ra t u) : SysV.Ret 0 R ra s u := by
  have hsp : t.regs.rsp = s.regs.rsp := congrArg (fun v => v.regs.rsp) h
  obtain ⟨rsp, df, ⟨b, p, r12, r13, r14, r15⟩, mem⟩ := hr
  refine ⟨?_, df, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · simpa only [hsp] using rsp
  · exact b.trans (congrArg (fun v => v.regs.rbx) h)
  · exact p.trans (congrArg (fun v => v.regs.rbp) h)
  · exact r12.trans (congrArg (fun v => v.regs.r12) h)
  · exact r13.trans (congrArg (fun v => v.regs.r13) h)
  · exact r14.trans (congrArg (fun v => v.regs.r14) h)
  · exact r15.trans (congrArg (fun v => v.regs.r15) h)
  · simpa only [hsp] using mem

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

theorem initialize_exec (s : MachineData) (C : List UInt8) (p : BitVec 64)
    (R : Mem 64 → Prop) (hC : C.length = 256) (hdi : s.regs.rdi.toBitVec = p)
    (hm : s.dmem =⋆ Eq (C.At p) ⋆ R) :
    Eventually (step1 exe)
      (fun st => saved st.data = saved s ∧ st.data.dmem = s.dmem ∧
        st.pc = (exe).addrOf 4 ∧ st.data.regs.rsi.toBitVec = qwordAt C 10 ∧
        st.data.regs.rdx.toBitVec = qwordAt C 11 ∧ st.data.regs.r10 = 0)
      ⟨s, (exe).addrOf 0⟩ := by
  refine label_step rfl ?_
  refine load_step 10 rfl hm (by omega) (by omega)
    (by change s.regs.rdi.toBitVec + 80#64 = p + 80#64; rw [hdi]) ?_
  refine load_step 11 rfl hm (by omega) (by omega)
    (by change s.regs.rdi.toBitVec + 88#64 = p + 88#64; rw [hdi]) ?_
  refine const_step rfl rfl ?_
  exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end
end Libp2pAsm.X64.Varint.Encode
