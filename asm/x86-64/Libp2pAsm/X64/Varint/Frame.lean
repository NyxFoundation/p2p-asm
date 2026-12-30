import Libp2pAsm.X64.Varint.VarintProof
import Libp2pAsm.X64.Varint.Return

namespace Libp2pAsm.X64.Varint

open Kraken.X64 Kraken.X64.Stack Kraken.X64.SysV
open Std.ExtHashMap

/-- Ignore only the caller-saved registers and arithmetic flags used by this leaf. -/
def saved (s : MachineData) : MachineData :=
  { s with
    regs := { s.regs with rax := 0, rcx := 0, rdx := 0, rsi := 0, r8 := 0, r10 := 0, r11 := 0 }
    status := .mk false false false false false false }

theorem call_saved {s t : MachineData} {R : Mem 64 → Prop} {ra : Int64}
    (h : saved t = saved s) (hc : SysV.Call 0 R ra s) : SysV.Call 0 R ra t := by
  have hr : t.regs.rsp = s.regs.rsp := congrArg (fun u => u.regs.rsp) h
  have hd := congrArg MachineData.df h
  have hm := congrArg MachineData.dmem h
  change t.df = s.df at hd
  change t.dmem = s.dmem at hm
  simpa only [SysV.Call, EntryAligned, hr, hd, hm] using hc

theorem ret_saved {s t u : MachineData} {R : Mem 64 → Prop} {ra : Int64}
    (h : saved t = saved s) (hr : SysV.Ret 0 R ra t u) : SysV.Ret 0 R ra s u := by
  have hsp : t.regs.rsp = s.regs.rsp := congrArg (fun u => u.regs.rsp) h
  obtain ⟨rsp, df, ⟨b, p, r12, r13, r14, r15⟩, mem⟩ := hr
  refine ⟨?_, df, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · simpa only [hsp] using rsp
  · exact b.trans (congrArg (fun u => u.regs.rbx) h)
  · exact p.trans (congrArg (fun u => u.regs.rbp) h)
  · exact r12.trans (congrArg (fun u => u.regs.r12) h)
  · exact r13.trans (congrArg (fun u => u.regs.r13) h)
  · exact r14.trans (congrArg (fun u => u.regs.r14) h)
  · exact r15.trans (congrArg (fun u => u.regs.r15) h)
  · simpa only [hsp] using mem

theorem varint_saved {s t : MachineData} (h : varintSaved t = varintSaved s) :
    saved t = saved s := by
  have hs := congrArg saved h
  exact hs

end Libp2pAsm.X64.Varint
