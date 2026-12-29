import Libp2pAsm.X64.Woof.ProofChunks.Correctness.Body
import Libp2pAsm.X64.Woof.ProofChunks.Correctness.Return

namespace Libp2pAsm.X64.Woof.ProofChunks

open Kraken.X64 Kraken.X64.Stack Kraken.X64.SysV
open Std.ExtHashMap

theorem call_kept {s t : MachineData} {R : Mem 64 → Prop} {ra : Int64}
    (hk : Kept s t) (hcall : SysV.Call 0 R ra s)
    (hm : t.dmem =⋆ RetCell ra s.regs.rsp.toBitVec ⋆ R) : SysV.Call 0 R ra t := by
  refine ⟨?_, hk.2.2.1.trans hcall.2.1, ?_⟩
  · simpa only [EntryAligned, hk.2.1] using hcall.1
  · simpa only [Reserve, Owned.zero, emp_sep, hk.2.1] using hm

theorem call_unwritten {s t : MachineData} {R : Mem 64 → Prop} {ra : Int64}
    (hk : Unwritten s t) (hcall : SysV.Call 0 R ra s) : SysV.Call 0 R ra t := by
  apply call_kept hk.1 hcall
  rw [hk.2]
  simpa only [Reserve, Owned.zero, emp_sep] using hcall.2.2

theorem ret_kept {s t u : MachineData} {R : Mem 64 → Prop} {ra : Int64}
    (hk : Kept s t) (hret : SysV.Ret 0 R ra t u) : SysV.Ret 0 R ra s u := by
  obtain ⟨hrsp, hdf, hsaved, hm⟩ := hret
  refine ⟨?_, hdf, ?_, ?_⟩
  · simpa only [hk.2.1] using hrsp
  · obtain ⟨a, b, c, d, e, f⟩ := hk.1
    obtain ⟨a', b', c', d', e', f'⟩ := hsaved
    exact ⟨a'.trans a, b'.trans b, c'.trans c, d'.trans d, e'.trans e, f'.trans f⟩
  · simpa only [hk.2.1] using hm

theorem status_success_length {C : List UInt8} (h : status C = 0) :
    (qwordAt C 11).toNat ≤ 1048576 := by
  unfold status at h
  split at h
  · contradiction
  · split at h
    · contradiction
    · omega

end Libp2pAsm.X64.Woof.ProofChunks
