import Libp2pAsm.X64.Woof.TopicEncoding.CopyTurn
import Libp2pAsm.X64.Woof.BulkCopy.Correctness

namespace Libp2pAsm.X64.Woof.TopicEncoding
open Kraken (WellFormedLayout)
open Std.ExtHashMap
open ProofChunks (Kept)
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- Concrete instruction/label positions are checked by the kernel. -/
theorem copy_layout : BulkCopy.Layout program label "success" 78 112 87 := by
  constructor <;> decide


section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program


/-- Every payload length terminates; the source and the arbitrary frame are preserved. -/
theorem copy_exec (B W : List UInt8) (p q : BitVec 64) (R : Mem 64 → Prop)
    (s : MachineData) (hb : B.length < 2^64) (hw : W.length = B.length)
    (h9 : s.regs.r9.toBitVec = p) (hdx : s.regs.rdx.toBitVec = q)
    (hsi : s.regs.rsi.toBitVec = BitVec.ofNat 64 B.length)
    (hm : s.dmem =⋆ Eq (B.At p) ⋆ (Eq (W.At q) ⋆ R)) :
    Eventually (step1 exe)
      (fun st => Kept s st.data ∧ st.pc = (exe).addrOf 87 ∧
        st.data.regs.r8 = s.regs.r8 ∧
        st.data.dmem =⋆ Eq (B.At p) ⋆ (Eq (B.At q) ⋆ R))
      ⟨s, (exe).addrOf 78⟩ := by
  refine eventually_weaken _ _ _ _ ?_
    (BulkCopy.exec copy_layout B W p q R s hb hw h9 hdx hsi hm)
  rintro st ⟨keep, pc, r8, _, memory⟩
  exact ⟨keep, pc, r8, memory⟩

end
end Libp2pAsm.X64.Woof.TopicEncoding
