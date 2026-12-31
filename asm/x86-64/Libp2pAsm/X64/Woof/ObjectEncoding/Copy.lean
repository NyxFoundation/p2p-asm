import Libp2pAsm.X64.Woof.ObjectEncoding.CopyTurn
import Libp2pAsm.X64.Woof.BulkCopy.Correctness

namespace Libp2pAsm.X64.Woof.ObjectEncoding
open TopicEncoding (setByte_head cons_sep split_copy_memory join_copy_memory)
open Kraken (WellFormedLayout)
open Std.ExtHashMap
open ProofChunks (Kept)
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- Concrete instruction/label positions are checked by the kernel. -/
theorem copy_layout : BulkCopy.Layout program label "field_done" 155 197 164 := by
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
      (fun st => Kept s st.data ∧ st.pc = (exe).addrOf 164 ∧
        st.data.regs.r8 = s.regs.r8 ∧
        st.data.regs.rdx.toBitVec = q + BitVec.ofNat 64 B.length ∧
        st.data.dmem =⋆ Eq (B.At p) ⋆ (Eq (B.At q) ⋆ R))
      ⟨s, (exe).addrOf 155⟩ := by
  exact BulkCopy.exec copy_layout B W p q R s hb hw h9 hdx hsi hm

end
end Libp2pAsm.X64.Woof.ObjectEncoding
