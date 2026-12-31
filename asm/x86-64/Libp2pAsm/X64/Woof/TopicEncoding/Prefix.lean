import Libp2pAsm.X64.Woof.TopicEncoding.VarintLoop

namespace Libp2pAsm.X64.Woof.TopicEncoding
open Kraken (WellFormedLayout)
open Std.ExtHashMap
open Libp2pAsm.Waggle
open ProofChunks (Kept)
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

theorem prefix_exec (s : MachineData) (n : Nat) (W : List UInt8) (q : BitVec 64)
    (R : Mem 64 → Prop) (hn : n < 2^64) (hw : W.length = 1 + varintSize n)
    (hsi : s.regs.rsi.toBitVec = BitVec.ofNat 64 n) (hdx : s.regs.rdx.toBitVec = q)
    (hm : s.dmem =⋆ Eq (W.At q) ⋆ R) :
    Eventually (step1 exe)
      (fun st => Kept s st.data ∧ st.pc = (exe).addrOf 78 ∧
        st.data.regs.rsi = s.regs.rsi ∧ st.data.regs.r8 = s.regs.r8 ∧
        st.data.regs.r9 = s.regs.r9 ∧
        st.data.regs.rdx.toBitVec = q + BitVec.ofNat 64 (1 + varintSize n) ∧
        st.data.dmem =⋆ Eq ((10 :: putVarint n []).At q) ⋆ R) ⟨s, (exe).addrOf 61⟩ := by
  have hs := varintSize_bound n 10 (by decide) (by omega)
  refine label_step rfl ?_
  refine store_byte_const_step (v := (10 : UInt8).toBitVec) 0 rfl hm (by omega) (by omega) ?_ rfl ?_
  · simpa only [Reg64s.get64, Int64.toBitVec_zero, BitVec.add_zero] using hdx
  intro m hm'
  rw [setByte_head] at hm'
  have hW : (W.drop 1).length = varintSize n := by simp; omega
  have hm'' : m =⋆ Eq ((W.drop 1).At (q+1#64)) ⋆ (Eq ([10].At q) ⋆ R) := by
    rw [cons_sep 10 (W.drop 1) q (by simp; omega)] at hm'
    simpa only [sep_assoc, sep_comm_l] using hm'
  refine inc_step rfl rfl ?_; intro f
  refine move_step rfl hsi ?_
  refine eventually_weaken _ _ _ _ ?_ (varint_exec n _ (W.drop 1) (q+1#64) _ hn hW
    (by simp [Reg64s.set64]) (by change s.regs.rdx.toBitVec+1#64 = _; rw [hdx]) hm'')
  rintro st ⟨hk, hp, hsi', h8, h9, hdx', hm'''⟩
  refine ⟨hk, hp, hsi', h8, h9, ?_, ?_⟩
  · rw [hdx', BitVec.ofNat_add, BitVec.add_assoc]
  · rw [cons_sep _ _ q (by rw [← varintSize_eq_length]; omega)]
    simpa only [sep_assoc, sep_comm_l] using hm'''

end
end Libp2pAsm.X64.Woof.TopicEncoding
