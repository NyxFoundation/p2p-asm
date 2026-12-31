import Libp2pAsm.X64.Woof.ObjectEncoding.VarintTurn

namespace Libp2pAsm.X64.Woof.ObjectEncoding
open TopicEncoding (setByte_head cons_sep split_copy_memory join_copy_memory)
open Kraken (WellFormedLayout)
open Std.ExtHashMap
open Libp2pAsm.Waggle
open ProofChunks (Kept)
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

/-- The shortest varint is written in full, and every other memory region is preserved. -/
theorem varint_exec (n : Nat) (s : MachineData) (W : List UInt8) (q : BitVec 64)
    (R : Mem 64 → Prop) (hn : n < 2^64) (hw : W.length = TopicEncoding.varintSize n)
    (ha : s.regs.rax.toBitVec = BitVec.ofNat 64 n) (hdx : s.regs.rdx.toBitVec = q)
    (hm : s.dmem =⋆ Eq (W.At q) ⋆ R) :
    Eventually (step1 exe)
      (fun st => Kept s st.data ∧ st.pc = (exe).addrOf 155 ∧
        st.data.regs.rsi = s.regs.rsi ∧ st.data.regs.r8 = s.regs.r8 ∧
        st.data.regs.r9 = s.regs.r9 ∧
        st.data.regs.rdx.toBitVec = q + BitVec.ofNat 64 (TopicEncoding.varintSize n) ∧
        st.data.dmem =⋆ Eq ((putVarint n []).At q) ⋆ R) ⟨s, (exe).addrOf 142⟩ := by
  induction n using Nat.strongRecOn generalizing s W q R with
  | _ n ih =>
    have hs := TopicEncoding.varintSize_bound n 10 (by decide) (by omega)
    have hp := TopicEncoding.varintSize_positive n
    refine eventually_trans _ _ _ _ (varint_turn s n W q R hn (by omega) (by omega) ha hdx hm) ?_
    rintro _ ⟨f, m, rfl, hm'⟩
    by_cases h : n < 128
    · have hs' : TopicEncoding.varintSize n = 1 := by rw [TopicEncoding.varintSize, ite_eq_left h]
      have hW : W.drop 1 = [] := by apply List.eq_nil_of_length_eq_zero; simp; omega
      simp only [h, ↓reduceIte]
      refine Eventually.done _ ⟨ProofChunks.Unwritten.refl s |>.1, rfl, rfl, rfl, rfl, ?_, ?_⟩
      · change s.regs.rdx.toBitVec + 1#64 = _; rw [hdx, hs']
      · simpa [advanced, hW, put_last n h] using hm'
    · have hs' : TopicEncoding.varintSize n = 1 + TopicEncoding.varintSize (n/128) := by rw [TopicEncoding.varintSize, ite_eq_right h]
      have hW : (W.drop 1).length = TopicEncoding.varintSize (n/128) := by simp; omega
      have hm'' : m =⋆ Eq ((W.drop 1).At (q+1#64)) ⋆ (Eq ([digit n].At q) ⋆ R) := by
        rw [cons_sep (digit n) (W.drop 1) q (by simp; omega)] at hm'
        simpa only [sep_assoc, sep_comm_l] using hm'
      simp only [h, ↓reduceIte]
      refine eventually_weaken _ _ _ _ ?_ (ih (n/128) (by omega) _ (W.drop 1) (q+1#64) _
        (by omega) hW rfl (by change s.regs.rdx.toBitVec+1#64 = _; rw [hdx]) hm'')
      rintro st ⟨hk, hc, hsi, h8, h9, hdx', hm'''⟩
      refine ⟨hk, hc, hsi, h8, h9, ?_, ?_⟩
      · rw [hdx', hs', BitVec.ofNat_add, BitVec.add_assoc]
      · rw [put_more n h, cons_sep _ _ q (by rw [← TopicEncoding.varintSize_eq_length]; omega)]
        simpa only [sep_assoc, sep_comm_l] using hm'''

end
end Libp2pAsm.X64.Woof.ObjectEncoding
